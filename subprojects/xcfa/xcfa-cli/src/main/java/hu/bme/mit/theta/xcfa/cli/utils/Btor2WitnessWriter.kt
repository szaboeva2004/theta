/*
 *  Copyright 2026 Budapest University of Technology and Economics
 *
 *  Licensed under the Apache License, Version 2.0 (the "License");
 *  you may not use this file except in compliance with the License.
 *  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */

package hu.bme.mit.theta.xcfa.cli.utils

import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Lexer
import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Parser
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayLitExpr
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.models.Btor2Circuit
import hu.bme.mit.theta.frontend.models.Btor2Input
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig
import hu.bme.mit.theta.frontend.visitors.Btor2Visitor
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.Btor2XcfaTraceConcretizer
import hu.bme.mit.theta.xcfa.witnesses.Btor2Witness
import hu.bme.mit.theta.xcfa.witnesses.Btor2WitnessValue
import java.io.File
import java.math.BigInteger
import org.antlr.v4.runtime.BailErrorStrategy
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream

class Btor2WitnessWriter : XcfaWitnessWriter {

  override val extension: String = "sat"

  override fun writeWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    property: XcfaProperty,
    cexSolverFactory: SolverFactory,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
    logger: Logger,
  ) {
    if (safetyResult is SafetyResult.Safe) {
      logger.write(
        Logger.Level.INFO,
        "The safety result is safe, so no witness will be generated.\n",
      )
      return
    }
    check(safetyResult is SafetyResult.Unsafe) {
      "Unexpected safety result type: ${safetyResult::class}"
    }
    val concreteTrace =
      checkNotNull(Btor2XcfaTraceConcretizer.btor2ConcreteTrace) {
        "No concretized BTOR2 trace is available"
      }

    // Passes may drop unused inputs from the XCFA, so positions come from the circuit itself.
    val circuit = parseCircuit(inputFile)
    val inputs = circuit.states.values.filterIsInstance<Btor2Input>().sortedBy { it.nid }
    val positionByNid = inputs.withIndex().associate { (i, input) -> input.nid.toInt() to i }

    val knownBvValues =
      (concreteTrace.states.flatMap { it.sGlobal.toMap().values } +
          circuit.constants.values.map { BvLitExpr.of(it.value) })
        .flatMap { lit ->
          when (lit) {
            is BvLitExpr -> listOf(lit)
            is ArrayLitExpr<*, *> -> lit.elements.mapNotNull { it.get1() as? BvLitExpr }
            else -> emptyList()
          }
        }
        .map { it.bits() }
        .toSet()
    val arrays = ArrayValueWriter(knownBvValues, logger)

    val witness = Btor2Witness()
    val lastValues = mutableMapOf<Int, Btor2WitnessValue>()
    val maxFrameIndex = concreteTrace.states.size - 3
    for (i in 2 until maxFrameIndex + 2) {
      val frameValues =
        concreteTrace.states[i].sGlobal.toMap().entries.mapNotNull { (decl, value) ->
          val nid = inputNameRegex.find(decl.name)?.groupValues?.get(1)?.toInt()
          val position = nid?.let { positionByNid[it] } ?: return@mapNotNull null
          position to arrays.toWitnessValue(value, decl.name)
        }
      lastValues.putAll(frameValues)
      // An input missing from a frame is unconstrained there; any value (here the last one) works.
      witness.addFrame(
        inputs.indices.filter { it in lastValues }.associateWith { lastValues[it]!! }
      )
    }

    witness.serialize(witnessfile)
    logger.write(
      Logger.Level.INFO,
      "BTOR2 witness successfully serialized to ${witnessfile.absolutePath}\n",
    )
  }

  private fun parseCircuit(inputFile: File): Btor2Circuit {
    val parser =
      Btor2Parser(CommonTokenStream(Btor2Lexer(CharStreams.fromPath(inputFile.toPath()))))
    parser.errorHandler = BailErrorStrategy()
    val visitor = Btor2Visitor(NullLogger.getInstance())
    parser.btor2().accept(visitor)
    return visitor.circuit
  }

  private class ArrayValueWriter(val knownBvValues: Set<String>, val logger: Logger) {
    fun toWitnessValue(value: LitExpr<*>, name: String): Btor2WitnessValue =
      when (value) {
        is BvLitExpr -> Btor2WitnessValue.Bitvec(value.bits())
        is ArrayLitExpr<*, *> -> Btor2WitnessValue.Array(arrayElements(value, name))
        else ->
          throw UnsupportedOperationException(
            "Cannot write BTOR2 witness value of $name: ${value::class.simpleName}"
          )
      }

    /**
     * btorsim reads unlisted array elements as zero, so a non-zero default element is written out
     * index by index. Too wide an index sort is not enumerated: the default goes only to indices
     * whose value occurs in the trace or among the circuit's constants, where the reads normally
     * are.
     */
    private fun arrayElements(value: ArrayLitExpr<*, *>, name: String): List<Pair<String, String>> {
      val explicit =
        value.elements
          .map { asBv(it.get1(), name) to asBv(it.get2(), name) }
          .distinctBy { it.first } // the model lists the latest write first; it shadows the rest
          .map { (index, elem) -> index.bits() to elem.bits() }
      val elseBits = asBv(value.elseElem, name).bits()
      if (!elseBits.contains('1')) return explicit.filter { it.second.contains('1') }

      val indexWidth = (value.type.indexType as BvType).size
      val listed = explicit.map { it.first }.toSet()
      val defaulted =
        if (indexWidth <= MAX_ENUMERATED_INDEX_WIDTH) {
          (0 until (1 shl indexWidth)).map {
            BvUtils.bigIntegerToNeutralBvLitExpr(BigInteger.valueOf(it.toLong()), indexWidth).bits()
          }
        } else {
          logger.write(
            Logger.Level.INFO,
            "Array input $name has a non-zero default over a $indexWidth-bit index; " +
              "writing it only at indices seen in the trace\n",
          )
          knownBvValues.filter { it.length == indexWidth }.sorted()
        }
      return explicit + defaulted.filter { it !in listed }.map { it to elseBits }
    }

    private fun asBv(expr: LitExpr<*>, name: String): BvLitExpr =
      expr as? BvLitExpr
        ?: throw UnsupportedOperationException(
          "Array input $name has non-bit-vector index or element: ${expr::class.simpleName}"
        )
  }

  private companion object {
    fun BvLitExpr.bits(): String = value.joinToString("") { if (it) "1" else "0" }

    val inputNameRegex = Regex("""(?:^|::)input_(\d+)$""")
    const val MAX_ENUMERATED_INDEX_WIDTH = 12
  }

  override fun writeTrivialCorrectnessWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
  ) {
    TODO("Not yet implemented")
  }

  override fun generateEmptyViolationWitness(
    inputFile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
  ): String {
    TODO("Not yet implemented")
  }
}
