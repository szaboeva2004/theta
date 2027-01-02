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
package hu.bme.mit.theta.xcfa2svlib

import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Lexer
import hu.bme.mit.theta.btor2.frontend.dsl.gen.Btor2Parser
import hu.bme.mit.theta.btor2xcfa.Btor2XcfaBuilder
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.MutableValuation
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.stmt.SkipStmt
import hu.bme.mit.theta.core.stmt.Stmts.Havoc
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.arraytype.ArrayInitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayType
import hu.bme.mit.theta.core.type.booltype.BoolLitExpr
import hu.bme.mit.theta.core.type.bvtype.BvExprs.Bv
import hu.bme.mit.theta.core.type.bvtype.BvExprs.BvType
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.svlib.SvLibFrontend
import hu.bme.mit.theta.frontend.visitors.Btor2Visitor
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import java.io.FileInputStream
import java.nio.file.Path
import kotlin.io.path.writeText
import org.antlr.v4.runtime.BailErrorStrategy
import org.antlr.v4.runtime.CharStreams
import org.antlr.v4.runtime.CommonTokenStream
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test
import org.junit.jupiter.api.io.TempDir
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource

/**
 * Checks the BTOR2 -> XCFA -> SV-LIB chain by reading the SV-LIB program back and running both
 * XCFAs concretely, with a fixed value for every havoc.
 */
class Xcfa2SvlibTest {

  @TempDir lateinit var tempDir: Path

  /** name -> (circuit, whether the bad state is reachable) */
  private val circuits =
    mapOf(
      // counts to 5
      "counter-unsafe" to (counter(bound = 5) to true),
      // wraps around at 8
      "counter-safe" to (counter(bound = 9) to false),
      "swap-safe" to
        ("""
        1 sort bitvec 1
        2 zero 1
        3 one 1
        4 state 1
        5 state 1
        6 init 1 4 2
        7 init 1 5 3
        8 next 1 4 5
        9 next 1 5 4
        10 eq 1 4 5
        11 bad 10
        """ to
          false),
      "two-bads" to
        ("""
        1 sort bitvec 1
        2 zero 1
        3 state 1
        4 init 1 3 2
        5 not 1 3
        6 next 1 3 5
        7 and 1 3 2
        8 bad 7
        9 bad 3
        """ to
          true),
      "no-bad" to
        ("""
        1 sort bitvec 1
        2 zero 1
        3 state 1
        4 init 1 3 2
        5 not 1 3
        6 next 1 3 5
        """ to
          false),
      // 1 rol 9 = 2 and 1 ror 9 = 128 on 8 bits
      "rol-over-width" to (rotation("rol", 2) to false),
      "ror-over-width" to (rotation("ror", 128) to false),
      "rol-over-width-unsafe" to (rotation("rol", 0) to true),
      // mem[1] := 7 in every step from an all-zero memory
      "array-unsafe" to (memory(value = 7) to true),
      "array-safe" to (memory(value = 8) to false),
      "extract-extend" to
        ("""
        1 sort bitvec 1
        2 sort bitvec 4
        3 sort bitvec 8
        4 constd 3 160
        5 slice 2 4 7 4
        6 sext 3 5 4
        7 constd 3 250
        8 neq 1 6 7
        9 bad 8
        """ to
          false),
    )

  @ParameterizedTest
  @ValueSource(
    strings =
      [
        "counter-unsafe",
        "counter-safe",
        "swap-safe",
        "two-bads",
        "no-bad",
        "rol-over-width",
        "ror-over-width",
        "rol-over-width-unsafe",
        "array-unsafe",
        "array-safe",
        "extract-extend",
      ]
  )
  fun svLibKeepsReachabilityOfBad(name: String) {
    val (circuit, badReachable) = circuits.getValue(name)
    for (btor2Passes in listOf(true, false)) {
      val xcfa = fromBtor2(circuit.trimIndent(), btor2Passes)
      val message = "$name (btor2Passes=$btor2Passes)"
      assertEquals(badReachable, reachesError(xcfa.procedures.single()), message)

      val program = xcfa.toSvLib()
      val readBack = fromSvLib(program)
      assertEquals(1, readBack.initProcedures.size)
      val main = readBack.procedures.single { it.name == "main" }
      assertEquals(badReachable, reachesError(main), "$message\n$program")
    }
  }

  @Test
  fun logicFollowsTheTypes() {
    assertTrue("(set-logic QF_BV)" in fromBtor2(counter(5).trimIndent(), true).toSvLib())
    assertTrue("(set-logic QF_ABV)" in fromBtor2(memory(7).trimIndent(), true).toSvLib())
  }

  @ParameterizedTest
  @ValueSource(
    strings =
      [
        "bv/count2.btor2",
        "bv/factorial4even.btor2",
        "bv/gcd_1.btor2",
        "bv/anderson.1.prop1-back-serstep.btor2",
        "array/example_index_size_3.btor2",
        "array/test04.btor2",
        "array/test26-2.btor2",
      ]
  )
  fun benchmarkCircuitsCanBeReadBack(name: String) {
    val circuit = Path.of("../btor2xcfa/src/test/resources", name).toFile().readText()
    for (btor2Passes in listOf(true, false)) {
      val main =
        fromSvLib(fromBtor2(circuit, btor2Passes).toSvLib()).procedures.single { it.name == "main" }
      assertTrue(main.edges.any { it.target.error })
    }
  }

  @Test
  fun locationWithoutSuccessorBlocks() {
    val program = xcfaWith(NopLabel).toSvLib()
    assertEquals(2, Regex("\\(assume false\\)").findAll(program).count(), program)
  }

  @Test
  fun namesThatCannotBePrintedAreRefused() {
    val models =
      listOf(
        xcfaWith(NopLabel, Var("state_1", BvType(4)), Var("state_1", BvType(4))),
        xcfaWith(NopLabel, Var("select", BvType(4))),
      )
    models.forEach { assertThrows(UnsupportedOperationException::class.java) { it.toSvLib() } }
  }

  @Test
  fun unsupportedModelsAreRefused() {
    val int = Var("i_0", Int())
    val models =
      listOf(
        xcfaWith(NopLabel, int),
        xcfaWith(JoinLabel(int, EmptyMetaData)),
        xcfaWith(AtomicBeginLabel()),
        xcfaWith(InvokeLabel("f", listOf(), EmptyMetaData)),
        xcfaWith(StmtLabel(Havoc(Var("undeclared_0", BvType(1))))),
      )
    models.forEach { assertThrows(UnsupportedOperationException::class.java) { it.toSvLib() } }
  }

  private fun counter(bound: Int) =
    """
        1 sort bitvec 1
        2 sort bitvec 4
        3 constd 2 0
        4 constd 2 1
        5 constd 2 7
        6 constd 2 $bound
        7 state 2
        8 init 2 7 3
        9 add 2 7 4
        10 and 2 9 5
        11 next 2 7 10
        12 eq 1 7 6
        13 bad 12
        """

  private fun rotation(operator: String, expected: Int) =
    """
        1 sort bitvec 1
        2 sort bitvec 8
        3 constd 2 1
        4 constd 2 9
        5 constd 2 $expected
        6 $operator 2 3 4
        7 neq 1 6 5
        8 bad 7
        """

  private fun memory(value: Int) =
    """
        1 sort bitvec 1
        2 sort bitvec 2
        3 sort bitvec 4
        4 sort array 2 3
        5 constd 3 0
        6 constd 2 1
        7 constd 3 7
        8 constd 3 $value
        9 state 4
        10 init 4 9 5
        11 write 4 9 6 7
        12 next 4 9 11
        13 read 3 9 6
        14 eq 1 13 8
        15 bad 14
        """

  private fun xcfaWith(label: XcfaLabel, vararg vars: VarDecl<*>): XCFA {
    val builder = XcfaBuilder("test")
    val procedure = XcfaProcedureBuilder("main", ProcedurePassManager())
    builder.addEntryPoint(procedure, listOf())
    procedure.createInitLoc()
    vars.forEach { procedure.addVar(it) }
    val target = XcfaLocation("target", metadata = EmptyMetaData)
    procedure.addEdge(XcfaEdge(procedure.initLoc, target, label, EmptyMetaData))
    return builder.build()
  }

  private fun fromBtor2(text: String, btor2Passes: Boolean): XCFA {
    val visitor = Btor2Visitor(NullLogger.getInstance())
    val parser = Btor2Parser(CommonTokenStream(Btor2Lexer(CharStreams.fromString(text))))
    parser.errorHandler = BailErrorStrategy()
    parser.btor2().accept(visitor)
    return Btor2XcfaBuilder()
      .btor2xcfa(visitor.circuit, btor2Passes, ParseContext(), NullLogger.getInstance())
  }

  private fun fromSvLib(program: String): XCFA {
    val file = tempDir.resolve("program.svlib").also { it.writeText(program) }.toFile()
    return FileInputStream(file).use {
      SvLibFrontend()
        .buildXcfa(it, { _, _, _ -> }, NullLogger.getInstance(), ProcedurePassManager())
    }
  }

  /** Explores all concrete states, which are finitely many with fixed havoc values. */
  private fun reachesError(procedure: XcfaProcedure): Boolean {
    val visited = mutableSetOf<Pair<XcfaLocation, Map<*, *>>>()
    val waitlist = ArrayDeque(listOf(procedure.initLoc to MutableValuation()))
    while (waitlist.isNotEmpty()) {
      val (loc, valuation) = waitlist.removeFirst()
      if (loc.error) return true
      if (!visited.add(loc to valuation.toMap().toMap())) continue
      loc.outgoingEdges.forEach { edge ->
        val next = MutableValuation.copyOf(valuation)
        if (execute(edge.label, next)) waitlist.add(edge.target to next)
      }
    }
    return false
  }

  private fun execute(label: XcfaLabel, v: MutableValuation): Boolean =
    when (label) {
      is SequenceLabel -> label.labels.all { execute(it, v) }
      is NopLabel -> true
      is StmtLabel ->
        when (val stmt = label.stmt) {
          is AssignStmt<*> -> {
            v.put(stmt.varDecl, ExprUtils.simplify(stmt.expr, v) as LitExpr<*>)
            true
          }
          is AssumeStmt -> (ExprUtils.simplify(stmt.cond, v) as BoolLitExpr).value
          is HavocStmt<*> -> {
            v.put(stmt.varDecl, zero(stmt.varDecl.type))
            true
          }
          is SkipStmt -> true
          else -> error("unexpected statement: $stmt")
        }
      else -> error("unexpected label: $label")
    }

  private fun zero(type: Type): LitExpr<*> =
    when (type) {
      is BvType -> Bv(BooleanArray(type.size))
      is ArrayType<*, *> ->
        ArrayInitExpr.create<Type, Type>(listOf(), zero(type.elemType), type)
          .eval(MutableValuation())
      else -> error("unexpected type: $type")
    }
}
