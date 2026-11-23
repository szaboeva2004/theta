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
package hu.bme.mit.theta.btor2xcfa

import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.type.booltype.BoolExprs
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.frontend.Btor2BadMetaData
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.models.*
import hu.bme.mit.theta.frontend.transformation.grammar.preprocess.ArithmeticTrait
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.Btor2EmptyPass
import hu.bme.mit.theta.xcfa.passes.Btor2Passes
import hu.bme.mit.theta.xcfa.utils.AssignStmtLabel

class Btor2XcfaBuilder {

  private var i: Int = 1

  fun btor2xcfa(
    circuit: Btor2Circuit,
    btor2Passes: Boolean,
    parseContext: ParseContext,
    uniqueLogger: Logger,
  ): XCFA {
    check(circuit.properties.isNotEmpty(), { "Circuit has no error property" })

    val xcfaBuilder = XcfaBuilder("Btor2XCFA")
    parseContext.addArithmeticTrait(ArithmeticTrait.BITWISE)
    if (circuit.sorts.values.any { it is Btor2ArraySort })
      parseContext.addArithmeticTrait(ArithmeticTrait.ARR)
    val procBuilder =
      XcfaProcedureBuilder(
        "main",
        if (btor2Passes) Btor2EmptyPass() else Btor2Passes(parseContext, uniqueLogger),
      )

    xcfaBuilder.addEntryPoint(procBuilder, emptyList())
    procBuilder.createInitLoc()

    circuit.nodes.forEach() { it.value.getVar()?.let { varDecl -> procBuilder.addVar(varDecl) } }

    var lastLoc = procBuilder.initLoc
    var newLoc = nextLoc(false, false, false)

    // add values to constants
    val constEdge =
      XcfaEdge(
        lastLoc,
        newLoc,
        SequenceLabel(
          circuit.constants.values
            .map {
              AssignStmtLabel(it.getVar()!!.ref, BvLitExpr.of(it.value), metadata = EmptyMetaData)
            }
            .toList()
        ),
        EmptyMetaData,
      )
    procBuilder.addEdge(constEdge)
    i++
    lastLoc = newLoc

    // Initializations
    newLoc = nextLoc(false, false, false)
    procBuilder.addLoc(newLoc)
    val stateInitMap: MutableMap<Btor2State, Btor2Init?> = mutableMapOf()
    for (init in circuit.states.values.filter { it is Btor2Init }) {
      stateInitMap[init.state!!] = (init as Btor2Init)
    }

    val edge =
      XcfaEdge(
        lastLoc,
        newLoc,
        SequenceLabel(
          circuit.states.values
            .filter { it is Btor2State }
            .map {
              StmtLabel(
                if (it in stateInitMap.keys) {
                  stateInitMap[it]!!.getStmt()
                } else {
                  HavocStmt.of(it.getVar())
                },
                metadata = EmptyMetaData,
              )
            }
            .toList()
        ),
        EmptyMetaData,
      )
    procBuilder.addEdge(edge)
    lastLoc = newLoc
    val loopHeadLoc = newLoc

    // Havoc initial value of input variables
    if (circuit.states.values.filter { it is Btor2Input }.isNotEmpty()) {
      newLoc = nextLoc(false, false, false)
      procBuilder.addLoc(newLoc)
      val edge =
        XcfaEdge(
          lastLoc,
          newLoc,
          SequenceLabel(
            circuit.states.values
              .filter { it is Btor2Input }
              .map { StmtLabel(it.getStmt(), metadata = EmptyMetaData) }
              .toList()
          ),
          EmptyMetaData,
        )
      procBuilder.addEdge(edge)
      lastLoc = newLoc
    }
    var badIndex = 0
    val badMetaData = Btor2BadMetaData(mutableMapOf<Int, VarDecl<*>>())
    // Add operations
    circuit.ops.forEach() {
      val loc = nextLoc(false, false, false)

      procBuilder.addLoc(loc)

      val edge = XcfaEdge(lastLoc, loc, StmtLabel(it.value.getStmt()), EmptyMetaData)
      procBuilder.addEdge(edge)
      lastLoc = loc
      if (circuit.properties.values.any { property -> property.operand.nid == it.value.nid }) {

        val badProperty =
          circuit.properties.values.find { property -> property.operand.nid == it.value.nid }
        badMetaData.badMap[badIndex] = badProperty!!.operand.getVar()!!
        procBuilder.createErrorLoc(badMetaData)
        procBuilder.addEdge(
          XcfaEdge(
            lastLoc,
            procBuilder.errorLoc.get(),
            StmtLabel(AssumeStmt.of(badProperty!!.getExpr())),
            EmptyMetaData,
          )
        )
        newLoc = nextLoc(false, false, false)
        procBuilder.addEdge(
          XcfaEdge(
            lastLoc,
            newLoc,
            StmtLabel(AssumeStmt.of(BoolExprs.Not(badProperty!!.getExpr()))),
            EmptyMetaData,
          )
        )
        badIndex++
        lastLoc = newLoc
      }
    }

    // Close circuit (update state values with nexts, havoc otherwise)
    var nexts = circuit.states.values.filter { it is Btor2Next }.toList()
    var statesWithNext = nexts.map { (it as Btor2Next).state }.toSet()
    var statesWithoutNext =
      circuit.states.values
        .filter { it is Btor2State }
        .filter { !statesWithNext.contains(it) }
        .toList()

    nexts.forEach {
      newLoc = nextLoc(false, false, false)
      procBuilder.addEdge(XcfaEdge(lastLoc, newLoc, StmtLabel(it.getStmt()), EmptyMetaData))
      lastLoc = newLoc
    }

    statesWithoutNext.forEach {
      newLoc = nextLoc(false, false, false)
      procBuilder.addEdge(
        XcfaEdge(lastLoc, newLoc, StmtLabel(HavocStmt.of(it.getVar()!!)), EmptyMetaData)
      )
      lastLoc = newLoc
    }

    procBuilder.addEdge(XcfaEdge(lastLoc, loopHeadLoc, metadata = EmptyMetaData))
    return xcfaBuilder.build()
  }

  private fun nextLoc(initial: Boolean, final: Boolean, error: Boolean): XcfaLocation {
    val loc = XcfaLocation("l${i}", initial, final, error, EmptyMetaData)
    i++
    return loc
  }
}
