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

import hu.bme.mit.theta.core.decl.Decl
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.stmt.SkipStmt
import hu.bme.mit.theta.core.stmt.Stmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.PrimeExpr
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.anytype.Reference
import hu.bme.mit.theta.core.type.arraytype.ArrayInitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayLitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayType
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.QuantifiedExpr
import hu.bme.mit.theta.core.type.bvtype.BvExtractExpr
import hu.bme.mit.theta.core.type.bvtype.BvRotateLeftExpr
import hu.bme.mit.theta.core.type.bvtype.BvRotateRightExpr
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.type.bvtype.BvURemExpr
import hu.bme.mit.theta.core.type.functype.FuncAppExpr
import hu.bme.mit.theta.core.utils.BvUtils.bigIntegerToNeutralBvLitExpr
import hu.bme.mit.theta.frontend.svlib.SvLibExprTransformer
import hu.bme.mit.theta.xcfa.model.FenceLabel
import hu.bme.mit.theta.xcfa.model.InvokeLabel
import hu.bme.mit.theta.xcfa.model.JoinLabel
import hu.bme.mit.theta.xcfa.model.NondetLabel
import hu.bme.mit.theta.xcfa.model.NopLabel
import hu.bme.mit.theta.xcfa.model.ReturnLabel
import hu.bme.mit.theta.xcfa.model.SequenceLabel
import hu.bme.mit.theta.xcfa.model.StartLabel
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure

/**
 * Transforms an [XCFA] to an SV-LIB program that is correct iff the error location of the XCFA is
 * unreachable. The logic is `QF_BV`, or `QF_ABV` if the model has arrays.
 *
 * Supports the models that BTOR2 circuits are translated to: a single procedure without parameters
 * and global variables, over Booleans, bit-vectors and arrays of bit-vectors.
 *
 * @throws UnsupportedOperationException if the model cannot be expressed exactly
 */
fun XCFA.toSvLib(): String {
  if (unsafeUnrollUsed) unsupported("a model with incompletely unrolled loops")
  if (overApproximatedVars.isNotEmpty()) unsupported("a model with over-approximated variables")
  if (globalVars.isNotEmpty()) unsupported("global variables")
  val procedure =
    procedures.singleOrNull() ?: unsupported("a model with ${procedures.size} procedures")
  if (initProcedures.map { it.first } != listOf(procedure)) unsupported("multiple entry points")
  return SvLibProcedureWriter(procedure).write()
}

private const val PROCEDURE_NAME = "main"
private const val ERROR_TAG = "reach_error"

// the number at the end rules out SMT-LIB keywords and theory symbols, such as `select`
private val VAR_NAME = Regex("[A-Za-z]+_[0-9]+")
private val LOC_NAME = Regex("[A-Za-z_][A-Za-z0-9_]*")

private fun unsupported(what: String): Nothing =
  throw UnsupportedOperationException("XCFA to SV-LIB transformation does not support $what")

private class SvLibProcedureWriter(private val procedure: XcfaProcedure) {
  private val vars: Set<VarDecl<*>> = procedure.vars
  private val locs: List<XcfaLocation> = reachableLocs()
  private val exprTransformer = SvLibExprTransformer()
  private val exportedExprs = HashMap<Expr<*>, Expr<*>>()
  private var hasArrays = false

  init {
    if (procedure.params.isNotEmpty()) unsupported("parameters of the entry procedure")
    if (procedure.prop != True()) unsupported("procedure property ${procedure.prop}")
    checkNames()
  }

  /** BTOR2 names are printed unchanged, so they must be unique and must not need quoting. */
  private fun checkNames() {
    vars
      .firstOrNull { !it.name.matches(VAR_NAME) }
      ?.let { unsupported("variable name '${it.name}'") }
    locs
      .firstOrNull { !it.name.matches(LOC_NAME) }
      ?.let { unsupported("location name '${it.name}'") }
    val names = vars.map { it.name } + locs.map { it.name }
    if (names.toSet().size != names.size) unsupported("duplicate names")
  }

  fun write(): String {
    val declarations = vars.map { "(${it.name} ${sortOf(it.type)})" }
    val body = locs.flatMapIndexed { i, loc -> loc.toStatements(locs.getOrNull(i + 1)) }
    // stated even if no error location is reachable, so that the program always has a property
    val violation = "(! (sequence) :tag $ERROR_TAG :check-true false)"
    val errorBlock =
      locs.filter { it.error }.map { "(label ${it.name})" } + violation + "(assume false)"

    return buildString {
      appendLine("; generated by Theta")
      appendLine("; https://github.com/ftsrg/theta/")
      appendLine()
      appendLine("(set-logic ${if (hasArrays) "QF_ABV" else "QF_BV"})")
      appendLine("(set-info :format-version \"1.0\")")
      appendLine()
      appendLine("(define-proc $PROCEDURE_NAME")
      appendLine("  ()")
      appendLine("  ()")
      appendLine("  (${declarations.joinToString("\n   ")})")
      appendLine("  (sequence")
      (body + errorBlock).forEach { appendLine("    $it") }
      appendLine("  ))")
      appendLine()
      appendLine("(verify-call $PROCEDURE_NAME ())")
    }
  }

  /** Depth-first order, so that a location is mostly followed by its successor. */
  private fun reachableLocs(): List<XcfaLocation> {
    val visited = LinkedHashSet<XcfaLocation>()
    val stack = ArrayDeque(listOf(procedure.initLoc))
    while (stack.isNotEmpty()) {
      val loc = stack.removeLast()
      if (visited.add(loc) && !loc.error) {
        loc.outgoingEdges.reversed().forEach { stack.addLast(it.target) }
      }
    }
    return visited.toList()
  }

  private fun XcfaLocation.toStatements(next: XcfaLocation?): List<String> {
    if (error) return emptyList()
    val edges = outgoingEdges.toList()
    if (final && edges.isNotEmpty()) unsupported("outgoing edges of the final location")
    val steps =
      when {
        final -> listOf("(return)")
        // no execution continues from here, unlike at the end of a procedure
        edges.isEmpty() -> listOf("(assume false)")
        edges.size == 1 -> {
          val fallsThrough = edges.single().target == next && !next.error
          edges.single().label.toStatements() +
            if (fallsThrough) emptyList() else listOf(edges.single().toGoto())
        }
        else -> listOf(choice(edges.map { it.label.toStatements() + it.toGoto() }))
      }
    return listOf("(label $name)") + steps
  }

  private fun XcfaEdge.toGoto() = "(goto ${target.name})"

  private fun choice(branches: List<List<String>>) =
    branches.joinToString("", "(choice", ")") { "\n      (sequence ${it.joinToString(" ")})" }

  private fun XcfaLabel.toStatements(): List<String> =
    when (this) {
      is NopLabel -> emptyList()
      is SequenceLabel -> labels.flatMap { it.toStatements() }
      is NondetLabel ->
        if (labels.isEmpty()) unsupported("an empty nondeterministic label")
        else listOf(choice(labels.map { it.toStatements() }))
      is StmtLabel -> stmt.toStatements()
      is InvokeLabel,
      is ReturnLabel,
      is StartLabel,
      is JoinLabel,
      is FenceLabel -> unsupported("label $this")
    }

  private fun Stmt.toStatements(): List<String> =
    when (this) {
      is SkipStmt -> emptyList()
      is AssumeStmt -> listOf("(assume ${termOf(cond)})")
      is AssignStmt<*> -> listOf("(assign (${nameOf(varDecl)} ${termOf(expr)}))")
      is HavocStmt<*> -> listOf("(havoc ${nameOf(varDecl)})")
      else -> unsupported("statement $this")
    }

  private fun nameOf(decl: Decl<*>): String {
    if (decl !in vars) unsupported("symbol '${decl.name}', which is not a variable of the procedure")
    return decl.name
  }

  private fun termOf(expr: Expr<*>) = exprTransformer.toTerm(expr.export())

  private fun sortOf(type: Type): String {
    checkType(type)
    return exprTransformer.toSort(type)
  }

  private fun checkType(type: Type) {
    when (type) {
      is BoolType,
      is BvType -> {}
      is ArrayType<*, *> -> {
        if (type.indexType !is BvType || type.elemType !is BvType) unsupported("type $type")
        hasArrays = true
      }
      else -> unsupported("type $type")
    }
  }

  /** Refuses or rewrites what would not be printed faithfully. */
  private fun Expr<*>.export(): Expr<*> {
    exportedExprs[this]?.let {
      return it
    }
    checkType(type)
    val result =
      when (this) {
        is RefExpr<*> -> also { nameOf(decl) }
        is ArrayLitExpr<*, *> -> {
          val indices = elements.map { it.get1() }
          if (indices.toSet().size != indices.size) unsupported("repeated indices in $this")
          this
        }
        is LitExpr<*> -> this
        is Dereference<*, *, *>,
        is Reference<*, *>,
        is PrimeExpr<*>,
        is QuantifiedExpr,
        is FuncAppExpr<*, *> -> unsupported("expression $this")
        is ArrayInitExpr<*, *> -> {
          if (elements.isNotEmpty()) unsupported("array initializer with elements: $this")
          withOps(ops.map { it.export() })
        }
        // the bounds are integer literals, which are indices of the printed operator
        is BvExtractExpr -> BvExtractExpr.of(bitvec.exportBv(), from, until)
        is BvRotateLeftExpr -> BvRotateLeftExpr.of(leftOp.exportBv(), rotation(rightOp))
        is BvRotateRightExpr -> BvRotateRightExpr.of(leftOp.exportBv(), rotation(rightOp))
        else -> withOps(ops.map { it.export() })
      }
    exportedExprs[this] = result
    return result
  }

  @Suppress("UNCHECKED_CAST")
  private fun Expr<BvType>.exportBv(): Expr<BvType> = export() as Expr<BvType>

  /** Rotations are printed as two shifts, which is only correct up to the width of the operand. */
  private fun rotation(amount: Expr<BvType>): Expr<BvType> {
    val width = amount.type.size
    return BvURemExpr.of(
      amount.exportBv(),
      bigIntegerToNeutralBvLitExpr(width.toBigInteger(), width),
    )
  }
}
