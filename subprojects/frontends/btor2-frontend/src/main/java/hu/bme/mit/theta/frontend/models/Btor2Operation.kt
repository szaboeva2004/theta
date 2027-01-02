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
package hu.bme.mit.theta.frontend.models

import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.Stmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs
import hu.bme.mit.theta.core.type.anytype.IteExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayReadExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayWriteExpr
import hu.bme.mit.theta.core.type.booltype.IffExpr
import hu.bme.mit.theta.core.type.booltype.ImplyExpr
import hu.bme.mit.theta.core.type.bvtype.*
import hu.bme.mit.theta.core.type.bvtype.BvExprs.Eq
import hu.bme.mit.theta.core.type.bvtype.BvExprs.Not
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.TypeUtils.checkAllTypesEqual
import java.math.BigInteger

fun getOperandRef(operand: Btor2Node, negated: Boolean = false): Expr<BvType> {
  return if (negated) {
    Not(operand.getVar()!!.ref as Expr<BvType>) as Expr<BvType>
  } else {
    operand.getVar()!!.ref as Expr<BvType>
  }
}

fun getAnyOperandRef(operand: Btor2Node, negated: Boolean = false): Expr<*> {
  if (operand.sort !is Btor2ArraySort) return getOperandRef(operand, negated)
  if (negated) throw UnsupportedOperationException("Negated array operand ${operand.nid}")
  return operand.getVar()!!.ref
}

abstract class Btor2Operation(id: UInt, sort: Btor2Sort) : Btor2Node(id, sort) {
  abstract fun getStmt(): Stmt
}

// Operators
data class Btor2UnaryOperation(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2UnaryOperator,
  val operand: Btor2Node,
) : Btor2Operation(nid, sort) {
  val value = Decls.Var("unary_$nid", sort.bvType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<BvType> {
    val one = BvExprs.Bv(booleanArrayOf(true)) as Expr<BvType>
    return when (operator) {
      Btor2UnaryOperator.NOT -> BvNotExpr.of(getOperandRef(operand))
      Btor2UnaryOperator.INC -> BvAddExpr.create(mutableListOf(getOperandRef(operand), one))
      Btor2UnaryOperator.DEC -> BvSubExpr.create(getOperandRef(operand), one)
      Btor2UnaryOperator.NEG -> BvNegExpr.of(getOperandRef(operand))
      Btor2UnaryOperator.REDAND -> throw NotImplementedError("Reduce operations not implemented in Theta.")
      Btor2UnaryOperator.REDOR -> throw NotImplementedError("Reduce operations not implemented in Theta.")
      Btor2UnaryOperator.REDXOR -> throw NotImplementedError("Reduce operations not implemented in Theta.")
    }
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return AssignStmt.of(value, getExpr())
  }
}

data class Btor2ExtOperation(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2ExtOperator,
  val operand: Btor2Node,
  val w: UInt,
) : Btor2Operation(nid, sort) {
  val value = Decls.Var("ext_$nid", sort.bvType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<BvType> {
    val ogLength = (operand.sort as? Btor2BitvecSort)?.width?.toInt()
    val wLength = w.toInt()
    val newLength =
      ogLength?.plus(wLength)
        ?: throw IllegalArgumentException("Operand sort width is null or not defined")
    return when (operator) {
      Btor2ExtOperator.SEXT -> BvSExtExpr.create(getOperandRef(operand), BvType.of(newLength))
      Btor2ExtOperator.UEXT -> BvZExtExpr.create(getOperandRef(operand), BvType.of(newLength))
    }
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return AssignStmt.of(value, getExpr())
  }
}

data class Btor2SliceOperation(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operand: Btor2Node,
  val u: BigInteger,
  val l: BigInteger,
) : Btor2Operation(nid, sort) {
  val value = Decls.Var("slice_$nid", sort.bvType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<BvType> {
    val newU: BigInteger = u + BigInteger.valueOf(1)
    return BvExtractExpr.create(getOperandRef(operand), IntLitExpr.of(l), IntLitExpr.of(newU))
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return AssignStmt.of(value, getExpr())
  }
}

data class Btor2BinaryOperation(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2BinaryOperator,
  val op1: Btor2Node,
  val op2: Btor2Node,
  val opd1_negated: Boolean,
  val opd2_negated: Boolean,
) : Btor2Operation(nid, sort) {
  // READ yields the element sort, which is an array for nested arrays. The rest are bit-vector only.
  val value =
    Decls.Var(
      "binary_$nid",
      if (operator == Btor2BinaryOperator.READ) sort.getType() else sort.bvType(),
    )

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<*> {
    val op1Expr = getOperandRef(op1, opd1_negated)
    val op2Expr = getOperandRef(op2, opd2_negated)

    return when (operator) {
      Btor2BinaryOperator.ADD -> BvAddExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.AND -> BvAndExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.NAND ->
        BvNotExpr.create(BvAndExpr.create(mutableListOf(op1Expr, op2Expr)))
      Btor2BinaryOperator.NOR -> BvNotExpr.create(BvOrExpr.create(mutableListOf(op1Expr, op2Expr)))
      Btor2BinaryOperator.OR -> BvOrExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.XNOR ->
        BvNotExpr.create(BvXorExpr.create(mutableListOf(op1Expr, op2Expr)))
      Btor2BinaryOperator.XOR -> BvXorExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.MUL -> BvMulExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.SUB -> BvSubExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.UDIV -> BvUDivExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.UREM -> BvURemExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.SDIV -> BvSDivExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.SREM -> BvSRemExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.SMOD -> BvSModExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.CONCAT -> BvConcatExpr.create(mutableListOf(op1Expr, op2Expr))
      Btor2BinaryOperator.SADDO -> TODO("Signed addition with overflow not implemented yet")
      Btor2BinaryOperator.SDIVO -> TODO("Signed division with overflow not implemented yet")
      Btor2BinaryOperator.SMULO -> TODO("Signed multiplication with overflow not implemented yet")
      Btor2BinaryOperator.SSUBO -> TODO("Signed subtraction with overflow not implemented yet")
      Btor2BinaryOperator.UADDO -> TODO("Unsigned addition with overflow not implemented yet")
      Btor2BinaryOperator.UMULO -> TODO("Unsigned multiplication with overflow not implemented yet")
      Btor2BinaryOperator.USUBO -> TODO("Unsigned subtraction with overflow not implemented yet")
      Btor2BinaryOperator.ROL -> BvRotateLeftExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.ROR -> BvRotateRightExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.SLL -> BvShiftLeftExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.SRA -> BvArithShiftRightExpr.of(op1Expr, op2Expr)
      Btor2BinaryOperator.SRL -> BvLogicShiftRightExpr.create(op1Expr, op2Expr)
      Btor2BinaryOperator.READ ->
        ArrayReadExpr.create<Type, Type>(getAnyOperandRef(op1), op2Expr)
    }
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return when (operator) {
      Btor2BinaryOperator.ADD -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.AND -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.NAND -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.NOR -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.OR -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.XNOR -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.XOR -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.MUL -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SUB -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.UDIV -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.UREM -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SDIV -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SREM -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SMOD -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.CONCAT -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SADDO -> TODO("Signed addition with overflow not implemented yet")
      Btor2BinaryOperator.SDIVO -> TODO("Signed division with overflow not implemented yet")
      Btor2BinaryOperator.SMULO -> TODO("Signed multiplication with overflow not implemented yet")
      Btor2BinaryOperator.SSUBO -> TODO("Signed subtraction with overflow not implemented yet")
      Btor2BinaryOperator.UADDO -> TODO("Unsigned addition with overflow not implemented yet")
      Btor2BinaryOperator.UMULO -> TODO("Unsigned multiplication with overflow not implemented yet")
      Btor2BinaryOperator.USUBO -> TODO("Unsigned subtraction with overflow not implemented yet")
      Btor2BinaryOperator.ROL -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.ROR -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SLL -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SRA -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.SRL -> AssignStmt.create<Type>(value, getExpr())
      Btor2BinaryOperator.READ -> AssignStmt.create<Type>(value, getExpr())
    }
  }
}

data class Btor2Comparison(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2ComparisonOperator,
  val op1: Btor2Node,
  val op2: Btor2Node,
  val opd1_negated: Boolean,
  val opd2_negated: Boolean,
) : Btor2Operation(nid, sort) {
  val value = Decls.Var("comparison_$nid", sort.bvType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<BvType> {
    if (op1.sort is Btor2ArraySort) return arrayEquality()
    val op1_expr = getOperandRef(op1, opd1_negated)
    val op2_expr = getOperandRef(op2, opd2_negated)
    return when (operator) {
      Btor2ComparisonOperator.EQ ->
        IteExpr.of(
          BvEqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.NEQ ->
        IteExpr.of(
          BvNeqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.SLT ->
        IteExpr.of(
          BvSLtExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.SLTE ->
        IteExpr.of(
          BvSLeqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.SGT ->
        IteExpr.of(
          BvSGtExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.SGTE ->
        IteExpr.of(
          BvSGeqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.ULT ->
        IteExpr.of(
          BvULtExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.ULTE ->
        IteExpr.of(
          BvULeqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.UGT ->
        IteExpr.of(
          BvUGtExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2ComparisonOperator.UGTE ->
        IteExpr.of(
          BvUGeqExpr.create(op1_expr, op2_expr),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
    }
  }

  private fun arrayEquality(): Expr<BvType> {
    val lhs = getAnyOperandRef(op1, opd1_negated)
    val rhs = getAnyOperandRef(op2, opd2_negated)
    val cond =
      when (operator) {
        Btor2ComparisonOperator.EQ -> AbstractExprs.Eq(lhs, rhs)
        Btor2ComparisonOperator.NEQ -> AbstractExprs.Neq(lhs, rhs)
        else -> throw UnsupportedOperationException("$operator is not defined on arrays")
      }
    return IteExpr.of(
      cond,
      BvExprs.Bv(BooleanArray(1) { true }),
      BvExprs.Bv(BooleanArray(1) { false }),
    )
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return when (operator) {
      Btor2ComparisonOperator.EQ -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.NEQ -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.SLT -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.SLTE -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.SGT -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.SGTE -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.ULT -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.ULTE -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.UGT -> AssignStmt.of(value, getExpr())
      Btor2ComparisonOperator.UGTE -> AssignStmt.of(value, getExpr())
    }
  }
}

data class Btor2Boolean(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2BooleanOperator,
  val op1: Btor2Node,
  val op2: Btor2Node,
  val opd1_negated: Boolean,
  val opd2_negated: Boolean,
) : Btor2Operation(nid, sort) {

  val value = Decls.Var("boolean_$nid", sort.bvType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<BvType> {
    return when (operator) {
      Btor2BooleanOperator.IFF ->
        IteExpr.of(
          IffExpr.create(getOperandRef(op1, opd1_negated), getOperandRef(op2, opd2_negated)),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
      Btor2BooleanOperator.IMPLIES ->
        IteExpr.of(
          ImplyExpr.create(getOperandRef(op1, opd1_negated), getOperandRef(op2, opd2_negated)),
          BvExprs.Bv(BooleanArray(1) { true }),
          BvExprs.Bv(BooleanArray(1) { false }),
        )
    }
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return AssignStmt.of(value, getExpr())
  }
}

data class Btor2TernaryOperation(
  override val nid: UInt,
  override val sort: Btor2Sort,
  val operator: Btor2TernaryOperator,
  val op1: Btor2Node,
  val op2: Btor2Node,
  val op3: Btor2Node,
  val negated1: Boolean,
  val negated2: Boolean,
  val negated3: Boolean,
) : Btor2Operation(nid, sort) {
  // ITE may yield a bit-vector or an array, WRITE an array, so the result type follows the sort.
  val value = Decls.Var("ternary_$nid", sort.getType())

  override fun getVar(): VarDecl<*>? {
    return value
  }

  override fun getExpr(): Expr<*> {
    return when (operator) {
      Btor2TernaryOperator.ITE -> {
        checkAllTypesEqual(op1.getExpr(), BvExprs.Bv(BooleanArray(1) { true }))
        val op1ExprBool = Eq(getOperandRef(op1, negated1), BvExprs.Bv(BooleanArray(1) { true }))
        val thenExpr = getAnyOperandRef(op2, negated2) as Expr<Type>
        val elseExpr = getAnyOperandRef(op3, negated3) as Expr<Type>
        checkAllTypesEqual(thenExpr, elseExpr)
        IteExpr.of(op1ExprBool, thenExpr, elseExpr)
      }
      Btor2TernaryOperator.WRITE ->
        ArrayWriteExpr.create<Type, Type>(
          getAnyOperandRef(op1, negated1),
          getOperandRef(op2, negated2),
          getOperandRef(op3, negated3),
        )
    }
  }

  override fun <R, P> accept(visitor: Btor2NodeVisitor<R, P>, param: P): R {
    return visitor.visit(this, param)
  }

  override fun getStmt(): Stmt {
    return AssignStmt.create<Type>(value, getExpr())
  }
}
