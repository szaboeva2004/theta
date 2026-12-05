# BTOR2 Frontend

This subproject parses [BTOR2](https://github.com/Boolector/btor2tools) word-level hardware model checking circuits into an intermediate model (_IM_). The `btor2xcfa` subproject turns the _IM_ into an XCFA, which `xcfa-cli` verifies.

```
java -jar theta-xcfa-cli-<version>-all.jar --input circuit.btor2 --input-type BTOR2 [--witness-generation BTOR2]
```

## Supported language

* Bit-vector and array sorts (`sort bitvec`, `sort array`), including `read`, `write`, `ite` and `eq`/`neq` on arrays, and array states initialised with a single element value.
* Constants (`const`, `constd` (negative values too), `consth`, `zero`, `one`, `ones`).
* `input`, `state`, `init`, `next`.
* Logical, arithmetic, shift/rotate, comparison, slice, extension and `concat` operations, and negated operands (`-nid`) on bit-vectors.
* `bad` properties. A circuit with no `bad` is accepted and is trivially safe.

## Limitations

These constructs fail loudly instead of producing a verdict:

* Overflow predicates (`saddo`, `uaddo`, `sdivo`, `smulo`, `ssubo`, `umulo`, `usubo`) and reductions (`redand`, `redor`, `redxor`).
* Properties other than `bad` (`constraint`, `fair`, `justice`, `output`).

The grammar (`src/main/antlr/Btor2.g4`) is not the official one and accepts some invalid circuits; check inputs with `catbtor` first.

## The intermediate model

Every node carries its `nid` and sort, and most own a Theta variable named after their kind and nid (`input_5`, `state_6`, `next_12`, ...).

* Sorts: `Btor2BitvecSort`, `Btor2ArraySort`.
* `Btor2Const`: a constant bit-vector.
* Operations: `Btor2UnaryOperation`, `Btor2BinaryOperation` (including `read`), `Btor2TernaryOperation` (`ite`, `write`), `Btor2SliceOperation`, `Btor2ExtOperation`, `Btor2Comparison`, `Btor2Boolean` (`iff`, `implies`).
* Stateful nodes: `Btor2Input`, `Btor2State`, `Btor2Init`, `Btor2Next`.
* `Btor2Bad`: a safety property.

`Btor2Visitor` builds a `Btor2Circuit`, which groups the nodes into sorts, constants, operations, stateful nodes and properties.

## Transformation to XCFA

`hu.bme.mit.theta.btor2xcfa.Btor2XcfaBuilder` builds a single `main` procedure in which one loop iteration is one clock step:

1. Assign the constants, then initialise the states (`init`, or havoc if a state has none). This leads to the loop head.
2. Havoc every input.
3. Compute the operations in nid order. After the operand of each `bad`, branch to the error location if it holds. `Btor2BadMetaData` on the error location records which `bad` each variable belongs to.
4. Apply every `next` and havoc the states that have none, then jump back to the loop head. BTOR2 updates states simultaneously, so a `next` whose value is another state reads a copy taken before any state changes.

The XCFA passes (LBE, simplification, unused-variable removal) then run on the procedure unless `--no-optimization` is given.

## Witnesses

With `--witness-generation BTOR2`, `xcfa-cli` writes a btorsim-style `witness.sat` for unsafe results. The header (`sat`, then `b<i>` for the violated `bad`) is written in `VerificationLogging.kt`. `Btor2WitnessWriter` adds one `@k` frame per step, filled from the concretized trace.

Inputs are numbered by their position among the circuit's `input` lines. The writer re-parses the circuit to get these positions, because the passes may remove unused inputs from the XCFA. Bit-vector inputs are written as `<pos> <bits>` and array inputs as one `<pos> [<index>] <element>` line per element. btorsim reads an unlisted element as zero. When the model's default element is non-zero, every index of an index sort up to 12 bits wide is listed. For wider index sorts, only the indices seen in the trace or among the circuit's constants are listed.

The `#0` frame is left empty, so btorsim reads states that have no `init` as zero.
