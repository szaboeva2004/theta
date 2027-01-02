# xcfa/xcfa2svlib — notes for editing this module

Gradle module: `:theta-xcfa2svlib`. It turns an XCFA into an SV-LIB program, as the last step of the chain BTOR2 -> XCFA -> SV-LIB. It is the inverse direction of [svlib-frontend](../../frontends/svlib-frontend), which parses SV-LIB into an XCFA.

The entry point is `XCFA.toSvLib()` in [Xcfa2Svlib.kt](src/main/java/hu/bme/mit/theta/xcfa2svlib/Xcfa2Svlib.kt). `xcfa-cli` calls it from `AnalysisLogging.kt` under `--enable-svlib-serialization`, and writes `xcfa.svlib` to the output directory:

`--input circuit.btor2 --input-type BTOR2 --backend NONE --enable-svlib-serialization --output-directory out`

## Build and test

- `./gradlew :theta-xcfa2svlib:test` (needs JDK 21).
- `Xcfa2SvlibTest` takes BTOR2 circuits through the whole chain, reads the program back with `SvLibFrontend`, and runs both XCFAs concretely to compare whether the bad state is reachable. Add a circuit there for every new construct.

## Supported models

- One procedure without parameters, no global variables: what `Btor2XcfaBuilder` creates.
- Types `Bool`, `(_ BitVec n)` and arrays from bit-vectors to bit-vectors. The logic is `QF_BV`, or `QF_ABV` if an array occurs.
- Everything else throws `UnsupportedOperationException`.

## Shape of the output

- Every reachable location is a `label`. A single outgoing edge is emitted inline, several ones as a `choice`, and each edge ends in a `goto` unless its target is the next statement.
- A location without outgoing edges is `(assume false)`, the final location is `(return)`.
- The error location is an empty statement with `:check-true false`. It is always emitted, so a circuit without `bad` also states a (trivially true) property.

## Constraints on the implementation

1. **Refuse what cannot be expressed exactly.** `XcfaLabel` is a sealed class, so match it with an exhaustive `when` and no silent `else`. Dropping a label changes the verdict of the output.
2. **Expressions are checked and rewritten in `export()` before printing.** `GenericSmtLibExprTransformer` prints a rotation as two shifts, which is wrong if the amount exceeds the width, so the amount is reduced first. Refuse or rewrite any other expression whose printed form differs from its Theta semantics.
3. **Names are checked, not changed** (`checkNames`): BTOR2 variables (`<kind>_<nid>`) and locations are already unique simple symbols, so they are printed as they are. Duplicates, and names that could clash with SMT-LIB symbols, are refused. Supporting another frontend needs renaming here.
4. **The initial location is printed first** (`reachableLocs`), because an SV-LIB sequence starts at its first statement. `XcfaProcedure.locs` does not guarantee an order.
5. **Procedures and parameters are not supported yet.** SV-LIB declares inputs, outputs and locals separately (`ParamDirection.IN`, `OUT` and the procedure's variables), and has no direct counterpart for `INOUT`.
