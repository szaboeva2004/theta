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

package hu.bme.mit.theta.xcfa.witnesses

import java.io.File
import java.io.FileOutputStream

/** The value of one BTOR2 input in one frame of a btorsim-style witness. */
sealed interface Btor2WitnessValue {
  /** A bit-vector value, MSB first, e.g. `0101`. */
  data class Bitvec(val bits: String) : Btor2WitnessValue

  /**
   * An array value as explicit `[index] element` pairs (binary strings, MSB first). Indices not
   * listed are zero in btorsim, so every non-zero element has to be listed.
   */
  data class Array(val elements: List<Pair<String, String>>) : Btor2WitnessValue
}

/**
 * A btorsim witness body: one frame per step, each mapping an input's position (its index among the
 * circuit's `input` lines, in declaration order) to its value.
 */
class Btor2Witness {
  private val frames = mutableListOf<Map<Int, Btor2WitnessValue>>()

  fun addFrame(inputs: Map<Int, Btor2WitnessValue>) {
    frames.add(inputs.toSortedMap())
  }

  fun serialize(witnessFile: File) {
    FileOutputStream(witnessFile, true).bufferedWriter().use { out ->
      out.appendLine("#0")
      frames.forEachIndexed { frameIndex, inputs ->
        out.appendLine("@$frameIndex")
        inputs.forEach { (position, value) ->
          when (value) {
            is Btor2WitnessValue.Bitvec -> out.appendLine("$position ${value.bits}")
            is Btor2WitnessValue.Array ->
              value.elements.forEach { (index, element) ->
                out.appendLine("$position [$index] $element")
              }
          }
        }
      }
      out.appendLine(".")
    }
  }
}
