/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Submission.E101.Main
public import Submission.E101.OfficialBridge

@[expose] public section

/-!
The theorem signature is reproduced verbatim from FormalConjectures/ErdosProblems/588.lean
at e028240a61822d970c933f4656f51da025cf200b. The catalogue attributes
are omitted and the proof uses the transport from the product plane.
-/

open EuclideanGeometry Filter Asymptotics

namespace Erdos588

theorem erdos_588 :
    ∀ k : ℕ, 4 ≤ k →
      (fun n : ℕ ↦ (numLinesWithPointsMax k n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  exact official_of_product erdos_588_proved

end Erdos588
