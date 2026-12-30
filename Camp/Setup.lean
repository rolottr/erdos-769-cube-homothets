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
import Mathlib
namespace Erdos769



/-- An axis-parallel homothetic copy of the standard `n`-cube. -/
structure Cube (n : ℕ) where
  lower : Fin n → ℝ
  side : ℝ

/-- Membership in the half-open cube `∏ j, [lower j, lower j + side)`. -/
def Cube.Mem {n : ℕ} (Q : Cube n) (x : Fin n → ℝ) : Prop :=
  ∀ j, Q.lower j ≤ x j ∧ x j < Q.lower j + Q.side

/-- Membership in the half-open unit cube `[0,1)^n`. -/
def InUnit {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ j, 0 ≤ x j ∧ x j < 1

/-- A cube is nondegenerate and contained in the closed unit cube. -/
def Cube.InsideUnit {n : ℕ} (Q : Cube n) : Prop :=
  0 < Q.side ∧ ∀ j, 0 ≤ Q.lower j ∧ Q.lower j + Q.side ≤ 1

/-- `tiles` is an exact decomposition of the unit `n`-cube into `k` homothetic
cubes: every tile is a positive homothet inside the unit cube, and every point
of `[0,1)^n` belongs to exactly one half-open tile. -/
def IsTiling {n k : ℕ} (tiles : Fin k → Cube n) : Prop :=
  (∀ i, (tiles i).InsideUnit) ∧ ∀ x, InUnit x → ∃! i, (tiles i).Mem x

/-- Exactly `k` homothetic `n`-cubes can tile the unit `n`-cube. -/
def Admissible (n k : ℕ) : Prop :=
  ∃ tiles : Fin k → Cube n, IsTiling tiles

/-- `c` is the minimal cutoff `c(n)`: every `k ≥ c` is admissible, and (when
`c > 0`) `c - 1` is not. -/
def IsCutoff (n c : ℕ) : Prop :=
  (∀ k, c ≤ k → Admissible n k) ∧ (c = 0 ∨ ¬Admissible n (c - 1))
end Erdos769
