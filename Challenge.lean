/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The theorem statement `Erdos1114.erdos_1114.variants.rolle` is reproduced
verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1114.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0). All other material
in this repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Erdős Problem 1114 — Rolle's Theorem Separation of Derivative Zeros

This challenge module states the exact variant
`Erdos1114.erdos_1114.variants.rolle` from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1114.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`), using only Mathlib imports.

*References:*
- E. Bálint, *Proof of a conjecture of P. Erdős*, Mat. Lapok **11** (1960), 33–40.
- L. Lorch, *Some monotonicity properties of polynomials with equally spaced zeros*,
  Acta Math. Acad. Sci. Hungar. **27** (1976), 293–300.
- Erdős Problems, Problem 1114, https://www.erdosproblems.com/1114.
-/

@[expose] public section

open scoped Polynomial

namespace Erdos1114

/--
All the zeros of $f'(x)$ are all distinct real numbers in $(a_0,a_n)$ by Rolle's theorem.

Precisely, for $f$ as in `erdos_1114` (degree $N+1$, roots $a+jd$ for $0\le j\le N$), each
interval $(a+kd,a+(k+1)d)$ with $k<N$ contains exactly one zero of $f'$, and every zero of $f'$
lies in one of these intervals.
-/
theorem erdos_1114.variants.rolle {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) := by
  sorry

end Erdos1114
