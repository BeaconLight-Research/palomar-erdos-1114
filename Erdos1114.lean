/-
Copyright (c) 2026 Drew Garman / BeaconLight Research. All rights reserved.
Released under the MIT license as described in the file LICENSE.

The theorem statement `Erdos1114.erdos_1114.variants.rolle` is reproduced
verbatim from `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1114.lean`, commit
`fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0).
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 1114 — Rolle's Theorem Separation of Derivative Zeros

This module proves `Erdos1114.erdos_1114.variants.rolle`: if `f : ℝ[X]` has degree `N + 1`
and vanishes at the `N + 1` equally spaced points `a + d * j` (`0 ≤ j ≤ N`, `d > 0`), then
each open interval `(a + d * k, a + d * (k + 1))` (`0 ≤ k < N`) contains a unique zero of
`f.derivative`, and every zero of `f.derivative` lies in one of these `N` intervals.
-/

@[expose] public section

open scoped Polynomial

namespace Erdos1114

private lemma derivative_ne_zero_of_natDegree_eq_succ {N : ℕ} {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1) : f.derivative ≠ 0 := by
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hdegree
  have hlc : f.coeff (N + 1) ≠ 0 := by
    rw [← hdegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hcoeff : f.derivative.coeff N ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    exact mul_ne_zero hlc hN
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact hcoeff rfl

private lemma derivative_natDegree_le {N : ℕ} {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1) : f.derivative.natDegree ≤ N := by
  have h := Polynomial.natDegree_derivative_le f
  omega

private lemma exists_deriv_zero_in_interval {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0)
    (k : ℕ) (hk : k < N) :
    ∃ x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0 := by
  have hab : a + d * (k : ℝ) < a + d * ((k : ℝ) + 1) := by linarith
  have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc (a + d * (k : ℝ)) (a + d * ((k : ℝ) + 1))) :=
    fun x _ => (f.hasDerivAt x).continuousAt.continuousWithinAt
  have heq : f.eval (a + d * (k : ℝ)) = f.eval (a + d * ((k : ℝ) + 1)) := by
    have h1 := hroots k (by omega)
    have h2 := hroots (k + 1) (by omega)
    push_cast at h2
    rw [h1, h2]
  have hderiv : ∀ x ∈ Set.Ioo (a + d * (k : ℝ)) (a + d * ((k : ℝ) + 1)),
      HasDerivAt (fun t => f.eval t) (f.derivative.eval x) x :=
    fun x _ => f.hasDerivAt x
  obtain ⟨x, hxmem, hxd⟩ := exists_hasDerivAt_eq_zero hab hcont heq hderiv
  exact ⟨x, hxmem, hxd⟩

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
  have hf'0 : f.derivative ≠ 0 := derivative_ne_zero_of_natDegree_eq_succ hdegree
  have hf'_deg : f.derivative.natDegree ≤ N := derivative_natDegree_le hdegree
  let r : Fin N → ℝ := fun k =>
    Classical.choose (exists_deriv_zero_in_interval hd hroots k.val k.isLt)
  have hr_spec : ∀ k : Fin N,
      r k ∈ Set.Ioo (a + d * (k.val : ℝ)) (a + d * ((k.val : ℝ) + 1)) ∧
        f.derivative.eval (r k) = 0 :=
    fun k => Classical.choose_spec (exists_deriv_zero_in_interval hd hroots k.val k.isLt)
  have hr_disjoint : ∀ (i j : Fin N),
      r i ∈ Set.Ioo (a + d * (j.val : ℝ)) (a + d * ((j.val : ℝ) + 1)) → i = j := by
    intro i j hij
    have hi := (hr_spec i).1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((i.val : ℝ) + 1) ≤ (j.val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have h1 : a + d * ((i.val : ℝ) + 1) ≤ a + d * (j.val : ℝ) := by nlinarith
      linarith [hi.2, hij.1]
    · have hle : ((j.val : ℝ) + 1) ≤ (i.val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have h1 : a + d * ((j.val : ℝ) + 1) ≤ a + d * (i.val : ℝ) := by nlinarith
      linarith [hi.1, hij.2]
  have hr_inj : Function.Injective r := by
    intro i j hij
    apply hr_disjoint i j
    rw [hij]
    exact (hr_spec j).1
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : S ⊆ f.derivative.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf'0, Polynomial.IsRoot.def]
    exact (hr_spec k).2
  have hroots_card : f.derivative.roots.toFinset.card ≤ N := by
    calc
      f.derivative.roots.toFinset.card ≤ f.derivative.roots.card :=
        Multiset.toFinset_card_le _
      _ ≤ f.derivative.natDegree := Polynomial.card_roots' _
      _ ≤ N := hf'_deg
  have hS_eq : S = f.derivative.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hS_sub (by omega)
  constructor
  · intro k hk
    let kFin : Fin N := ⟨k, hk⟩
    refine ⟨r kFin, hr_spec kFin, ?_⟩
    intro y ⟨hy_mem, hy_zero⟩
    have hy_in : y ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hf'0, Polynomial.IsRoot.def]
      exact hy_zero
    rcases Finset.mem_image.mp hy_in with ⟨j, _, rfl⟩
    have hj : j = kFin := hr_disjoint j kFin hy_mem
    rw [hj]
  · intro x hx
    have hx_in : x ∈ S := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hf'0, Polynomial.IsRoot.def]
      exact hx
    rcases Finset.mem_image.mp hx_in with ⟨k, _, rfl⟩
    exact ⟨k.val, k.isLt, (hr_spec k).1⟩

end Erdos1114
