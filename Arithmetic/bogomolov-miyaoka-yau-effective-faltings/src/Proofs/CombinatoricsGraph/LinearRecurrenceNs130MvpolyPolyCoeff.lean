import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ : ℕ}

theorem CoreArithmeticEchelonNs.mvpoly_poly_coeff_eq_zero_lem_16 (h : CoreArithmeticEchelonNs A γ) {j : ℕ} (hj : 2 * γ ≤ j) : ∃ y ∈ A, CoreArithmeticEchelonNs2 j y := by
  by_contra coeff_ne_zero_of_val_lem
  set G := {i : ℕ | ∀ y ∈ A, y.order ≠ -i}
  have hsub : (Finset.range (j + 1) : Set ℕ) ⊆ G ∪ (fun i => j - i) '' G := fun i hi => by
    have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    by_contra hmem
    rw [mem_union, not_or] at hmem
    obtain ⟨y, hy, hy'⟩ := not_not.1 (mt abs_iff_lem_132.2 hmem.1)
    obtain ⟨z, hz, hz'⟩ := not_not.1 (mt (abs_iff_lem_132 (j := j - i)).2 fun e => hmem.2 ⟨j - i, e, Nat.sub_sub_self hi'⟩)
    exact coeff_ne_zero_of_val_lem ⟨y * z, mul_mem hy hz, Nat.add_sub_cancel' hi' ▸ hy'.mul hz'⟩
  have hle := (encard_le_encard hsub).trans ((encard_union_le _ _).trans (add_le_add le_rfl (encard_image_le _ _)))
  rw [encard_coe_eq_coe_finsetCard, Finset.card_range, h.2, ← Nat.cast_add, Nat.cast_le] at hle
  omega

private theorem combinatorics_graph_exists_lem_410 {m : ℕ} (h : ∀ j ≥ m, ∃ y ∈ A, CoreArithmeticEchelonNs2 j y) (y : ℂ⸨X⸩) :
    ∃ y' ∈ A, CoreArithmeticEchelonNs4 (m - 1) (y - y') := by
  obtain ⟨n, hn⟩ := core_arithmetic_iff_lem_604 y
  replace hn : CoreArithmeticEchelonNs4 ((m + (n + 1) : ℕ) - 1) y := hn.mono (by omega)
  generalize n + 1 = l at hn
  induction l generalizing y with
  | zero => exact ⟨0, zero_mem _, by simpa using hn⟩
  | succ l ih =>
    obtain ⟨z, hz, hz'⟩ := h (m + l) (by omega)
    obtain ⟨w, hw, hw'⟩ := ih _ (hz'.coeff_eq_lem_314 (hn.mono (by omega)))
    exact ⟨_, add_mem (artin_galois_mem_lem_26 _ hz) hw, sub_sub y _ w ▸ hw'⟩

theorem CoreArithmeticEchelonNs.combinatorics_graph_exists_lem_18 (h : CoreArithmeticEchelonNs A γ) (y : ℂ⸨X⸩) : ∃ y' ∈ A, CoreArithmeticEchelonNs4 (2 * γ - 1) (y - y') := by
  exact_mod_cast combinatorics_graph_exists_lem_410 (fun _ => h.mvpoly_poly_coeff_eq_zero_lem_16) y

theorem CoreArithmeticEchelonNs.combinatorics_graph_exists_lem_36 (h : CoreArithmeticEchelonNs A 0) : ∃ T, CoreArithmeticEchelonNs2 1 T ∧ A = Algebra.adjoin ℂ {T} := by
  obtain ⟨T, hT, hT'⟩ := h.mvpoly_poly_coeff_eq_zero_lem_16 (j := 1) (by omega)
  have hle : Algebra.adjoin ℂ {T} ≤ A := Algebra.adjoin_le (singleton_subset_iff.2 hT)
  refine ⟨T, hT', le_antisymm (fun y hy => ?_) hle⟩
  obtain ⟨z, hz, hz'⟩ := combinatorics_graph_exists_lem_410 (A := Algebra.adjoin ℂ {T}) (m := 0)
    (fun j _ => ⟨T ^ j, pow_mem (Algebra.self_mem_adjoin_singleton ℂ T) j, by simpa using hT'.pow j⟩) y
  rwa [sub_eq_zero.1 (h.polynomial_rings_eq_zero_lem_8 (sub_mem hy (hle hz)) (by simpa using hz'))]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
