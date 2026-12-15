module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open NumberField Module

namespace WittSubspaceNs980

private def IsIdealNormIdealLtPred {k : Type} [Field k] [NumberField k] : Place k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma prime_spectrum_ideal_abs_ne_lem {k : Type} [Field k] [NumberField k] (v : Place k) : 0 < IsIdealNormIdealLtPred v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma fin_place_abs_ne_lem_2 {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma mvpoly_poly_fin_place_le_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma norm_lt_lem_2 {k : Type} [Field k] [NumberField k] (S : Finset (Place k)) (v : FinitePlace k)
    (core_arithmetic_eq_lem_15176 : (.inr v : Place k) ∈ S) : Place.norm (.inr v) ((∏ u ∈ S, IsIdealNormIdealLtPred u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem IsIdealNormIdealLtPred core_arithmetic_eq_lem_15176
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma witt_subspace_not_of_inf_place_fin_place_lem {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ Place.LiesOver2 (.inr w) (.inl v) := by
  intro h
  have core_arithmetic_eq_lem_15176 : Place.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr core_arithmetic_eq_lem_15176
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := mvpoly_poly_fin_place_le_lem w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end WittSubspaceNs980

open WittSubspaceNs980 in
theorem witt_subspace_eq_lem_1620 : WittSubspaceNs980 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, IsIdealNormIdealLtPred v, Finset.prod_pos fun v _ => prime_spectrum_ideal_abs_ne_lem v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, supp_coeff_le_of_mvpoly_poly_lem_80, hfin, hsum, -⟩ := hL F
  have sum_le_lem_332 : ∀ w : Place F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (supp_coeff_le_of_mvpoly_poly_lem_80 w R R).1
  have h_abs_hyp_36 : ∀ w ∈ T, w.logNorm ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact sum_le_lem_332 _
    | inr w =>
      refine (supp_coeff_le_of_mvpoly_poly_lem_80 _ R R).2.2.2 ?_
      obtain ⟨v, h_mem_hyp_2832, core_arithmetic_eq_lem_15176⟩ := hT _ hw
      cases v with
      | inl v => exact absurd core_arithmetic_eq_lem_15176 (witt_subspace_not_of_inf_place_fin_place_lem w v)
      | inr v =>
        have hlt := (core_arithmetic_eq_lem_15176 _).mpr (norm_lt_lem_2 S v h_mem_hyp_2832)
        rw [map_natCast] at hlt
        exact fin_place_abs_ne_lem_2 hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : Place F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [Place.bound, h1]
  calc ∑ w ∈ T, w.logNorm ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum h_abs_hyp_36
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => sum_le_lem_332 w
    _ = ∑ᶠ w : Place F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end Arithmetic2.CompleteVarieties
