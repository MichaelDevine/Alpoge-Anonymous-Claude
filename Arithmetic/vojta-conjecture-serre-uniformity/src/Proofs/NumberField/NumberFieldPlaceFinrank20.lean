module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416
open NumberField Module

namespace AuxNs5575

private def aux_sym_1646 {k : Type} [Field k] [NumberField k] : aux_sym_9762 k → ℕ
  | .inl _ => 1
  | .inr v => Ideal.absNorm v.maximalIdeal.asIdeal

private lemma lt_of_number_field_lem_4 {k : Type} [Field k] [NumberField k] (v : aux_sym_9762 k) : 0 < aux_sym_1646 v := by
  cases v with
  | inl _ => exact one_pos
  | inr v => exact one_pos.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

private lemma aux_ne_lem_63 {a : ℝ} (ha : a < 1) : max a a⁻¹ ≠ 1 := by
  rcases le_or_gt a 0 with h | h
  · exact ne_of_lt (max_lt (by linarith) (by linarith [inv_nonpos.mpr h]))
  · exact ne_of_gt (lt_max_of_lt_right ((one_lt_inv₀ h).mpr ha))

private lemma aux_sym_5597 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
  exact FinitePlace.norm_le_one F _ _

private lemma norm_lt_lem {k : Type} [Field k] [NumberField k] (S : Finset (aux_sym_9762 k)) (v : FinitePlace k)
    (aux_sym_6589 : (.inr v : aux_sym_9762 k) ∈ S) : aux_sym_9762.norm (.inr v) ((∏ u ∈ S, aux_sym_1646 u : ℕ) : k) < 1 := by
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem aux_sym_1646 aux_sym_6589
  change v _ < 1
  rw [← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 k) k), FinitePlace.norm_lt_one_iff_mem, hm,
    Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

private lemma of_number_field_place_lem_6 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (w : FinitePlace F) (v : InfinitePlace k) : ¬ aux_sym_9762.auxDef_100 (.inr w) (.inl v) := by
  intro h
  have aux_sym_6589 : aux_sym_9762.norm (.inl v) ((2 : ℕ) : k)⁻¹ < 1 := by
    change v _ ^ v.mult < 1
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact pow_lt_one₀ (by positivity) (by norm_num) InfinitePlace.mult_ne_zero
  have hw := (h _).mpr aux_sym_6589
  change w _ < 1 at hw
  rw [map_inv₀, map_natCast, map_inv₀] at hw
  have h2 : 0 < w ((2 : ℕ) : F) := FinitePlace.pos_iff.mpr (by norm_num)
  have := aux_sym_5597 w 2
  rw [inv_lt_one₀ h2] at hw
  linarith

end AuxNs5575

open AuxNs5575 in
theorem aux_lem_15174 : AuxNs5575 := by
  classical
  intro hL k _ _ S
  let R : ℕ+ := ⟨∏ v ∈ S, aux_sym_1646 v, Finset.prod_pos fun v _ => lt_of_number_field_lem_4 v⟩
  refine ⟨2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ), fun F _ _ _ T hT => ?_⟩
  obtain ⟨-, aux_sym_7917, hfin, hsum, -⟩ := hL F
  have aux_sym_2555 : ∀ w : aux_sym_9762 F, 0 ≤ Real.log (w.bound R) := fun w => Real.log_nonneg (aux_sym_7917 w R R).1
  have h_step_12338 : ∀ w ∈ T, w.aux_sym_4393 ≤ Real.log (w.bound R) := by
    intro w hw
    cases w with
    | inl w => exact aux_sym_2555 _
    | inr w =>
      refine (aux_sym_7917 _ R R).2.2.2 ?_
      obtain ⟨v, h_step_36671, aux_sym_6589⟩ := hT _ hw
      cases v with
      | inl v => exact absurd aux_sym_6589 (of_number_field_place_lem_6 w v)
      | inr v =>
        have hlt := (aux_sym_6589 _).mpr (norm_lt_lem S v h_step_36671)
        rw [map_natCast] at hlt
        exact aux_ne_lem_63 hlt
  have hR : ((R : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr R.ne_zero
  have hsupp : (fun w : aux_sym_9762 F => Real.log (w.bound R)).support ⊆ ↑((hfin _ hR).1.toFinset ∪ T) := by
    intro w hw
    refine Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr ?_))
    intro h1
    apply hw
    simp [aux_sym_9762.bound, h1]
  calc ∑ w ∈ T, w.aux_sym_4393 ≤ ∑ w ∈ T, Real.log (w.bound R) := Finset.sum_le_sum h_step_12338
    _ ≤ ∑ w ∈ (hfin _ hR).1.toFinset ∪ T, Real.log (w.bound R) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => aux_sym_2555 w
    _ = ∑ᶠ w : aux_sym_9762 F, Real.log (w.bound R) := (finsum_eq_sum_of_support_subset _ hsupp).symm
    _ = 2 * finrank ℚ k * Real.log ((R : ℕ) : ℝ) * finrank k F := by
        rw [hsum, ← Module.finrank_mul_finrank ℚ k F]
        push_cast
        ring

end aux_sym_5167.AuxNs416
