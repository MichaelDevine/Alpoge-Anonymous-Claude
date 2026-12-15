module
public import Proofs.WittSubspace.Subspace2LinIndepEq

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem ideal_norm_ideal_le_of_fin_place_lem_16 (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (finPlaceIdealNormIdealDef_4 (insert v T)) ≤
      Real.log (finPlaceIdealNormIdealDef_4 T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < finPlaceIdealNormIdealDef_4 T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases core_arithmetic_eq_lem_15176 : v ∈ T
  · rw [Finset.insert_eq_of_mem core_arithmetic_eq_lem_15176]
    linarith [Real.log_nonneg (hN v)]
  · unfold finPlaceIdealNormIdealDef_4 at hpos ⊢
    rw [Finset.prod_insert core_arithmetic_eq_lem_15176, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem witt_subspace_lt_lem_184 : InfPlaceFinPlaceSumStruct2 := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = finiteNorm v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => lin_indep_eq_lem_42 m 0,
      fun _ _ => lin_indep_eq_lem_42 m _⟩, ?_, ideal_norm_ideal_le_of_fin_place_lem_16 T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (infiniteNorm w y / w (wittSubspaceDef_928 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (infiniteNorm w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, witt_subspace_eq_lem_2482]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (finiteNorm v' y /
      v' (wittSubspaceDef_928 m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (finiteNorm v' y / v' (y j)) +
        if v' = v then Real.log (finiteNorm v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := witt_subspace_prop_of_sum_lem_20
      (fun r => Real.log (finiteNorm v' y / v' (wittSubspaceDef_928 m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [witt_subspace_eq_lem_2482, sum_eq_lem_1068]
    by_cases core_arithmetic_eq_lem_15176 : v' = v
    · rw [if_pos core_arithmetic_eq_lem_15176, if_pos core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, witt_subspace_eq_lem_2482, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg core_arithmetic_eq_lem_15176, if_neg core_arithmetic_eq_lem_15176, sum_eq_lem_1068, sub_self]
  have key := log_eq_of_inf_place_fin_place_lem y hy (insert v T) hT' hm0
  unfold infPlaceFinPlaceDef affineHeight
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end Arithmetic2.Roth.Subspace2
