module
public import Proofs.NumberField.NumberFieldPlaceMatrix26

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

open Classical in
theorem ideal_log_le_of_place_lem_4 (T : Finset (FinitePlace K)) (v : FinitePlace K) :
    Real.log (placeIdealFinsetDef (insert v T)) ≤
      Real.log (placeIdealFinsetDef T) + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have hN : ∀ v' : FinitePlace K, (1 : ℝ) ≤ (Ideal.absNorm v'.maximalIdeal.asIdeal : ℝ) := fun v' =>
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr v'.maximalIdeal.ne_bot))
  have hpos : 0 < placeIdealFinsetDef T := Finset.prod_pos fun v' _ => one_pos.trans_le (hN v')
  by_cases aux_sym_6589 : v ∈ T
  · rw [Finset.insert_eq_of_mem aux_sym_6589]
    linarith [Real.log_nonneg (hN v)]
  · unfold placeIdealFinsetDef at hpos ⊢
    rw [Finset.prod_insert aux_sym_6589, Real.log_mul (one_pos.trans_le (hN v)).ne' hpos.ne']
    linarith

open Classical in
theorem aux_lem_31582 : numberFieldPlaceFinrankDef_82 := by
  intro K _ _ m hm y hy hu T hT v
  have hm0 : 0 < m := by omega
  haveI : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l, v (y l) = placeISupDef v y := exists_eq_ciSup_of_finite
  have hT' : ∀ v' : FinitePlace K, (∃ l l', v' (y l) ≠ v' (y l')) → v' ∈ insert v T :=
    fun v' h => Finset.mem_insert_of_mem (hT v' h)
  refine ⟨fun _ => (0 : Fin (m + 1)).succAbove,
    fun v' => (if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove,
    ⟨fun _ => lin_indep_lem_34 m 0,
      fun _ _ => lin_indep_lem_34 m _⟩, ?_, ideal_log_le_of_place_lem_4 T v⟩
  have hinf : ∀ w : InfinitePlace K, ∑ i : Fin m,
      (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (auxDef_12414 m ((0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, (w.mult : ℝ) * Real.log (placeISupDef_2 w y / w (y j)) := by
    intro w
    simp only [Fin.succAbove_zero_apply, aux_eq_lem_11499]
  have hfin : ∀ v' : FinitePlace K, ∑ i : Fin m, Real.log (placeISupDef v' y /
      v' (auxDef_12414 m ((if v' = v then l₀.succ else 0 : Fin (m + 1)).succAbove i) ⬝ᵥ y)) =
      ∑ j : Fin m, Real.log (placeISupDef v' y / v' (y j)) +
        if v' = v then Real.log (placeISupDef v y / v (∑ l, y l)) else 0 := by
    intro v'
    have h := sum_eq_lem_555
      (fun r => Real.log (placeISupDef v' y / v' (auxDef_12414 m r ⬝ᵥ y))) (if v' = v then l₀.succ else 0)
    rw [h]
    simp only [aux_eq_lem_11499, sum_eq_lem_368]
    by_cases aux_sym_6589 : v' = v
    · rw [if_pos aux_sym_6589, if_pos aux_sym_6589, aux_sym_6589, aux_eq_lem_11499, ← hl₀,
        div_self ((FinitePlace.pos_iff (w := v)).mpr (hy l₀)).ne', Real.log_one, sub_zero]
    · rw [if_neg aux_sym_6589, if_neg aux_sym_6589, sum_eq_lem_368, sub_self]
  have key := place_log_eq_of_finset_lem_2 y hy (insert v T) hT' hm0
  unfold placeFinrankLogDef_2 aux_decl_372
  simp only [hinf, hfin]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_insert_self v T), ← add_assoc, key]
  apply le_of_eq
  ring

end aux_sym_5167.AuxNs191.AuxNs380
