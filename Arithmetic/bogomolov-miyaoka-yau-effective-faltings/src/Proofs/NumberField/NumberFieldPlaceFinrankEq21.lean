module
public import Proofs.NumberField.NumberFieldPlaceMvpoly76

@[expose] public section

noncomputable section

open NumberField Module

namespace aux_sym_5167.aux_sym_3096

theorem finrank_log_eq_of_number_field_lem_6 {F φ : Type} [Field F] [NumberField F] {β : φ → F} {a : InfinitePlace F → φ}
    {b : FinitePlace F → φ} {U : ℕ} (hU : 0 < U) {r : ℚ} (hr : 0 < r) (hb : ∀ w, β (b w) = (U : F)⁻¹)
    (ha : ∀ v, β (a v) = (r : F)) :
    numberFieldPlaceLogDef_2 β a b = -(finrank ℚ F * (Real.log r + Real.log U)) := by
  have h_step_41299 : ((U : F)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 hU.ne')
  have hinf : ∀ v : InfinitePlace F, v (β (a v)) = r := by
    intro v
    rw [ha, ← InfinitePlace.norm_embedding_eq, map_ratCast, Complex.norm_ratCast]
    exact_mod_cast abs_of_pos hr
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) = finrank ℚ F * Real.log U := by
    simp_rw [hb]
    rw [← Real.log_finprod (fun w => FinitePlace.pos_iff.2 h_step_41299), FinitePlace.prod_eq_inv_abs_norm h_step_41299,
      show ((U : F)⁻¹) = algebraMap ℚ F ((U : ℚ)⁻¹) by simp, Algebra.norm_algebraMap]
    push_cast
    rw [inv_pow, abs_inv, inv_inv, abs_of_nonneg (by positivity), Real.log_pow]
  unfold numberFieldPlaceLogDef_2
  simp_rw [hinf, hfin]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  ring

theorem aux_exists_lem_439 {Ω S : Type*} [Finite S] (σ : Ω → S) {P : ℝ → Ω → Prop}
    (hmono : ∀ ρ ρ' o, 0 < ρ' → ρ' ≤ ρ → P ρ o → P ρ' o)
    (h : ∀ s, ∃ ρ > (0 : ℝ), ∀ o, σ o = s → P ρ o) : ∃ ρ > (0 : ℝ), ∀ o, P ρ o := by
  classical
  have := Fintype.ofFinite S
  choose aux_sym_6104 h_step_38953 hP using h
  set T : Finset ℝ := insert 1 (Finset.univ.image aux_sym_6104)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hT, ?_, fun o => ?_⟩
  · rw [gt_iff_lt, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
      exact h_step_38953 s
  · refine hmono (aux_sym_6104 (σ o)) _ o ?_ ?_ (hP _ o rfl)
    · rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact one_pos
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
        exact h_step_38953 s
    · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

end aux_sym_5167.aux_sym_3096
