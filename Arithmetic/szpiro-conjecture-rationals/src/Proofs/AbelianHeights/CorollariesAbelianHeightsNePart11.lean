module
public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma abelian_heights_ne_zero_lem_92 (h_mem_hyp_2430 : AbelianHeightsStruct228) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := h_mem_hyp_2430 ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma abelian_heights_iff_lem_128 (h_step_hyp_47996 : IsPrimeNormLtPred4) (h_step_hyp_7510 : IsPrimeIffPred14)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ nonsingularPoints (C • W) ↔ e P ∈ nonsingularPoints W := by
  cases P with
  | zero =>
    refine iff_of_true (abelian_heights_mem_lem_132 _) ?_
    convert abelian_heights_mem_lem_132 W
    exact map_zero e
  | some x y h =>
    have coeff_ne_zero_of_val_lem : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at coeff_ne_zero_of_val_lem hx ⊢
    cases Q with
    | zero => exact absurd rfl coeff_ne_zero_of_val_lem
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨h_zmod_eq_hyp_14, h_step_hyp_46270⟩ := h_step_hyp_7510 p W C x y X _ hx rfl
      rw [abelian_heights_iff_lem_34, abelian_heights_iff_lem_34, not_iff_not, h_step_hyp_46270]
      have hXY := h_zmod_eq_hyp_14.1 h.1
      exact ⟨fun hs => h_step_hyp_47996 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => h_step_hyp_47996 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem abelian_heights_eq_lem_1584 : IsAbelianHeightsEqPred686 := by
  classical
  intro h_mem_hyp_2430 h_step_hyp_47996 h_step_hyp_7510 p _ W C
  obtain ⟨e, he⟩ := abelian_heights_ne_zero_lem_92 h_mem_hyp_2430 W C
  have himage : e '' nonsingularPoints (C • W) = nonsingularPoints W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (abelian_heights_iff_lem_128 h_step_hyp_47996 h_step_hyp_7510 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [abelian_heights_iff_lem_128 h_step_hyp_47996 h_step_hyp_7510 W C e he, e.apply_symm_apply]
    exact hQ
  rw [localIndex, localIndex, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end Corollaries
