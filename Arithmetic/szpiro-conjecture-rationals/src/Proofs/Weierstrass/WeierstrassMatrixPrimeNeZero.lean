module
public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

open Classical in
private lemma ne_zero_of_weierstrass_lem_8 (h_step_31441 : weierstrassDef_73) (W : WeierstrassCurve ℤ_[p])
    (C : VariableChange ℤ_[p]) :
    ∃ e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point,
      ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r := by
  have hW : C.baseChange ℚ_[p] • W.baseChange ℚ_[p] = (C • W).baseChange ℚ_[p] :=
    map_variableChange W C _
  have h := h_step_31441 ℚ_[p] (W.baseChange ℚ_[p]) (C.baseChange ℚ_[p])
  rw [hW] at h
  exact h

open Classical in
private lemma iff_of_weierstrass_lem_5 (h_step_42453 : weierstrassPrimeNormDef_5) (h_step_6588 : weierstrassPrimeDef_37)
    (W : WeierstrassCurve ℤ_[p]) (C : VariableChange ℤ_[p])
    (e : ((C • W).baseChange ℚ_[p]).toAffine.Point ≃+ (W.baseChange ℚ_[p]).toAffine.Point)
    (he : ∀ P, P ≠ 0 → (e P).xRep 0 = ((C.u : ℤ_[p]) : ℚ_[p]) ^ 2 * P.xRep 0 + C.r)
    (P : ((C • W).baseChange ℚ_[p]).toAffine.Point) :
    P ∈ nonsingularPoints_2 (C • W) ↔ e P ∈ nonsingularPoints_2 W := by
  cases P with
  | zero =>
    refine iff_of_true (mem_of_weierstrass_lem_2 _) ?_
    convert mem_of_weierstrass_lem_2 W
    exact map_zero e
  | some x y h =>
    have aux_sym_8036 : e (.some x y h) ≠ 0 :=
      (map_ne_zero_iff e e.injective).2 (Affine.Point.some_ne_zero h)
    have hx := he _ (Affine.Point.some_ne_zero h)
    generalize e (.some x y h) = Q at aux_sym_8036 hx ⊢
    cases Q with
    | zero => exact absurd rfl aux_sym_8036
    | some X Y h' =>
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
      obtain ⟨h_step_12015, h_step_40855⟩ := h_step_6588 p W C x y X _ hx rfl
      rw [iff_of_weierstrass_lem_3, iff_of_weierstrass_lem_3, not_iff_not, h_step_40855]
      have hXY := h_step_12015.1 h.1
      exact ⟨fun hs => h_step_42453 p W X _ X Y hXY h'.1 hs (by simp),
        fun hs => h_step_42453 p W X Y X _ h'.1 hXY hs (by simp)⟩

theorem aux_lem_16095 : auxDef_8085 := by
  classical
  intro h_step_31441 h_step_42453 h_step_6588 p _ W C
  obtain ⟨e, he⟩ := ne_zero_of_weierstrass_lem_8 h_step_31441 W C
  have himage : e '' nonsingularPoints_2 (C • W) = nonsingularPoints_2 W := by
    ext Q
    refine ⟨fun ⟨P, hP, hPQ⟩ => hPQ ▸ (iff_of_weierstrass_lem_5 h_step_42453 h_step_6588 W C e he P).1 hP,
      fun hQ => ⟨e.symm Q, ?_, e.apply_symm_apply Q⟩⟩
    rw [iff_of_weierstrass_lem_5 h_step_42453 h_step_6588 W C e he, e.apply_symm_apply]
    exact hQ
  rw [auxDef_1900, auxDef_1900, ← himage, ← AddSubgroup.index_map_equiv _ e, AddMonoidHom.map_closure]
  rfl

end AuxNs3019
