import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerEq5
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace17

noncomputable section

open MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5216.IntermediateFieldMvpolyNs61

open IntermediateFieldDerivationNs2 IntermediateFieldNumberFieldNs7

theorem intermediate_field_lem_17 (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem mvpoly_aeval_ne_zero_of_intermediate_field_lem_2 (hFI : intermediateFieldMvpolyFinsetDef_3) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : AuxNs400 k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (auxDef_6688 Y).algHomDef_213 m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, auxDef_6025 Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨h_step_2164, g, hg, h_step_39204⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have aux_sym_706 : f 0 ≠ 0 := by
    rintro h
    apply h_step_2164
    simp [aux_decl_196, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD_2 k p τ : PluriFormInternal k K p m) ≠ 0 := by
    rintro h
    apply h_step_2164
    simp [aux_decl_196, h]
  have h_step_17731 : f j = g i₀ * f 0 := by
    have h := h_step_39204 i₀
    simp only [aux_decl_196, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := aux_lem_11871 Y f
  obtain ⟨G, aux_sym_1573, hG, h_step_48548, hfin⟩ := hFI k K Y (auxDef_6688 Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (intermediate_field_lem_17 k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, mvpolyPolyFinsetDef_21 (minpoly k a) (q j) (q 0),
    aux_sym_1573 + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => poly_of_mvpoly_lem_16 _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc aux_sym_706
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_step_48548 h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [poly_aeval_eq_of_mvpoly_lem_20 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have h_step_28292 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, h_step_17731]
      field_simp
    rw [h_step_28292] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra aux_sym_8036
    simp only [map_mul, map_prod] at aux_sym_8036
    have h_step_17485 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul aux_sym_8036)
    have aux_sym_8200 := right_ne_zero_of_mul aux_sym_8036
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have aux_sym_6589 : ∃ y, auxDef_6025 Y y ∧ aeval y G ≠ 0 ∧ (auxDef_6688 Y).finsetAevalDef ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, h_step_17485, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, aux_sym_6589, rfl⟩
    apply Finset.prod_ne_zero_iff.mp aux_sym_8200 (v i₀) ha
    rw [poly_aeval_eq_of_mvpoly_lem_20 y _ _ _ h0, minpoly.aeval, mul_zero]

end aux_sym_5167.AuxNs5216.IntermediateFieldMvpolyNs61

namespace aux_sym_5167.AuxNs5216

open IntermediateFieldDerivationNs2 IntermediateFieldMvpolyNs61 in
theorem aux_lem_19120 : auxDef_5552 := by
  intro hFI k _ _ V F _ _ _ hk h_step_39047 hspec
  apply h_step_39047
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := aux_lem_5303 V
  have hc : V.aux_sym_271 (ι 0) ≠ 0 := (aux_iff_lem_625 V _).not.2 (hι 0)
  have h_step_23817 : (auxDef_6688 Y).algHomDef_213 m τ f :=
    ⟨hp, hind, fun i O hO => aux_lem_11247 Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, h_step_39941, h_step_26561⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_2 hFI hk Y τ f h_step_23817 F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => h_step_39941 ((aeval_iff_of_mvpoly_lem_25 V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have aux_sym_2202 : auxDef_6025 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_step_33693 : X i ∉ V.ideal := fun h_step_33693 => hi (by simpa using hy.2 _ h_step_33693)
      obtain ⟨j, rfl⟩ := hsurj i h_step_33693
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((aeval_iff_of_mvpoly_lem_25 V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact h_step_26561 (y ∘ ι) aux_sym_2202

end aux_sym_5167.AuxNs5216
