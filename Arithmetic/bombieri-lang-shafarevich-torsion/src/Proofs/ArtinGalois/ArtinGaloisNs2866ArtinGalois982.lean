import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Proofs.ArtinGalois.ArtinGaloisNs140MatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs744MvpolyPolySupp

noncomputable section

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting

namespace Arithmetic2.WittSubspaceNs904.ArtinGaloisNs2866

open ArtinGaloisNs140 ArtinGaloisNs744

theorem artin_galois_prop_lem_982 (k F : Type) [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] : (⊤ : IntermediateField k F).FG :=
  IntermediateField.fg_of_fg_toSubalgebra _ (by
    rw [IntermediateField.top_toSubalgebra]
    exact Algebra.FiniteType.out)

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_12 (hFI : MvpolyPolyStruct278) {k K : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] (hk : (⊤ : IntermediateField ℚ k).FG) (Y : ArtinGaloisNs80 k K) {p m : ℕ} (τ : Fin p → K)
    (f : Fin (p + 1) → K) (hf : (artinGaloisDef_776 Y).IsFinPlaceEqZeroPred m τ f) (F : Type) [Field F]
    [Algebra k F] [FiniteDimensional k F] :
    ∃ (H : MvPolynomial (Fin (Y.M + 1)) k) (d : ℕ), H.IsHomogeneous d ∧ aeval Y.x H ≠ 0 ∧
      ∀ y : Fin (Y.M + 1) → F, IsArtinGaloisPropPred76 Y y → aeval y H = 0 := by
  obtain ⟨hp, ⟨h_step_hyp_2520, g, hg, h_le_hyp_10964⟩, -⟩ := id hf
  let i₀ : Fin p := ⟨0, hp⟩
  let j : Fin (p + 1) := i₀.succ
  have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := by
    rintro h
    apply h_step_hyp_2520
    simp [power_2, h]
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD k p τ : PluriForm k K p m) ≠ 0 := by
    rintro h
    apply h_step_hyp_2520
    simp [power_2, h]
  have h_step_hyp_20038 : f j = g i₀ * f 0 := by
    have h := h_le_hyp_10964 i₀
    simp only [power_2, smul_smul] at h
    exact smul_left_injective K hT h
  obtain ⟨e, q, c, hc, hq⟩ := mvpoly_poly_exists_lem_122 Y f
  obtain ⟨G, tac_step_4, hG, h_ne_zero_hyp_1812, hfin⟩ := hFI k K Y (artinGaloisDef_776 Y) p m e τ f q c hk hf hc hq
  have hS := hfin F ∅ (artin_galois_prop_lem_982 k F)
  let T := (hS.image fun v => v i₀).toFinset
  refine ⟨G * q 0 * ∏ a ∈ T, mvpolyPolyMvpolyDef_332 (minpoly k a) (q j) (q 0),
    tac_step_4 + e + ∑ a ∈ T, e * (minpoly k a).natDegree, ?_, ?_, ?_⟩
  · exact (hG.mul (hq 0).1).mul (IsHomogeneous.prod _ _ _ fun a _ => nat_deg_prop_of_mvpoly_poly_lem _ (hq j).1 (hq 0).1)
  · have h0 : aeval Y.x (q 0) ≠ 0 := by
      rw [(hq 0).2]
      exact mul_ne_zero hc core_arithmetic_eq_zero_lem_46
    simp only [map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_ne_zero_hyp_1812 h0) (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
    rw [poly_nat_deg_eq_of_mvpoly_lem_4 Y.x _ _ _ h0]
    refine mul_ne_zero (pow_ne_zero _ h0) fun h => ?_
    have ha : IsIntegral k a := Algebra.IsIntegral.isIntegral a
    have h_eq_hyp_4880 : aeval Y.x (q j) / aeval Y.x (q 0) = g i₀ := by
      rw [(hq j).2, (hq 0).2, h_step_hyp_20038]
      field_simp
    rw [h_eq_hyp_4880] at h
    exact hg.transcendental i₀ ⟨minpoly k a, minpoly.ne_zero ha, h⟩
  · intro y hy
    by_contra coeff_ne_zero_of_val_lem
    simp only [map_mul, map_prod] at coeff_ne_zero_of_val_lem
    have h_tendsto_hyp_40 : aeval y G ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    have h0 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)
    have mvpoly_poly_tot_deg_le_lem_206 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
    let v : Fin p → F := fun i => aeval y (q i.succ) / aeval y (q 0)
    have core_arithmetic_eq_lem_15176 : ∃ y, IsArtinGaloisPropPred76 Y y ∧ aeval y G ≠ 0 ∧ (artinGaloisDef_776 Y).IsPolynomialRingsPropPred14 ∅ y ∧
        ∀ i, v i * aeval y (q 0) = aeval y (q i.succ) :=
      ⟨y, hy, h_tendsto_hyp_40, fun _ _ l => l.elim0, fun i => div_mul_cancel₀ _ h0⟩
    have ha : v i₀ ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    apply Finset.prod_ne_zero_iff.mp mvpoly_poly_tot_deg_le_lem_206 (v i₀) ha
    rw [poly_nat_deg_eq_of_mvpoly_lem_4 y _ _ _ h0, minpoly.aeval, mul_zero]

end Arithmetic2.WittSubspaceNs904.ArtinGaloisNs2866

namespace Arithmetic2.WittSubspaceNs904

open ArtinGaloisNs140 ArtinGaloisNs2866 in
theorem artin_galois_eq_lem_5958 : IsPolynomialRingsEqPred616 := by
  intro hFI k _ _ V F _ _ _ hk h_cont_eq_hyp hspec
  apply h_cont_eq_hyp
  obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hspec
  obtain ⟨Y, ι, hx, hι, hsurj⟩ := abelian_heights_exists_lem_34 V
  have hc : V.artinGaloisDef_50 (ι 0) ≠ 0 := (mvpoly_poly_ideal_iff_lem_10 V _).not.2 (hι 0)
  have h_step_hyp_26934 : (artinGaloisDef_776 Y).IsFinPlaceEqZeroPred m τ f :=
    ⟨hp, hind, fun i O hO => artin_galois_prop_lem_1106 Y O (hreg i O hO)⟩
  obtain ⟨H, d, hH, h_step_hyp_45232, h_matrix_mem_hyp_2⟩ := artin_galois_eq_zero_of_mvpoly_poly_lem_12 hFI hk Y τ f h_step_hyp_26934 F
  refine ⟨rename ι H, d, hH.rename_isHomogeneous,
    fun hmem => h_step_hyp_45232 ((artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc hH).2 hmem), fun y hy => ?_⟩
  have matrix_linear_exists_lem_288 : IsArtinGaloisPropPred76 Y (y ∘ ι) := by
    refine ⟨fun h0 => ?_, fun P e hP hPx => ?_⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy.1
      have h_step_hyp_38152 : X i ∉ V.ideal := fun h_step_hyp_38152 => hi (by simpa using hy.2 _ h_step_hyp_38152)
      obtain ⟨j, rfl⟩ := hsurj i h_step_hyp_38152
      exact hi (congrFun h0 j)
    · rw [← aeval_rename]
      exact hy.2 _ ((artin_galois_iff_of_mvpoly_poly_lem_74 V Y ι hx hc hP).1 hPx)
  rw [aeval_rename]
  exact h_matrix_mem_hyp_2 (y ∘ ι) matrix_linear_exists_lem_288

end Arithmetic2.WittSubspaceNs904
