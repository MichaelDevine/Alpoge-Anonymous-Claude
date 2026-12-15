import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus

private theorem core_arithmetic_eq_lem_20290 {R : Type} [CommRing R] {g : ℕ} {C C' : CoreArithmeticNs2430 R g} (h₁ : C.card_le_of_prime_lem_16 = C'.card_le_of_prime_lem_16)
    (h₂ : ∀ j w, C.c j w = C'.c j w) : C = C' := by
  obtain ⟨S, f⟩ := C
  obtain ⟨S', f'⟩ := C'
  dsimp only at h₁
  subst h₁
  congr
  funext j
  ext m
  simpa [CoreArithmeticNs2430.c] using h₂ j (m + j)

private theorem core_arithmetic_eq_lem_15286 {R : Type} [CommRing R] {g n : ℕ} {M M' : SchemesCurvesNs12 R g n}
    (h₁ : M.toCoreArithmeticNs2430 = M'.toCoreArithmeticNs2430) (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

private theorem core_arithmetic_eq_lem_17842 (val_fld_2018 : WittSubspaceStruct34) {K ι : Type} [Field K] {g n : ℕ} (M : SchemesCurvesNs12 K g n)
    (M' : ι → SchemesCurvesNs12 K g n) (hg : 0 < g) (hs : IsUnit (small g : K)) (hM : M.CoreArithmeticModelNs) (h : M.IsPolynomialRingsExistsPred114 M') :
    M.toCoreArithmeticNs2430.IsPolynomialRingsExistsPred114 fun a => (M' a).toCoreArithmeticNs2430 := by
  refine ⟨fun a => ?_, fun L _ ρ S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨b, hb.1⟩
  · obtain ⟨h_step_hyp_61964, -, -⟩ := (val_fld_2018 K g n M hg hM).2.2.2.2.2.2 L ρ
    have hsL : IsUnit (small g : L) := by simpa using hs.map ρ
    obtain ⟨p, hp, -⟩ := (val_fld_2018 L g n (M.map ρ) hg h_step_hyp_61964).2.2.2.2.2.1 hsL S b D hD
    obtain ⟨a, ha⟩ := h.2 L ρ S b _ hp
    exact ⟨a, congrArg SchemesCurvesNs12.toCoreArithmeticNs2430 ha⟩

theorem core_arithmetic_eq_lem_4710 : IsCoreArithmeticEqPred378 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2018 O K ι _ _ _ _ _ _ g n M M' D μ Φ hg hs hM polynomial_rings_eq_lem_5442 hD hiso
  have hsK : IsUnit (small g : K) := by simpa using hs.map (algebraMap O K)
  obtain ⟨a, Dc, Ψ, h_step_hyp_3686, mvpoly_poly_supp_mem_lem_114, hΨ, -⟩ := core_arithmetic_eq_lem_11594.cells.schemes_curves_exists_lem_30 O K ι g M.toCoreArithmeticNs2430 (fun a => (M' a).toCoreArithmeticNs2430)
    D.toCoreArithmeticNs2430 μ Φ hg hs hM.1 (core_arithmetic_eq_lem_17842 val_fld_2018 M M' hg hsK hM polynomial_rings_eq_lem_5442) hD.1 hiso.1
  choose p hp using fun i =>
    (((core_arithmetic_eq_lem_4442 O g D.toCoreArithmeticNs2430 hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 Dc 1 Ψ h_step_hyp_3686 hΨ).1.exists
  let D' : SchemesCurvesNs12 O g n := ⟨Dc, p⟩
  have hD' : D'.CoreArithmeticModelNs := ⟨h_step_hyp_3686, fun i => (hp i).1⟩
  have h_step_hyp_45000 : D.MatrixLinearNs62 D' 1 Ψ := ⟨hΨ, fun i j => (hp i).2 j⟩
  refine ⟨a, D', Ψ, hD', ?_, h_step_hyp_45000⟩
  obtain ⟨h_ne_zero_hyp_1494, -, h_step_hyp_60664⟩ := (val_fld_2018 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)
  obtain ⟨Φ₁, hΦ₁⟩ := h_step_hyp_60664 D' 1 Ψ hD' h_step_hyp_45000
  rw [map_one] at hΦ₁
  obtain ⟨h_eq_hyp_4630, -, -⟩ := (val_fld_2018 O g n D' hg hD').2.2.2.2.2.2 K (algebraMap O K)
  have h_eq_hyp_9628 := ((val_fld_2018 K g n M hg hM).2.2.2.1 _ μ Φ h_ne_zero_hyp_1494 hiso).2.2.2 _ 1 Φ₁ h_eq_hyp_4630 hΦ₁
  rw [mul_one] at h_eq_hyp_9628
  obtain ⟨b, -, h_lt_hyp_1186, h_step_hyp_50412, h_step_hyp_4078, -⟩ := polynomial_rings_eq_lem_5442.1 a
  obtain ⟨N, Φ₂, hN, hsN, hΦ₂, -⟩ := (val_fld_2018 K g n (M' a) hg h_lt_hyp_1186).2.1 μ
  have hMN := ((val_fld_2018 K g n M hg hM).2.2.2.1 _ 1 h_step_hyp_50412 h_lt_hyp_1186 h_step_hyp_4078).2.2.2 N μ Φ₂ hN hΦ₂
  rw [one_mul] at hMN
  have hc : N.toCoreArithmeticNs2430 = (D'.map (algebraMap O K)).toCoreArithmeticNs2430 := by
    refine core_arithmetic_eq_lem_20290 (hsN.1.trans mvpoly_poly_supp_mem_lem_114.1.symm) fun j w => ?_
    have := hsN.2 (Sum.inl (j, w))
    simp only [SchemesCurvesNs12.wittSubspaceDef_20, Sum.elim_inl, WittSubspaceNs16.mvpolyPolyIdealDef] at this
    rw [this]
    exact (mvpoly_poly_supp_mem_lem_114.2 j w).symm
  have h_le_hyp_7792 : M.toCoreArithmeticNs2430.MatrixLinearNs62 (D'.map (algebraMap O K)).toCoreArithmeticNs2430 μ (h_step_hyp_50412.trans Φ₂) := hc ▸ hMN.1
  have hΘ := (core_arithmetic_eq_lem_11594.cells.val_fld_5428 K g M.toCoreArithmeticNs2430 μ hM.1).1 _ _ _ hg hsK.ne_zero h_le_hyp_7792 h_eq_hyp_9628.1
  have core_arithmetic_eq_lem_15176 : N.val = (D'.map (algebraMap O K)).val := by
    funext i
    have hu := (((core_arithmetic_eq_lem_4442 K g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 _ μ _ h_eq_hyp_4630.1 h_eq_hyp_9628.1).1
    refine hu.unique ⟨hc ▸ hN.2 i, fun j => ?_⟩ ⟨h_eq_hyp_4630.2 i, h_eq_hyp_9628.2 i⟩
    rw [← hΘ]
    exact hMN.2 i j
  rw [← core_arithmetic_eq_lem_15286 hc core_arithmetic_eq_lem_15176]
  exact hsN

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
