import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open PolynomialRingsNs50

variable {R : Type} [CommRing R] {g : ℕ}

private lemma CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 {C C' C'' : CoreArithmeticNs2430 R g} {μ : Rˣ} (h' : C.CoreArithmeticNs2712 μ C')
    (h'' : C.CoreArithmeticNs2712 μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨h_step_hyp_62804, prop_fld_290⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext n
    have h1 := hc' j (n + j)
    have h2 := prop_fld_290 j (n + j)
    simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' h_step_hyp_62804
  subst hf
  rw [hg', h_step_hyp_62804]

private lemma CoreArithmeticNs2430.MatrixLinearNs62.witt_subspace_eq_lem_1468 (cells : ConvexMeasureNs20) {C D : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hD : D.CoreArithmeticModelNs)
    {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.MatrixLinearNs62 D μ Φ) (hd : C.CoreArithmeticNs946 fun _ : Unit => (1 : R)) :
    D.CoreArithmeticNs946 fun _ : Unit => (1 : R) := by
  intro L _ _ ρ
  refine ⟨fun _ => ?_, fun _ => ⟨(), by simp⟩⟩
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((cells.core_arithmetic_eq_lem_24118.val_fld_4804 R).2 μ).2 Φ hiso.1).2.2.1 L ρ
  have h_step_hyp_48018 := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g C hC).2.2.2.2.2.1 L ρ).2.2.2.2 D μ Φ Φ' hD hiso h_step_hyp_48670 hcomm
  have hic : IsIntegrallyClosed (C.map ρ).ring := (hd L ρ).1 ⟨(), by simp⟩
  rw [← h_step_hyp_48018.2]
  exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (C.map ρ).ring).toRingEquiv

private lemma CoreArithmeticNs2430.matrix_eq_lem_46 {R' R'' : Type} [CommRing R'] [CommRing R''] (C : CoreArithmeticNs2430 R g) (ρ : R →+* R')
    (σ : R' →+* R'') : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map, CoreArithmeticNs2430.mk.injEq, true_and]
  funext j
  ext n
  simp [HahnSeries.map]

private lemma CoreArithmeticNs2430.core_arithmetic_not_lem_6 (cells : ConvexMeasureNs20) {C : CoreArithmeticNs2430 R g} (hg : 0 < g) (hC : C.CoreArithmeticModelNs)
    (hd : C.CoreArithmeticNs946 fun _ : Unit => (1 : R)) (L : Type) [Field L] (ρ : R →+* L) : ¬ (C.map ρ).ArtinGaloisNs2700 := by
  intro h_step_hyp_23802
  let ι : L →+* AlgebraicClosure L := algebraMap L (AlgebraicClosure L)
  have core_arithmetic_eq_lem_15176 : (C.map ρ).CoreArithmeticModelNs := ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g C hC).2.2.2.2.2.1 L ρ).1
  have hv' : (C.map (ι.comp ρ)).CoreArithmeticModelNs :=
    ((cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g C hC).2.2.2.2.2.1 _ (ι.comp ρ)).1
  have h_ideal_norm_ideal_lt_hyp : (C.map (ι.comp ρ)).ArtinGaloisNs2700 := by
    rw [← CoreArithmeticNs2430.matrix_eq_lem_46]
    exact (cells.val_fld_4366 L g (C.map ρ) hg core_arithmetic_eq_lem_15176).2.2.2 _ ι h_step_hyp_23802
  have hic : IsIntegrallyClosed (C.map (ι.comp ρ)).ring := (hd _ (ι.comp ρ)).1 ⟨(), by simp⟩
  exact (cells.val_fld_4366 _ g _ hg hv').1 h_ideal_norm_ideal_lt_hyp hic

private lemma CoreArithmeticNs2430.CoreArithmeticNs3540.tensorLiouvilleDef_6 (cells : ConvexMeasureNs20) {C D C' D' : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {μ : Rˣ}
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hC' : C.CoreArithmeticNs2712 μ C') (hD' : D.CoreArithmeticNs2712 μ D')
    (hs : C.CoreArithmeticNs3540 S b D) : ∃ b', C'.CoreArithmeticNs3540 S b' D' := by
  obtain ⟨⟨polynomial_rings_eq_lem_496, h_step_hyp_43102, h_mem_hyp_3828, Φ, hiso, matrix_eq_lem_224⟩, hN, h_step_hyp_5298⟩ := hs
  obtain ⟨C₁, mvpolyPolyNormDef_2, -, hC₁, h_step_hyp_11786, h_cont_hyp_42, -, -, -⟩ := (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g C hC).2.2.2.2.1 μ
  obtain ⟨D₁, h_eq_hyp_2356, h_step_hyp_22944, h_le_hyp_11480, h_step_hyp_25884, h_step_hyp_29972, h_step_hyp_39548, h_eq_hyp_3928, -⟩ :=
    (cells.core_arithmetic_eq_lem_24118.val_fld_5560 R g D h_step_hyp_43102).2.2.2.2.1 μ
  obtain rfl := CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 hC' hC₁
  obtain rfl := CoreArithmeticNs2430.CoreArithmeticNs2712.convex_measure_mem_lem_14 hD' h_le_hyp_11480
  have h_eq_hyp_9320 := cells.core_arithmetic_eq_lem_24118.val_fld_4804 R
  have hsymm := ((h_eq_hyp_9320.2 μ).2 mvpolyPolyNormDef_2 h_step_hyp_11786.1).1
  have h1 := ((h_eq_hyp_9320.2 1).2 Φ hiso.1).2.1 μ h_eq_hyp_2356 h_step_hyp_25884.1
  have h2 := ((h_eq_hyp_9320.2 μ⁻¹).2 mvpolyPolyNormDef_2.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩), Ψ (r • y) = r • Ψ y := fun Ψ r y => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    congr 1
    have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
      rw [HahnSeries.algebraMap_apply']
      simp
    rw [← h]
    exact Ψ.commutes r
  have hf : ∀ j, C'.f j = (μ : R) ^ j • mvpolyPolyNormDef_2 (C.f j) := by
    intro j
    ext n
    have h := hC'.2 j (n + j)
    simp only [CoreArithmeticNs2430.c, add_sub_cancel_right] at h
    rw [h, HahnSeries.coeff_smul, h_cont_hyp_42, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring
  have core_arithmetic_eq_of_matrix_lem_590 : C'.polynomial_rings_eq_lem_74 (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • mvpolyPolyNormDef_2 (C.polynomial_rings_eq_lem_74 b) := by
    simp only [CoreArithmeticNs2430.polynomial_rings_eq_lem_74, hf, map_add, map_sum, polynomial_rings_eq_of_mvpoly_poly_lem_560, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, h_step_hyp_22944, ?_, mvpolyPolyNormDef_2.symm.trans (Φ.trans h_eq_hyp_2356), ⟨h2, ?_⟩, ?_⟩, h_eq_hyp_3928 hN, ?_⟩⟩
  · simp [polynomial_rings_eq_lem_496 h (hC'.1 ▸ hh)]
  · rw [hD'.1, h_mem_hyp_3828]
  · rw [← h_step_hyp_25884.2, ← hiso.2, ← h_step_hyp_11786.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  · rw [core_arithmetic_eq_of_matrix_lem_590, AlgEquiv.trans_apply, AlgEquiv.trans_apply, polynomial_rings_eq_of_mvpoly_poly_lem_560, AlgEquiv.symm_apply_apply,
      polynomial_rings_eq_of_mvpoly_poly_lem_560, matrix_eq_lem_224, polynomial_rings_eq_of_mvpoly_poly_lem_560]
    ext n
    rw [HahnSeries.coeff_smul, h_step_hyp_29972, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hn
    · subst hn
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  · rw [h_step_hyp_39548]
    exact h_step_hyp_5298

theorem PolynomialRingsNs420 : IsCoreArithmeticEqPred2002 := by
  intro cells R _ g C D hg hC
  exact ⟨fun _ _ _ _ _ hC' hD' hs => CoreArithmeticNs2430.CoreArithmeticNs3540.tensorLiouvilleDef_6 cells hC hC' hD' hs,
    fun _ _ hD hiso hd => CoreArithmeticNs2430.MatrixLinearNs62.witt_subspace_eq_lem_1468 cells hC hD hiso hd,
    fun hd L _ ρ => CoreArithmeticNs2430.core_arithmetic_not_lem_6 cells hg hC hd L ρ⟩

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
