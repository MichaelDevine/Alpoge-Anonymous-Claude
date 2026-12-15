import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148 MvPolynomial

theorem matrix_linear_eq_lem_12224 (h : IsPrimeProdEqZeroPred) : IsSubmodulePrimeAbsExistsPred := by
  intro p _ ι _ _ dep K _ _ _ c hc N hN
  obtain ⟨t, ht, h_le_hyp_3840, matrix_linear_mem_lem_1702⟩ := witt_subspace_prop_of_mvpoly_poly_lem_60 (p := p) (dep := dep) (K := K) N
  obtain ⟨A, _, _, f, T, hf, hT, h_prime_spectrum_val_lt_hyp, zmodDef_48⟩ := ht.matrix_linear_eq_of_inj_coeff_lem
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have witt_subspace_eq_zero_lem_174 : ∀ I l i, dep l ≤ i → p ^ i ≤ absDef_436 p I l → T.coeff I = 0 := fun I l i hi hI => by
    apply hf
    rw [h_prime_spectrum_val_lt_hyp, map_zero]
    refine LinearMap.ext fun Q => Subtype.ext ?_
    rw [h_le_hyp_3840]
    exact supp_eq_zero_lem_8 (hN.trans (matrix_linear_le_lem_636 ((Nat.pow_le_pow_right hp1 hi).trans hI))) Q
  have hM : ∀ l, dep l ≤ Finset.univ.sup dep := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨ν, hν, -, mvpoly_poly_tot_deg_le_lem_206⟩ := hT.prod_eq_zero_of_coeff_lem hc K (Finset.univ.sup dep) fun I l => witt_subspace_eq_zero_lem_174 I l _ (hM l)
  have h_lt_hyp_468 : ∀ l i, dep l ≤ i → ν l i = 0 := fun l i hi => by
    refine (Submodule.span_eq_bot.2 ?_).le (hν l i)
    rintro _ ⟨I, hI, rfl⟩
    exact witt_subspace_eq_zero_lem_174 I l i hi (by rw [hI, Pi.single_eq_same])
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hgr : MatrixLinearNs130 p K ν T := mvpoly_poly_tot_deg_le_lem_206 ▸ prod_mem_lem_140 hp h_lt_hyp_468 _
  have hε : ∀ I, ((coreArithmeticDef_1008 p K N).comp f.toLinearMap) (T.coeff I) = coeff_eq_lem_6 p K N I := fun I => by
    refine LinearMap.ext fun Q => ?_
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h_prime_spectrum_val_lt_hyp, submodule_prime_coeff_iff_lem, ← coeff_eq_lem_818 (p := p), ← h_le_hyp_3840]
    rfl
  refine ⟨_, abs_eq_of_coeff_lem hT hν hgr _ hε, fun y B M hB => ?_⟩
  have he : f (gen dep K ν (wittProdDef dep c K y)) = val t y := by
    rw [h p dep c K A ν _ hc.zero h_lt_hyp_468 hM y, ← mvpoly_poly_tot_deg_le_lem_206, ← zmodDef_48]
  have hinv : ∀ y y' : ArtinGaloisNs1088 p ι K, y + y' = 0 → ∀ Q, val t y (val t y' Q) = Q := fun y y' hy Q => by
    apply Subtype.ext
    rw [matrix_linear_mem_lem_1702, matrix_linear_mem_lem_1702, ← artin_galois_eq_zero_lem_142, hy, matrix_linear_eq_zero_lem_934, AlgHom.id_apply]
  rw [← matrix_linear_eq_of_submodule_lem_66 (matrix_linear_mem_lem_1702 y) (hinv _ _ (add_neg_cancel _)) (hinv _ _ (neg_add_cancel _)), ← hB,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun φ => ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply]
  rw [mul_comm, map_mul, map_mul, he, matrix_linear_eq_lem_11536]

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
