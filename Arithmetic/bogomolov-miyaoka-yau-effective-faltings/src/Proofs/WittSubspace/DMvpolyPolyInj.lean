import Proofs.WittSubspace.DMvpolyPolyDiscr
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

namespace Arithmetic2.D
open NumberField Polynomial PlacedTensorLiouville
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

def mvpolyPolyInjDef_10 (cg ci : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := cg a N d + ci a N d

theorem witt_subspace_prop_of_mvpoly_poly_lem_116 {R S ι : Type} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial ι R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

theorem PolynomialRingsBoxNs2.abelian_heights_eq_lem_336 {R K : Type} [CommRing R] [Field K] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : PolynomialRingsBoxNs2 a N G) (φ : R →+* K) : PolynomialRingsNs232 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

theorem mvpoly_poly_eq_of_witt_lem {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (AlgClosureLoc6 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    wittMvpolyDef_10 σ G = G.map (MvPolynomial.map (wittPrimeDef_28.comp σ)) := by
  rw [wittMvpolyDef_10, Polynomial.map_map]
  congr 1
  ext <;> simp

theorem witt_subspace_prop_lem_282 {cg ci : ℕ → ℕ → ℕ → ℕ} (hg : IsMvpolyPolyFinrankNeZeroPred10 cg) (hi : IsMvpolyPolyFinrankNeZeroPred ci) :
    IsMvpolyPolyFinrankNeZeroPred12 (mvpolyPolyInjDef_10 cg ci) := by
  intro a N d F _ _ hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  obtain ⟨IsPolynomialRingsExistsPred178, h_le_hyp_1616, h_step_hyp_3832, h_step_hyp_38654⟩ := hg a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2 h_step_hyp_51656 h_step_hyp_44044 polynomial_rings_eq_lem_148
  obtain ⟨Ei, h_lt_hyp_2190, h_step_hyp_7102, h_step_hyp_60192⟩ := hi a N d F hd ArtinGaloisNs1534 α₁ β₁ h_mvpoly_poly_hyp_52 Λ hΛ h_step_hyp_46990 h_mem_hyp_750 matrix_linear_le_lem_662 polyCoeffSumDef_2
  refine ⟨IsPolynomialRingsExistsPred178 * Ei, mul_ne_zero h_le_hyp_1616 h_lt_hyp_2190, ?_, fun p _ σ h_step_hyp_49208 hkp => ?_⟩
  · calc artinGaloisDef (IsPolynomialRingsExistsPred178 * Ei) ≤ artinGaloisDef IsPolynomialRingsExistsPred178 + artinGaloisDef Ei := WittSubspaceNs70.log_abs_le_lem_66 _ _
      _ ≤ cg a N d * (1 + Λ) + ci a N d * (1 + Λ) := add_le_add h_step_hyp_3832 h_step_hyp_7102
      _ = (mvpolyPolyInjDef_10 cg ci a N d : ℝ) * (1 + Λ) := by
        simp only [mvpolyPolyInjDef_10, Nat.cast_add]
        ring
  · have hpg : ¬ (p : ℤ) ∣ IsPolynomialRingsExistsPred178 := fun h => h_step_hyp_49208 (dvd_mul_of_dvd_left h Ei)
    have hpi : ¬ (p : ℤ) ∣ Ei := fun h => h_step_hyp_49208 (dvd_mul_of_dvd_right h IsPolynomialRingsExistsPred178)
    have val_fld_4140 : h_mvpoly_poly_hyp_52.IsHomogeneous (a - 1) :=
      witt_subspace_prop_of_mvpoly_poly_lem_116 (IsFractionRing.injective (𝓞 F) F) h_mem_hyp_750.val_fld_4140
    refine ⟨h_mem_hyp_750.a1, h_mem_hyp_750.N2, ?_, val_fld_4140.map _, h_step_hyp_60192 p σ hpi hkp, h_step_hyp_38654 p σ hpg hkp⟩
    rw [mvpoly_poly_eq_of_witt_lem]
    exact h_step_hyp_46990.abelian_heights_eq_lem_336 _

end Arithmetic2.D
