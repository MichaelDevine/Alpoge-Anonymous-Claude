import Mathlib
import Proofs.PolynomialRings.PolynomialRingsPolyNs4PolyPolynomialRings1102
import Proofs.MatrixLinear.PolynomialRingsPolyNs4ValMatrixLinearLe
import Proofs.ArtinGalois.EPolyEq290

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsPolyNs4

open MvPolynomial AbelianHeightsNs446.E AbelianHeightsNs446.G

theorem artin_galois_eq_lem_3284 : AbelianHeightsNs446.X.PolynomialRingsNs1846 := by
  intro F _ _ z δ ξ lam m hδ MvpolyPolyStruct378 _ _ η hG w hw MatrixLinearNs996 h_step_hyp_43882 IsPolyCoeffNatDegLePred6 ht h_step_hyp_43756
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have matrix_linear_mem_lem_1702 : Transcendental (IsMvpolyPolyAbsLtPred2 z η) (η w) := ArtinGaloisNs2746.artin_galois_prop_lem_1384 z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 ≤ δ ^ 10 := by
    rw [ArtinGaloisNs2746.finrank_eq_lem_300 z η w hw]
    simpa [rho] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (IsMvpolyPolyAbsLtPred2 z η) {η w}) MvpolyPolyStruct378 := by
    apply FiniteDimensional.of_finrank_pos
    rw [ArtinGaloisNs2746.finrank_eq_lem_300 z η w hw]
    exact Module.finrank_pos
  have h_ne_zero_hyp_400 : MatrixLinearNs996.vars ⊆ IsPolynomialRingsLtPred94 z := by
    intro i hi
    have h1 := h_step_hyp_43882.1.1 hi
    simp only [IsPolynomialRingsLePred, IsPolynomialRingsLtPred94, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have h_ne_zero_hyp_1708 : MatrixLinearNs996 ≠ 0 := by
    intro h
    apply h_step_hyp_43882.1.2
    rw [h]
    simp
  set N := aeval (ArtinGaloisNs2746.polyDef_32 z η w) MatrixLinearNs996 with hN
  have h_poly_hyp_4 : Polynomial.aeval (η w) N = aeval η MatrixLinearNs996 := ArtinGaloisNs2746.poly_eq_of_mvpoly_lem_114 z η w hw MatrixLinearNs996 h_ne_zero_hyp_400
  have hNe : aeval η MatrixLinearNs996 ≠ 0 := ArtinGaloisNs2746.polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 z η hind MatrixLinearNs996 h_ne_zero_hyp_400 h_ne_zero_hyp_1708
  have val_fld_4070 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← h_poly_hyp_4, h, map_zero]
  have h_tot_deg_le_hyp_6 : N.natDegree ≤ δ ^ 14 := (ArtinGaloisNs2746.nat_deg_tot_deg_le_of_mvpoly_poly_lem_16 z η w MatrixLinearNs996).trans IsPolyCoeffNatDegLePred6
  let ι := {nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ) //
    (∃ π, IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π) ∧ 0 < nu (aeval η MatrixLinearNs996)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := polynomial_rings_eq_lem_1844 (IsMvpolyPolyAbsLtPred2 z η) MvpolyPolyStruct378 (η w) matrix_linear_mem_lem_1702 hfin N (δ ^ 10) (δ ^ 14) val_fld_4070 h_tot_deg_le_hyp_6 hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [h_poly_hyp_4]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have h_card_le_hyp_66 : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → MvpolyPolyStruct378 := fun i => aeval η (lam i) with hx
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : mvpolyPolyMvpolyDef_136 lam η = aeval x abelianHeightsDef_110 := by simp [mvpolyPolyMvpolyDef_136, mvpolyPolyMvpolyDef_294, mvpolyPolyMvpolyDef_70, abelianHeightsDef_110, mvpolyPolyDef_1216, mvpolyPolyDef_290, hx]
  have log_height_abs_le_lem : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : MvpolyPolyStruct378) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : IsMvpolyPolyAbsLtPred2 z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, abs_sum_le_lem_246, norm_le_lem_26⟩ := matrix_linear_eq_lem_6990 MvpolyPolyStruct378 ι (fun j => j.1) log_height_abs_le_lem x (polynomialRingsDef_702 δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := h_step_hyp_43756 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, log_height_abs_le_lem j _ (Nat.factorial_ne_zero _), sub_zero, matrix_linear_eq_of_mvpoly_poly_lem_12] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact abs_sum_le_lem_246, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := norm_le_lem_26 ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, htx]
  exact ⟨h1, h2⟩

end AbelianHeightsNs446.X.PolynomialRingsPolyNs4

namespace AbelianHeightsNs446.X

theorem artin_galois_eq_lem_2254 : PolynomialRingsNs1846 := PolynomialRingsPolyNs4.artin_galois_eq_lem_3284

end AbelianHeightsNs446.X
