import Proofs.PolynomialRings.IntegralPointsCoeffEq186
import Proofs.MatrixLinear.DWeightWeightedHomogIff
import Proofs.MatrixLinear.DMatrixCoeffEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial PolynomialRingsNs1824

namespace PolynomialRingsNs338

theorem mvpoly_poly_eq_of_coeff_nat_deg_lem {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : WittSubspaceNs8 a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    norm_integral_eq_of_measurable_lem G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.mvpolyPolyMvpolyDef_360 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N G) (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H)) := by
  have h := D.matrix_linear_eq_lem_9520 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (coeff_eq_lem_304 hG).monic
    (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H)
  have h_le_hyp_10430 : (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    polynomial_rings_eq_of_coeff_nat_deg_lem hG.deg.le hG.wt
  have coreArithmeticDef_776 : (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := polynomial_rings_eq_of_coeff_nat_deg_lem hH hc
  rw [h_le_hyp_10430, coreArithmeticDef_776] at h
  exact h.symm

theorem polynomial_rings_prop_lem_202 {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : WittSubspaceNs8 a N G)
    (H : (𝓞 F)[X][X]) : (D.mvpolyPolyMvpolyDef_360 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N G) (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have mvpoly_poly_coeff_eq_lem_106 := D.matrix_linear_eq_lem_9520 (MvPolynomial.map (algebraMap (𝓞 F) F)) (coeff_eq_lem_304 hG).monic (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H)
  rw [matrix_linear_eq_of_mvpoly_poly_lem_436, matrix_linear_eq_of_mvpoly_poly_lem_436] at mvpoly_poly_coeff_eq_lem_106
  have h_le_hyp_14450 := coeff_eq_lem_304 (hG.map (algebraMap (𝓞 F) F))
  have hres := D.matrix_linear_prop_of_coeff_lem_6 (w := a * N) (⟨h_le_hyp_14450.monic, h_le_hyp_14450.deg, h_le_hyp_14450.hom⟩ : D.PolynomialRingsNs232 a N _)
    (H := PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact coeff_prop_lem_14 a N _ i)
    (fun i hi => by
      rw [coeff_eq_of_mvpoly_poly_lem_116]
      split_ifs with convexMeasureDef_912
      · exact absurd (Nat.mul_le_mul_left a convexMeasureDef_912) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.mvpolyPolyMvpolyDef_360 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N G) (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.mvpolyPolyMvpolyDef_360, mvpoly_poly_coeff_eq_lem_106] at h2
  exact h2

def IsPolynomialRingsLePred42 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem polynomial_rings_le_lem_1324 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (IsPolynomialRingsLePred42 a N d : ℝ) ≤ ArtinGaloisStruct12 a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_deg_tot_deg_le_hyp : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : IsPolynomialRingsLePred42 a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc IsPolynomialRingsLePred42 a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold ArtinGaloisStruct12
  exact_mod_cast h

end PolynomialRingsNs338

open PolynomialRingsNs338 in
theorem polynomial_rings_le_lem_1458 (hres : D.IsMvpolyPolyFinrankLePred8 IsPolynomialRingsLePred42) : PolynomialRingsNs338 := by
  intro a N F _ _ ArtinGaloisNs1534 H Λ ha hN h_step_hyp_31806 hH hc h_le_hyp_7698 h_lt_hyp_1598
  have hΛ : 0 ≤ Λ := h_le_hyp_7698.tensor_liouville_le_lem_6
  have hP := polynomial_rings_prop_lem_202 h_step_hyp_31806 H
  have hcoeff : ∀ j, (norm_integral_eq_of_measurable_lem ArtinGaloisNs1534 H).coeff j = (D.mvpolyPolyMvpolyDef_360 (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [mvpoly_poly_eq_of_coeff_nat_deg_lem h_step_hyp_31806 hH hc]
    exact mvpoly_poly_coeff_eq_lem_170 hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra coeff_ne_zero_of_val_lem
    have hw := hP coeff_ne_zero_of_val_lem
    rw [Arithmetic2.D.deg_eq_lem_84] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N ArtinGaloisNs1534) (PolynomialRingsNs1824.IsMvpolyPolySuppLePred16 a N H) Λ hΛ
      (coeff_eq_lem_304 h_step_hyp_31806) (coeff_nat_deg_le_lem_58 a N H)
      (fun i => (coeff_prop_lem_14 a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (h_le_hyp_7698.IsMvpolyPolySuppLePred16 a N) (h_lt_hyp_1598.IsMvpolyPolySuppLePred16 a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (IsPolynomialRingsLePred42 a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1324 ha hN) (by linarith))

end Arithmetic2.IntegralPoints
