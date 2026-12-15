import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs438MvpolyPolySum
import Proofs.PolynomialRings.PolynomialRingsNs734PolynomialRings926
import Proofs.PolynomialRings.PolynomialRingsNs1312TensorLiouvilleEq
import Proofs.PolynomialRings.PolynomialRingsNs1786PolynomialRings1184
import Proofs.ArtinGalois.ArtinGaloisNs3156CoeffMem4

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
open PolynomialRingsNs50

private lemma mvpoly_poly_mem_of_val_lem (cells : ConvexMeasureNs20) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : CoreArithmeticNs2430 O g)
    (D' : CoreArithmeticNs2430 L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.CoreArithmeticModelNs) (hN : D'.PolynomialRingsNs74) (hiso : (D.map O.subtype).MatrixLinearNs62 D' 1 Φ)
    (hdisc : ∀ p ∈ matrixLinearDef_1268 g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ CoreArithmeticEchelonNs2 j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        IsMvpolyPolySuppEqZeroPred j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have h_le_hyp_5180 : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (PolynomialRingsNs734.mvpoly_poly_sum_exists_lem_16 cells D' hg hD' Ψ j h) else 0
  have h_step_hyp_40388 : ∀ j (h : 2 * g ≤ j), IsMvpolyPolySuppEqZeroPred j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      IsMvpolyPolySuppEqZeroPred j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (PolynomialRingsNs734.mvpoly_poly_sum_exists_lem_16 cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := PolynomialRingsNs734.artin_galois_mem_lem_1010 cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := h_step_hyp_40388 j hj.1
    obtain ⟨h_ne_hyp_46, h_step_hyp_15650⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_ne_hyp_46, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 := PolynomialRingsNs1786.coeff_mem_of_mvpoly_poly_lem_28 cells.core_arithmetic_eq_lem_24118.val_fld_4804 cells.core_arithmetic_eq_lem_24118.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (PolynomialRingsNs734.artin_galois_mem_lem_1010 cells O D D' Φ hD' hiso j h_ne_hyp_46).1
      (PolynomialRingsNs734.artin_galois_mem_lem_1010 cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (PolynomialRingsNs734.coeff_mem_of_val_lem_6 cells O D' hg hs hD' hN hdisc j hj1)
      (PolynomialRingsNs734.coeff_mem_of_val_lem_6 cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => h_le_hyp_5180 j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => h_le_hyp_5180 (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, polynomial_rings_eq_of_mvpoly_poly_lem_560.1, polynomial_rings_eq_of_mvpoly_poly_lem_560.2⟩

theorem matrix_linear_ne_zero_lem_704 : IsCoreArithmeticEqPred2098 := by
  intro cells val_fld_3586 matrix_linear_dvd_of_ideal_prime_lem L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := mvpoly_poly_mem_of_val_lem cells O D D' Φ hg hs hD' hN hiso hdisc
  have h_step_hyp_25902 := ArtinGaloisNs3156.coeff_mem_of_val_lem_8 O D (fun j => Φ.symm (D'.f j)) F cells val_fld_3586 matrix_linear_dvd_of_ideal_prime_lem hg hs hD hY hF
  obtain ⟨Z, IsConvexMeasureExistsPred82, hrel⟩ := PolynomialRingsNs1312.inf_place_finrank_sum_exists_lem O cells D hD (fun j => Φ.symm (D'.f j)) hY h_step_hyp_25902 F hF
  exact CoreArithmeticNs438.matrix_linear_mem_of_abs_lem_6 _ (PolynomialRingsNs1312.polynomial_rings_ne_zero_lem_6 O hs) Z IsConvexMeasureExistsPred82 hrel

end Arithmetic2.MilnorWood.Genus.WittSubspaceNs1120
