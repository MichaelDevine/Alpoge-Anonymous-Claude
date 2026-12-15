module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.MatrixLinear.MatrixLinearOneNsCoeffEq6

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisSubstNs

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
open PlacedTensorLiouville.ConvexMeasureNs2026.MatrixLinearOneNs (val coeff_prop_of_sum_lem_16 artin_galois_mem_lem_24 polynomial_rings_eq_of_matrix_lem_194 polynomial_rings_eq_of_matrix_lem_54 polynomial_rings_eq_of_matrix_lem_134 matrix_nat_deg_le_lem_4)

section Subst

variable {A : Type} [CommRing A]

theorem sum_prod_mem_of_nat_deg_lem_2 {ι : Type} (s : Finset ι) (p : A × A) (f : ι → A[X]) (n : ι → ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ n i) :
    val p (∑ i ∈ s, n i) (∏ i ∈ s, f i) = ∏ i ∈ s, val p (n i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_prop_of_sum_lem_16]
  | @insert a s ha ih =>
    have h_prod_mem_hyp_4 : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, n i :=
      (Polynomial.natDegree_prod_le _ _).trans
        (Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha,
      artin_galois_mem_lem_24 p (hf a (Finset.mem_insert_self a s)) h_prod_mem_hyp_4,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem coeff_eq_of_sum_lem_20 {e : ℕ} (he : 0 < e) (F : A[X]) (a c : A[X]) :
    ∑ j : Fin e, C (F.coeff j) * (a ^ (j : ℕ) * c ^ (e - 1 - j)) = val (a, c) (e - 1) (F.map C) := by
  rw [coeff_prop_of_sum_lem_16]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Polynomial.coeff_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem artin_galois_eq_of_matrix_lem_38 (γ g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val (ConvexMeasureNs2026.matrixMatrixDef_274 γ 0, ConvexMeasureNs2026.matrixMatrixDef_274 γ 1) n ((ConvexMeasureNs2026.matrixMatrixDef_274 g i ^ n).map C) = ConvexMeasureNs2026.matrixMatrixDef_274 (g * γ) i ^ n := by
  rw [Polynomial.map_pow, polynomial_rings_eq_of_matrix_lem_134, polynomial_rings_eq_of_matrix_lem_194, polynomial_rings_eq_of_matrix_lem_54]
  simp [Matrix.map_apply]

end Subst

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

def matrix_linear_eq_lem_11738 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (v : Fin k) : (𝓞 L)[X] :=
  ∏ w ∈ Finset.univ.erase v, ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (2 * b)

def matrixDef_344 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  Matrix.of fun p p' => if p.1 = p'.1 then ConvexMeasureNs2026.matrixCoeffDef_6 (matrix_linear_eq_lem_11738 E b p.1) (2 * b) (2 * b) p.2 p'.2 else 0

theorem matrix_eq_lem_1040 (E : h.ArtinGaloisNs1830 k) (v : Fin k) : E.submoduleZmodDef_2 v * (E.submoduleZmodDef_2 v)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [E.one v]; exact isUnit_one)

theorem matrix_eq_lem_2540 (E : h.ArtinGaloisNs1830 k) (b : ℕ) : ArtinGaloisStruct2 E b * polynomialRingsDef_2 E b = matrixDef_344 E b := by
  refine Matrix.ext fun p p' => ?_
  obtain ⟨v, i⟩ := p
  obtain ⟨v', i'⟩ := p'
  have hb : 0 < b := by have := i.2; omega
  have hk : 0 < k := Fin.pos v
  have he : 0 < artin_galois_le_lem_2990 k b := by unfold artin_galois_le_lem_2990; positivity
  have hsum : (ArtinGaloisStruct2 E b * polynomialRingsDef_2 E b) (v, i) (v', i') =
      (∑ j : Fin (artin_galois_le_lem_2990 k b), C ((coeffAbsSumDef E v' ^ (i' : ℕ) * artinGaloisDef_1036 E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', coeffAbsSumDef E w ^ (2 * b)).coeff j) *
        (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 0 ^ (j : ℕ) * ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 1 ^ (artin_galois_le_lem_2990 k b - 1 - j))).coeff i := by
    simp only [Matrix.mul_apply, ArtinGaloisStruct2, polynomialRingsDef_2, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have IsPolyCoeffNatDegLePred6 : artin_galois_le_lem_2990 k b - 1 = ((i' : ℕ) + (2 * b - 1 - i')) + ∑ w ∈ Finset.univ.erase v', 2 * b := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    unfold artin_galois_le_lem_2990
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hi := i'.2
    have h2 : 2 * (k' + 1) * b = (k' + 1 - 1) * (2 * b) + 2 * b := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h2]
    generalize (k' + 1 - 1) * (2 * b) = M
    omega
  have mvpoly_poly_coeff_eq_lem_106 : (coeffAbsSumDef E v' ^ (i' : ℕ) * artinGaloisDef_1036 E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', coeffAbsSumDef E w ^ (2 * b)).map C =
      ((ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 0 ^ (i' : ℕ)).map C * (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 1 ^ (2 * b - 1 - i')).map C) *
        ∏ w ∈ Finset.univ.erase v', (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w) 0 ^ (2 * b)).map C := by
    simp only [coeffAbsSumDef, artinGaloisDef_1036, Polynomial.map_mul, Polynomial.map_prod]
  have core_arithmetic_eq_lem_3242 : ((ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 0 ^ (i' : ℕ)).map C).natDegree ≤ i' :=
    Polynomial.natDegree_map_le.trans (matrix_nat_deg_le_lem_4 _ _ _)
  have has_deriv_eq_lem_62 : ((ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ 2 * b - 1 - i' :=
    Polynomial.natDegree_map_le.trans (matrix_nat_deg_le_lem_4 _ _ _)
  have h_poly_hyp_102 : ∀ w ∈ Finset.univ.erase v', ((ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w) 0 ^ (2 * b)).map C).natDegree ≤ 2 * b :=
    fun w _ => Polynomial.natDegree_map_le.trans (matrix_nat_deg_le_lem_4 _ _ _)
  have h_ne_hyp_158 : ((ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 0 ^ (i' : ℕ)).map C *
      (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v') 1 ^ (2 * b - 1 - i')).map C).natDegree ≤ (i' : ℕ) + (2 * b - 1 - i') :=
    Polynomial.natDegree_mul_le.trans (add_le_add core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62)
  have h_eq_hyp_7690 : (∏ w ∈ Finset.univ.erase v', (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w) 0 ^ (2 * b)).map C).natDegree ≤
      ∑ w ∈ Finset.univ.erase v', 2 * b :=
    (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum h_poly_hyp_102)
  have zmodDef_48 := coeff_eq_of_sum_lem_20 he (coeffAbsSumDef E v' ^ (i' : ℕ) * artinGaloisDef_1036 E v' ^ (2 * b - 1 - i') *
      ∏ w ∈ Finset.univ.erase v', coeffAbsSumDef E w ^ (2 * b)) (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 0) (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 1)
  have h_step_hyp_22702 : val (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 0, ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v)⁻¹ 1) (artin_galois_le_lem_2990 k b - 1)
      ((coeffAbsSumDef E v' ^ (i' : ℕ) * artinGaloisDef_1036 E v' ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', coeffAbsSumDef E w ^ (2 * b)).map C) =
      ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v' * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (i' : ℕ) * ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v' * (E.submoduleZmodDef_2 v)⁻¹) 1 ^ (2 * b - 1 - i') *
        ∏ w ∈ Finset.univ.erase v', ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (2 * b) := by
    rw [mvpoly_poly_coeff_eq_lem_106, IsPolyCoeffNatDegLePred6, artin_galois_mem_lem_24 _ h_ne_hyp_158 h_eq_hyp_7690, artin_galois_mem_lem_24 _ core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, sum_prod_mem_of_nat_deg_lem_2 _ _ _ _ h_poly_hyp_102]
    simp only [artin_galois_eq_of_matrix_lem_38]
  rw [hsum, zmodDef_48, h_step_hyp_22702]
  have hX : ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v * (E.submoduleZmodDef_2 v)⁻¹) 0 = X := by
    rw [matrix_eq_lem_1040]; simp [ConvexMeasureNs2026.matrixMatrixDef_274]
  by_cases core_arithmetic_eq_lem_15176 : v = v'
  · subst core_arithmetic_eq_lem_15176
    have h1 : ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v * (E.submoduleZmodDef_2 v)⁻¹) 1 = 1 := by
      rw [matrix_eq_lem_1040]; simp [ConvexMeasureNs2026.matrixMatrixDef_274]
    rw [hX, h1, one_pow, mul_one]
    simp only [matrixDef_344, Matrix.of_apply, if_true, ConvexMeasureNs2026.matrixCoeffDef_6, matrix_linear_eq_lem_11738]
    rw [mul_comm]
  · have hmem : v ∈ Finset.univ.erase v' := Finset.mem_erase.mpr ⟨core_arithmetic_eq_lem_15176, Finset.mem_univ _⟩
    have hdvd : (X : (𝓞 L)[X]) ^ (2 * b) ∣ ∏ w ∈ Finset.univ.erase v',
        ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (2 * b) := by
      have := Finset.dvd_prod_of_mem (fun w => ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 w * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (2 * b)) hmem
      simpa only [hX] using this
    have h0 := Polynomial.X_pow_dvd_iff.mp (Dvd.dvd.mul_left hdvd
      (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v' * (E.submoduleZmodDef_2 v)⁻¹) 0 ^ (i' : ℕ) * ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v' * (E.submoduleZmodDef_2 v)⁻¹) 1 ^ (2 * b - 1 - i')))
      i i.2
    rw [h0]
    simp [matrixDef_344, core_arithmetic_eq_lem_15176]

theorem artin_galois_eq_lem_8260 (E : h.ArtinGaloisNs1830 k) (v w : Fin k) :
    (E.submoduleZmodDef_2 w * (E.submoduleZmodDef_2 v)⁻¹) 0 1 = E.submoduleZmodDef_2 w 0 1 * E.submoduleZmodDef_2 v 0 0 - E.submoduleZmodDef_2 w 0 0 * E.submoduleZmodDef_2 v 0 1 := by
  rw [Matrix.inv_def, E.one v, Ring.inverse_one, one_smul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.adjugate_fin_two]
  simp
  ring

theorem poly_coeff_ne_zero_lem_6 (E : h.ArtinGaloisNs1830 k) (b : ℕ) (v : Fin k) : (matrix_linear_eq_lem_11738 E b v).coeff 0 ≠ 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, matrix_linear_eq_lem_11738, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
  rw [Polynomial.eval_pow]
  refine pow_ne_zero _ ?_
  have hw' : w ≠ v := Finset.ne_of_mem_erase hw
  have hc : ∀ u i j, E.g u i j = ((E.submoduleZmodDef_2 u i j : 𝓞 L) : L) := fun u i j => by rw [E.cast u]; rfl
  simp only [ConvexMeasureNs2026.matrixMatrixDef_274, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_add]
  rw [artin_galois_eq_lem_8260]
  intro h0
  apply E.IsMatrixLePred24 hw'
  rw [hc, hc, hc, hc]
  exact_mod_cast (show E.submoduleZmodDef_2 w 0 0 * E.submoduleZmodDef_2 v 0 1 = E.submoduleZmodDef_2 w 0 1 * E.submoduleZmodDef_2 v 0 0 by linear_combination -h0)

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisSubstNs
