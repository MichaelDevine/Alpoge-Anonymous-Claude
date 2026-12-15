import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixLinear320
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix

variable {g : ℕ}

private lemma matrix_linear_eq_lem_924 (q : ℚ) (D : ℕ) (hD0 : 0 < D) (hD : q.den ∣ D) :
    ∃ z : ℤ, (q : ℂ) = z / D := by
  obtain ⟨m, rfl⟩ := hD
  have hm : (m : ℂ) ≠ 0 := by
    have : m ≠ 0 := by
      rintro rfl
      simp at hD0
    exact_mod_cast this
  refine ⟨q.num * m, ?_⟩
  rw [Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ hm]

private lemma matrix_linear_eq_lem_390 (L : ℕ) (hL : 0 < L) (γ : IsMultiplicativeSpectrumPoint g) (hγ : TensorLiouvilleNs68 (4 * L ^ 2) γ.1 1)
    (y : PolynomialRingsNs1822 g → ℤ) : ∃ k : PolynomialRingsNs1822 g → ℤ,
      complexAnalyticDef_30 ℂ γ *ᵥ (fun i => (y i : ℂ) / L) = fun i => (y i : ℂ) / L + 2 * L * k i := by
  choose E hE using hγ
  refine ⟨fun i => 2 * ∑ j, E i j * y j, ?_⟩
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  funext i
  have h_step_hyp_29162 : ∀ j, ((γ.1 i j : ℤ) : ℂ) = (1 : AbelianHeightsNs14 g ℂ) i j + 4 * (L : ℂ) ^ 2 * E i j := by
    intro j
    have h := hE i j
    rw [Matrix.sub_apply, sub_eq_iff_eq_add] at h
    rw [h, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> push_cast <;> ring
  simp only [complexAnalyticDef_30, Matrix.mulVec, dotProduct, Matrix.map_apply, h_step_hyp_29162, add_mul, Finset.sum_add_distrib,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

private lemma matrix_linear_eq_lem_12054 (val_fld_3160 : IsComplexAnalyticLtPred) (τ : ArtinGaloisNs1088 g) (L : ℕ) (hL : 0 < L) (γ : IsMultiplicativeSpectrumPoint g)
    (hγ : TensorLiouvilleNs68 (4 * L ^ 2) γ.1 1) (y : PolynomialRingsNs1822 g → ℂ) (hy : ∀ i, ∃ z : ℤ, y i = z / L) :
    artinGaloisDef_1422 τ (complexAnalyticDef_30 ℂ γ *ᵥ y) = artinGaloisDef_1422 τ y ∧ sumDef_598 τ (complexAnalyticDef_30 ℂ γ *ᵥ y) = sumDef_598 τ y := by
  choose z hz using hy
  have hy' : y = fun i => (z i : ℂ) / L := funext hz
  obtain ⟨k, hk⟩ := matrix_linear_eq_lem_390 L hL γ hγ z
  rw [hy', hk]
  exact val_fld_3160 g L τ z k hL

private def matrixDef_358 (γ : IsMultiplicativeSpectrumPoint g) : IsMultiplicativeSpectrumPoint g :=
  ⟨-γ.1, by
    rw [SymplecticGroup.mem_iff]
    simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact SymplecticGroup.mem_iff.mp γ.2⟩

private lemma matrix_det_eq_lem_202 (Y : ArtinGaloisNs1088 g) : (-Y)⁻¹ = -Y⁻¹ := by
  by_cases h : IsUnit Y.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul Y h]
  · have h' : ¬IsUnit (-Y).det := by
      rw [Matrix.det_neg]
      intro hu
      exact h (isUnit_of_mul_isUnit_right hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

private lemma matrix_eq_lem_2786 (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g) : den (matrixDef_358 γ).1 τ = -den γ.1 τ := by
  simp only [den, matrixDef_358]
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Finset.sum_neg_distrib]
  ring

private lemma matrix_linear_eq_lem_2598 (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) : complexAnalyticDef_36 (matrixDef_358 γ) v = complexAnalyticDef_36 γ v := by
  have hnum : ((matrixDef_358 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v +
      ((matrixDef_358 γ).1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ =
      -((γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) := by
    simp only [matrixDef_358]
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.mul_apply, Finset.sum_neg_distrib]
    ring
  simp only [complexAnalyticDef_36, arithmeticAction]
  rw [hnum, matrix_eq_lem_2786, matrix_det_eq_lem_202, neg_mul_neg]

theorem matrix_linear_eq_lem_2172 : IsComplexAnalyticEqPred112 := by
  intro val_fld_3414 val_fld_3542 val_fld_3160 val_fld_6122 val_fld_1732 g y₀ v1 hv1 h_step_hyp_7972
  obtain ⟨artinGaloisDef_1116, core_arithmetic_eq_lem_9086⟩ := val_fld_1732 g v1 hv1 ⟨y₀, h_step_hyp_7972⟩
  set L₀ : ℕ := (∏ i, (y₀ i).den) * ∏ a, ∏ i, (artinGaloisDef_1116 a i).den with h_lt_hyp_1648
  have h_lt_hyp_1666 : 0 < L₀ := Nat.mul_pos (Finset.prod_pos fun i _ => (y₀ i).den_pos)
    (Finset.prod_pos fun a _ => Finset.prod_pos fun i _ => (artinGaloisDef_1116 a i).den_pos)
  have hy₀ : ∀ i, ∃ z : ℤ, ((y₀ i : ℚ) : ℂ) = z / L₀ := fun i =>
    matrix_linear_eq_lem_924 _ _ h_lt_hyp_1666
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i => (y₀ i).den) (Finset.mem_univ i)) _)
  have h_exists_hyp_414 : ∀ a i, ∃ z : ℤ, ((artinGaloisDef_1116 a i : ℚ) : ℂ) = z / L₀ := fun a i =>
    matrix_linear_eq_lem_924 _ _ h_lt_hyp_1666 (dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun i => (artinGaloisDef_1116 a i).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ i, (artinGaloisDef_1116 a i).den) (Finset.mem_univ a))) _)
  let W : complexAnalyticDef_90 g → ArtinGaloisNs1088 g := fun v => of fun j a => sumDef_598 (sym v) (fun i => (artinGaloisDef_1116 a i : ℂ)) j
  have core : ∀ γ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (4 * L₀ ^ 2) γ.1 1 → ∀ v ∈ ArtinGaloisNs2080 g,
      mvpolyPolyDef_720 (sym v) y₀ • W (complexAnalyticDef_36 γ v) = mvpolyPolyDef_720 (sym (complexAnalyticDef_36 γ v)) y₀ • (den γ.1 (sym v) * W v) := by
    intro γ hγ v core_arithmetic_eq_lem_15176
    have h4 : TensorLiouvilleNs68 4 γ.1 1 := fun i j =>
      (Int.natCast_dvd_natCast.mpr (Dvd.intro (L₀ ^ 2) rfl)).trans (hγ i j)
    obtain ⟨κ, -, hκ⟩ := val_fld_6122 g γ h4 v core_arithmetic_eq_lem_15176
    have hθ : mvpolyPolyDef_720 (sym v) y₀ = κ * mvpolyPolyDef_720 (sym (complexAnalyticDef_36 γ v)) y₀ := by
      rw [(val_fld_3414 g).1, (val_fld_3414 g).1, (hκ _).1, (matrix_linear_eq_lem_12054 val_fld_3160 _ L₀ h_lt_hyp_1666 γ hγ _ hy₀).1]
    have hW : den γ.1 (sym v) * W v = κ • W (complexAnalyticDef_36 γ v) := by
      ext j a
      have h := congrFun (hκ fun i => (artinGaloisDef_1116 a i : ℂ)).2 j
      rw [(matrix_linear_eq_lem_12054 val_fld_3160 _ L₀ h_lt_hyp_1666 γ hγ _ (h_exists_hyp_414 a)).2] at h
      simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    rw [hW, hθ, smul_smul, mul_comm]
  refine ⟨2 * L₀ ^ 2, W, by positivity, fun i j => (val_fld_3542 g (artinGaloisDef_1116 j)).2 i, core_arithmetic_eq_lem_9086, ?_⟩
  intro γ hγ
  have h2 : 2 * (2 * L₀ ^ 2) = 4 * L₀ ^ 2 := by ring
  rw [h2] at hγ
  rcases hγ with hγ | hγ
  · exact ⟨1, one_pow 2, fun v core_arithmetic_eq_lem_15176 => by rw [one_mul]; exact core γ hγ v core_arithmetic_eq_lem_15176⟩
  · refine ⟨-1, by norm_num, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have hneg : TensorLiouvilleNs68 (4 * L₀ ^ 2) (matrixDef_358 γ).1 1 := fun i j => by
      have h := dvd_neg.mpr (hγ i j)
      convert h using 1
      simp only [matrixDef_358, Matrix.sub_apply, Matrix.neg_apply]
      ring
    have h := core (matrixDef_358 γ) hneg v core_arithmetic_eq_lem_15176
    rw [matrix_linear_eq_lem_2598, matrix_eq_lem_2786] at h
    rw [h, Matrix.neg_mul, smul_neg, neg_one_mul, neg_smul]

end MatrixLinearNs2372.MatrixLinearNs1428
