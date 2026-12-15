import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs790LogLe944
set_option autoImplicit false

namespace MatrixLinearNs790
open Matrix

private lemma core_arithmetic_eq_of_matrix_lem_436 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    artinGaloisDef_26 E (artinGaloisDef_98 a) (artinGaloisDef_98 b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [artinGaloisDef_26, artinGaloisDef_98, dotProduct, mulVec, Matrix.map_apply]

private lemma core_arithmetic_prop_of_matrix_lem_70 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (matrix_linear_exists_lem 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← core_arithmetic_eq_of_matrix_lem_436]
  have h1 : matrix_linear_exists_lem 2 a = (1 / 2 : ℝ) • artinGaloisDef_98 a := by
    ext i; simp [matrix_linear_exists_lem, artinGaloisDef_98]; ring
  have h2 : artinGaloisDef_98 (2 • b') = (2 : ℝ) • artinGaloisDef_98 b' := by
    ext i; simp [artinGaloisDef_98]
  rw [h1, h2]
  simp only [artinGaloisDef_26, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem core_arithmetic_eq_lem_11908 : CombinatoricsGraphNs6 → ArtinGaloisNs674 → PolynomialRingsNs1868 → PolynomialRingsNs2338 → SubmoduleMatrixCardStruct16 := by
  intro hA1 val_fld_1540 val_fld_4990 val_fld_3622 ι _ _ R₀ hR hκ
  obtain ⟨c, mvpoly_poly_eq_lem_1986, hc⟩ := core_arithmetic_exists_lem_922 (Fintype.card ι) R₀ hR hκ
  refine ⟨c, CoreArithmeticNs1418.up mvpoly_poly_eq_lem_1986, ?_⟩
  clear mvpoly_poly_eq_lem_1986 hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' h_ne_zero_hyp_354 h_ne_zero_hyp_1294 hω h_step_hyp_2520 h_step_hyp_49662 hW
  have witt_subspace_prop_lem_538 : artinGaloisDef_98 ω ≠ 0 := by
    intro h
    apply h_step_hyp_2520
    funext i
    simpa [artinGaloisDef_98] using congrFun h i
  have hs : 0 < matrixNormSumDef E J (artinGaloisDef_98 ω) := hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.pos _ witt_subspace_prop_lem_538
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (matrixNormSumDef E J (artinGaloisDef_98 ω)) hdom.nonneg hs
  have h_lin_indep_not_hyp : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * SchemesCurvesNs116 E (y i) θ x = 0 := by
    intro y hy
    exact val_fld_4990 ι E J _ (fun i => SchemesCurvesNs116 E (y i) θ) L N' ω W hN' h_ne_zero_hyp_354
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.artin_galois_prop_lem_1672) hW
      (val_fld_1540 ι E J θ k η L N' M ω y hθ hdom hN' h_ne_zero_hyp_354 hω h_step_hyp_2520 h_step_hyp_49662 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, prop_fld_1244, hδr, hδ⟩ :=
    val_fld_3622 ι E θ L W _ hθ.matrix_linear_eq_of_mvpoly_poly_lem_274.mvpolyPolySumDef_28 ⟨matrix_linear_exists_lem 2 a, core_arithmetic_prop_of_matrix_lem_70 E L h_ne_zero_hyp_1294 a, ha⟩ h_lin_indep_not_hyp
  refine ⟨δ, prop_fld_1244, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end MatrixLinearNs790

