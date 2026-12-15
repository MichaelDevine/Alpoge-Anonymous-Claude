import Proofs.ArtinGalois.ArtinGaloisNs312ArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm.MatrixLinearNs1806
open CoreArithmeticNs3662 CoreArithmeticNs2478 ArtinGaloisNs312
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem artin_galois_eq_lem_5718 (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_274
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem polynomial_rings_eq_lem_6240 (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (h_mem_hyp_384 : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (core_arithmetic_eq_lem_15176 : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (matrix_linear_eq_of_mvpoly_poly_lem_274 D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [artin_galois_eq_lem_5718]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, core_arithmetic_eq_lem_15176]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact h_mem_hyp_384 p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [MatrixLinearNs232 ℂ K] (L : LinearRecurrenceNs64)
include L

theorem mvpoly_poly_le_lem_280 (hP : IsMatrixLinearEqPred566) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, mvpolyPolyDef_1002 ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : mvpolyPolyDef_1002 ℂ (MvPolynomial.aeval z (matrix_linear_eq_of_mvpoly_poly_lem_274 D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨PolynomialRingsNs1206, h_le_hyp_8754, h_step_hyp_42978, h0⟩ := (hPl.le (z 0) (mvpolyPolyDef_1002 ℂ (z 0))).mp le_rfl
  obtain ⟨CoreArithmeticNs3744, h_le_hyp_1326, h_step_hyp_33408, h1⟩ := (hPl.le (z 1) (mvpolyPolyDef_1002 ℂ (z 1))).mp le_rfl
  let E : SchemesCurvesNs8 ℂ K := (D : ℤ) • PolynomialRingsNs1206 + (D : ℤ) • CoreArithmeticNs3744
  have h_step_hyp_12922 : ∀ P, E P = (D : ℤ) * PolynomialRingsNs1206 P + (D : ℤ) * CoreArithmeticNs3744 P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ PolynomialRingsNs1206 P := by simpa using Finsupp.le_def.mp h_le_hyp_8754 P
    have a1 : 0 ≤ CoreArithmeticNs3744 P := by simpa using Finsupp.le_def.mp h_le_hyp_1326 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [h_step_hyp_12922]; positivity
  · rw [artin_galois_eq_lem_9260]
    have matrix_linear_eq_lem_4104 : PolynomialRingsNs1206.deg_ne_lem ≤ n := by have := hz 0; omega
    have mvpoly_poly_eq_lem_1986 : CoreArithmeticNs3744.deg_ne_lem ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [artin_galois_eq_lem_5718]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, matrix_linear_eq_zero_lem_508⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 matrix_linear_eq_zero_lem_508
    rw [L.val_fld_2362 ℂ K]; intro P
    have matrixLinearDef_936 := abs_eq_lem_1306 L ((L.val_fld_2362 ℂ K PolynomialRingsNs1206 _).mp h0 P) m.1
    have g1 := abs_eq_lem_1306 L ((L.val_fld_2362 ℂ K CoreArithmeticNs3744 _).mp h1 P) m.2
    apply sum_mem_lem_1812 L (matrix_linear_le_lem_176 L matrixLinearDef_936 g1)
    have a0 : 0 ≤ PolynomialRingsNs1206 P := by simpa using Finsupp.le_def.mp h_le_hyp_8754 P
    have a1 : 0 ≤ CoreArithmeticNs3744 P := by simpa using Finsupp.le_def.mp h_le_hyp_1326 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [h_step_hyp_12922]; nlinarith

end Arithmetic2.EffectiveForm.MatrixLinearNs1806
