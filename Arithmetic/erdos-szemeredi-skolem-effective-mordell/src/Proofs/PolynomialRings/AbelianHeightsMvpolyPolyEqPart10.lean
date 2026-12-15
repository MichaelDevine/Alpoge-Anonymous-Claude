module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial

private lemma mvpoly_poly_eq_lem_864 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private lemma polynomial_rings_eq_of_matrix_lem_100 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    matrixMatrixDef_236 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • matrixMatrixDef_236 τ p q := by
  unfold matrixMatrixDef_236
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma polynomial_rings_eq_of_matrix_lem_108 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    polynomialRingsDef_88 τ m p q =
      polynomialRingsDef_88 τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold polynomialRingsDef_88
  rw [polynomial_rings_eq_of_matrix_lem_100, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem polynomial_rings_eq_lem_6508 : IsPolynomialRingsEqPred354 := by
  intro hD hV hC g
  obtain ⟨k, hk, h_eq_hyp_4572⟩ := hC g
  obtain ⟨m, hm, h_cont_eq_hyp⟩ := hD g 2 k two_pos (dvd_refl 2) hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' h_step_hyp_2004 z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_eq_hyp_4572 τ' hτ' (matrixMatrixDef_128 2 τ z) hy fun G hG h_mem_hyp_1406 => by
    refine h_cont_eq_hyp τ G hτ hG (fun p q => ?_) z
    rw [polynomial_rings_eq_of_matrix_lem_108 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := h_step_hyp_2004 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_mem_hyp_1406 (polynomialRingsDef_88 τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, mvpoly_poly_eq_lem_864 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end Arithmetic2.AbelianHeights
