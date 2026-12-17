module
public import Proofs.MvPolynomial.MvpolyMatrixComplex52

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial

private lemma eval_eq_lem_43 {σ : Type*} {G : MvPolynomial σ ℂ} {k : ℕ}
    (hG : G.IsHomogeneous k) (κ : ℂ) (v : σ → ℂ) :
    eval (κ • v) G = κ ^ k * eval v G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i ∈ d.support, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private lemma complex_of_matrix_lem_48 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : ℕ)
    (p q : Fin g → ℤ) :
    aux_sym_8733 τ (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) =
      (c : ℂ) • aux_sym_8733 τ p q := by
  unfold aux_sym_8733
  have hp : (fun j => (((c : ℤ) * p j : ℤ) : ℂ)) = (c : ℂ) • fun j => (p j : ℂ) := by
    funext j; simp
  have hq : (fun j => (((c : ℤ) * q j : ℤ) : ℂ)) = (c : ℂ) • fun j => (q j : ℂ) := by
    funext j; simp
  rw [hp, hq, Matrix.mulVec_smul, smul_add]

private lemma of_matrix_complex_lem_76 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) {m c : ℕ}
    (hc : 0 < c) (p q : Fin g → ℤ) :
    aux_sym_728 τ m p q =
      aux_sym_728 τ (m * c) (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j) := by
  unfold aux_sym_728
  rw [complex_of_matrix_lem_48, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp

theorem aux_lem_29129 : auxDef_3477 := by
  intro hD hV hC g
  obtain ⟨k, hk, h_step_26491⟩ := hC g
  obtain ⟨m, hm, h_step_39047⟩ := hD g 2 k two_pos (dvd_refl 2) hk
  refine ⟨m, hm, fun M hM hmM τ τ' hτ hτ' h_step_1732 z => ?_⟩
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_step_26491 τ' hτ' (matrixComplexDef_77 2 τ z) hy fun G hG h_step_17180 => by
    refine h_step_39047 τ G hτ hG (fun p q => ?_) z
    rw [of_matrix_complex_lem_76 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := h_step_1732 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_step_17180 (aux_sym_728 τ' (m * c) (fun j => (c : ℤ) * p j) fun j => (c : ℤ) * q j)
    rw [heq, eval_eq_lem_43 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

end aux_sym_5167.aux_sym_6953
