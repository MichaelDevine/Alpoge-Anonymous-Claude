module
public import Proofs.PolynomialRings.CoreArithmeticNs3868PolynomialRingsExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix MvPolynomial CoreArithmeticNs3868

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

private lemma polynomial_rings_prop_lem_1682 (hV : IsMatrixNeZeroPred4) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k) (hm : IsMvpolyPolyMatrixEqZeroPred6 m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : IsMatrixExistsPred198 g M := by
  intro τ τ' hτ hτ' h_step_hyp_2004 z
  have h_eq_hyp_4572 := (hk g).2
  have h_cont_eq_hyp := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_eq_hyp_4572 τ' hτ' (matrixMatrixDef_128 2 τ z) hy fun G hG h_mem_hyp_1406 => by
    refine h_cont_eq_hyp τ G hτ hG (fun p q => ?_) z
    rw [polynomial_rings_eq_of_matrix_lem_108 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := h_step_hyp_2004 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_mem_hyp_1406 (polynomialRingsDef_88 τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, mvpoly_poly_eq_lem_864 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma polynomial_rings_prop_lem_1884 (hB : IsMatrixLtPred48)
    (h_step_hyp_58680 : IsMatrixExistsPred10) (hInj : IsMatrixExistsPred238)
    (matrix_eq_zero_lem_168 : IsMatrixExistsPred118) {g M : ℕ} (h_step_hyp_27640 : IsMatrixExistsPred198 g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : IsMatrixExistsPred134 g M := by
  intro τ τ' hτ hτ' h_step_hyp_2004
  have h_exists_hyp_262 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_hyp_2004
  obtain ⟨R, b, hF'⟩ := h_step_hyp_58680 g τ τ' hτ hτ' (h_step_hyp_27640 τ τ' hτ hτ' h_exists_hyp_262)
  have val_fld_5684 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ polynomialRingsDef_88 τ M p q + b =
      polynomialRingsDef_88 τ' M p q + ((2 : ℕ) : ℂ) • matrixMatrixDef_236 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (polynomialRingsDef_88 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_exists_hyp_262 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact matrix_eq_zero_lem_168 g M τ τ' R b hM h2 hτ hτ' hF' val_fld_5684

theorem polynomial_rings_dvd_lem_42 : IsPolynomialRingsLtPred28 := by
  intro hB hV h_step_hyp_58680 hInj matrix_eq_zero_lem_168 hC k m K hk hm hK g M hM h_le_hyp_4158 hKM τ₁ τ₂ h₁ h₂ h_step_hyp_2004 z
  have h_ne_hyp_404 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) h_le_hyp_4158
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) h_le_hyp_4158
  have h_mem_hyp_1704 := polynomial_rings_prop_lem_1884 hB h_step_hyp_58680 hInj matrix_eq_zero_lem_168
    (polynomial_rings_prop_lem_1682 hV hk hm hM hmM) hM h_ne_hyp_404
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_mem_hyp_1704 τ₁ τ₂ h₁ h₂ h_step_hyp_2004
  obtain ⟨ε, h_step_hyp_10716, h_step_hyp_22758⟩ := (hK g 2 le_rfl).2 M hM hKM h_ne_hyp_404 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_hyp_22758 τ₁ h₁
  obtain ⟨κ, hκ, h_step_hyp_22132⟩ := h_step_hyp_2004
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_step_hyp_50286, coeff_ne_zero_of_val_lem⟩ := hC g M τ₁ c hM h_ne_hyp_404 h₁
    have e₁ := congrFun h_step_hyp_22132 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixDef_668, Pi.smul_apply, smul_eq_mul] at e₁ coeff_ne_zero_of_val_lem
    rw [h_step_hyp_10716 c c' h_step_hyp_50286]
    apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [matrixMatrixDef_128, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end Arithmetic2.AbelianHeights
