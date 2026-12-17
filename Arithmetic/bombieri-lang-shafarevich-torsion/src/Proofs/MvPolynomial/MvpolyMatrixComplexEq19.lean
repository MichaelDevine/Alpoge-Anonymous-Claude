module
public import Proofs.MvPolynomial.MvpolyMatrixComplex33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix MvPolynomial AuxNs6654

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

private lemma aux_lem_27748 (hV : matrixComplexDef_55) {k : ℕ → ℕ}
    {m : ℕ → ℕ → ℕ → ℕ} (hk : mvpolyMatrixComplexDef_53 k) (hm : mvpolyMatrixComplexDef_38 m)
    {g M : ℕ} (hM : 0 < M) (hmM : m g 2 (k g) ∣ M) : matrixComplexDef_150 g M := by
  intro τ τ' hτ hτ' h_step_1732 z
  have h_step_26491 := (hk g).2
  have h_step_39047 := (hm g 2 (k g) two_pos (dvd_refl 2) (hk g).1).2
  obtain ⟨c, rfl⟩ := hmM
  have hc : 0 < c := Nat.pos_of_mul_pos_left hM
  have hy := hV g 2 τ z two_pos (dvd_refl 2) hτ
  obtain ⟨z', κ, hz'⟩ := h_step_26491 τ' hτ' (matrixComplexDef_77 2 τ z) hy fun G hG h_step_17180 => by
    refine h_step_39047 τ G hτ hG (fun p q => ?_) z
    rw [of_matrix_complex_lem_76 τ hc p q]
    obtain ⟨μ, hμ, heq⟩ := h_step_1732 (fun j => (c : ℤ) * p j) (fun j => (c : ℤ) * q j)
    have h0 := h_step_17180 (aux_sym_728 τ' (m g 2 (k g) * c) (fun j => (c : ℤ) * p j)
      fun j => (c : ℤ) * q j)
    rw [heq, eval_eq_lem_43 hG] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hμ)
  have hκ : κ ≠ 0 := by
    rintro rfl
    exact hy (by simpa using hz')
  exact ⟨z', κ⁻¹, inv_ne_zero hκ, by rw [hz', smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

private lemma aux_lem_31181 (hB : matrixComplexDef_192)
    (h_step_51950 : matrixComplexDef_5) (hInj : matrixComplexDef_188)
    (aux_sym_5952 : matrixComplexDef_101) {g M : ℕ} (h_step_24441 : matrixComplexDef_150 g M)
    (hM : 0 < M) (h2 : 2 ∣ M) : matrixComplexDef_116 g M := by
  intro τ τ' hτ hτ' h_step_1732
  have h_step_30331 := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 h_step_1732
  obtain ⟨R, b, hF'⟩ := h_step_51950 g τ τ' hτ hτ' (h_step_24441 τ τ' hτ hτ' h_step_30331)
  have aux_sym_9320 : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ aux_sym_728 τ M p q + b =
      aux_sym_728 τ' M p q + ((2 : ℕ) : ℂ) • aux_sym_8733 τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (aux_sym_728 τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := h_step_30331 p q
    rw [Nat.cast_ofNat]
    refine hInj g τ' _ _ hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact aux_sym_5952 g M τ τ' R b hM h2 hτ hτ' hF' aux_sym_9320

theorem aux_lem_23586 : auxDef_2589 := by
  intro hB hV h_step_51950 hInj aux_sym_5952 hC k m K hk hm hK g M hM h_step_15217 hKM τ₁ τ₂ h₁ h₂ h_step_1732 z
  have h_step_50112 : 2 ∣ M := dvd_trans (dvd_mul_right 2 _) h_step_15217
  have hmM : m g 2 (k g) ∣ M := dvd_trans (dvd_mul_left _ 2) h_step_15217
  have h_step_21196 := aux_lem_31181 hB h_step_51950 hInj aux_sym_5952
    (aux_lem_27748 hV hk hm hM hmM) hM h_step_50112
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_step_21196 τ₁ τ₂ h₁ h₂ h_step_1732
  obtain ⟨ε, h_step_9407, h_step_20134⟩ := (hK g 2 le_rfl).2 M hM hKM h_step_50112 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_20134 τ₁ h₁
  obtain ⟨κ, hκ, h_step_19575⟩ := h_step_1732
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_step_44515, aux_sym_8036⟩ := hC g M τ₁ c hM h_step_50112 h₁
    have e₁ := congrFun h_step_19575 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixComplexDef_138, Pi.smul_apply, smul_eq_mul] at e₁ aux_sym_8036
    rw [h_step_9407 c c' h_step_44515]
    apply mul_right_cancel₀ aux_sym_8036
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end aux_sym_5167.aux_sym_6953
