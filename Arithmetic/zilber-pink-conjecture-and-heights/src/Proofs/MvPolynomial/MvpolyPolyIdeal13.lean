import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422

open UpperHalfPlane ModularForm

noncomputable section

abbrev aux_sym_4014 : Type := algebraicClosure ℚ ℂ

def aux_sym_8934 (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def complexDef_349 (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = aux_sym_8934 τ ∧ y = aux_sym_8934 τ'

def complexDef_637 (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = aux_sym_8934 τ

def auxDef_12854 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then complexDef_637 (x i) else ∃ N : ℕ, complexDef_349 N (x i) (x k)

def aux_sym_2823 {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def mvpolyIdealComplexDef_50 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def mvpolyIdealAlgHomDef_7 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), complexDef_637 c → ∃ x ∈ aux_sym_2823 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ aux_sym_2823 p, ¬ complexDef_349 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def AuxNs6434 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → mvpolyIdealAlgHomDef_7 p →
        {x | x ∈ mvpolyIdealComplexDef_50 p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ auxDef_12854 x i k ∧ auxDef_12854 x i' k'}.Finite

def mvpolyIdealComplexDef_49 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ mvpolyIdealComplexDef_50 p ∧ ∀ i : Fin n, complexDef_637 (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ mvpolyIdealComplexDef_50 p, ∃ y ∈ mvpolyIdealComplexDef_50 p, x i ≠ y i) → (∃ x ∈ mvpolyIdealComplexDef_50 p, ∃ y ∈ mvpolyIdealComplexDef_50 p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ mvpolyIdealComplexDef_50 p, complexDef_349 N (x i) (x k)

theorem aux_eq_lem_13464 (τ : ℍ) : aux_sym_8934 τ * discriminant τ = E₄ τ ^ 3 := by
  unfold aux_sym_8934
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem aux_lem_25061 : complexDef_637 (aux_sym_8934 UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem aux_lem_22186 (τ : ℍ) : complexDef_349 1 (aux_sym_8934 τ) (aux_sym_8934 τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem of_complex_lem_649 (x y : ℂ) : ¬ complexDef_349 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem mvpoly_ideal_eq_of_complex_lem (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        mvpolyIdealAlgHomDef_7 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ aux_sym_2823 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end aux_sym_1422
