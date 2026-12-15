import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360

open UpperHalfPlane ModularForm

noncomputable section

abbrev AlgebraicNumbers : Type := algebraicClosure ℚ ℂ

def discrDef_12 (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def IsPolynomialRingsExistsPred266 (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = discrDef_12 τ ∧ y = discrDef_12 τ'

def IsCM (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = discrDef_12 τ

def IsMvpolyPolyIdealExistsPred180 {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCM (x i) else ∃ N : ℕ, IsPolynomialRingsExistsPred266 N (x i) (x k)

def IsMvpolyPolyIdealEqZeroPred6 {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def mvpolyPolyDef_1024 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def IsMvpolyPolyPropPred74 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), IsCM c → ∃ x ∈ IsMvpolyPolyIdealEqZeroPred6 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ IsMvpolyPolyIdealEqZeroPred6 p, ¬ IsPolynomialRingsExistsPred266 N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def ZilberPinkHolds : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → IsMvpolyPolyPropPred74 p →
        {x | x ∈ mvpolyPolyDef_1024 p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ IsMvpolyPolyIdealExistsPred180 x i k ∧ IsMvpolyPolyIdealExistsPred180 x i' k'}.Finite

def IsMvpolyPolyIdealExistsPred144 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ mvpolyPolyDef_1024 p ∧ ∀ i : Fin n, IsCM (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ mvpolyPolyDef_1024 p, ∃ y ∈ mvpolyPolyDef_1024 p, x i ≠ y i) → (∃ x ∈ mvpolyPolyDef_1024 p, ∃ y ∈ mvpolyPolyDef_1024 p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ mvpolyPolyDef_1024 p, IsPolynomialRingsExistsPred266 N (x i) (x k)

theorem discr_eq_lem_78 (τ : ℍ) : discrDef_12 τ * discriminant τ = E₄ τ ^ 3 := by
  unfold discrDef_12
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem polynomial_rings_eq_lem_5590 : IsCM (discrDef_12 UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem polynomial_rings_eq_lem_4932 (τ : ℍ) : IsPolynomialRingsExistsPred266 1 (discrDef_12 τ) (discrDef_12 τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem polynomial_rings_eq_lem_5200 (x y : ℂ) : ¬ IsPolynomialRingsExistsPred266 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem mvpoly_poly_ideal_eq_lem_102 (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        IsMvpolyPolyPropPred74 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ IsMvpolyPolyIdealEqZeroPred6 (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end PolynomialRingsNs360
