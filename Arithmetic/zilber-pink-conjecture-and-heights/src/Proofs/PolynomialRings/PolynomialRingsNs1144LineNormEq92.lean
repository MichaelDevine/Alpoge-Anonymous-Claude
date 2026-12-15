import Proofs.CoreArithmetic.CoreArithmeticNs1006CoreArithmeticEq
set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.PolynomialRingsNs1144
open Matrix Complex MvPolynomial MatrixLinearNs2372 CoreArithmeticNs192.CoreArithmeticNs1006

variable {g : ℕ} {W : Set (ArtinGaloisNs1088 g)} {Δ : Subgroup (IsMultiplicativeSpectrumPoint g)}

section WittSubspaceWeightsNs4

variable {M : ℕ}

lemma norm_eq_lem_92 (c : ℂ) : NormStruct26 W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma matrix_linear_eq_lem_4488 (k : ℕ) : NormStruct26 W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma matrix_linear_eq_lem_13688 {k : ℕ} {u v : ArtinGaloisNs1088 g → ℂ} (hu : NormStruct26 W Δ M k u) (core_arithmetic_eq_lem_15176 : NormStruct26 W Δ M k v) :
    NormStruct26 W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := core_arithmetic_eq_lem_15176.bdd
  refine ⟨hu.artin_galois_prop_lem_1672.add core_arithmetic_eq_lem_15176.artin_galois_prop_lem_1672, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, core_arithmetic_eq_lem_15176.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k + C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ k := by ring

lemma matrix_linear_eq_lem_784 {a b : ℕ} {u v : ArtinGaloisNs1088 g → ℂ} (hu : NormStruct26 W Δ M a u) (core_arithmetic_eq_lem_15176 : NormStruct26 W Δ M b v) :
    NormStruct26 W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := core_arithmetic_eq_lem_15176.bdd
  refine ⟨hu.artin_galois_prop_lem_1672.mul core_arithmetic_eq_lem_15176.artin_galois_prop_lem_1672, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, core_arithmetic_eq_lem_15176.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ a) * (C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ^ (a + b) := by ring

end WittSubspaceWeightsNs4

section Line

variable {κ : Type}

def poly_eq_lem_2 (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (τ : ArtinGaloisNs1088 g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma matrix_linear_eq_of_mvpoly_poly_lem_430 (b : κ → ℕ) (u : κ → ArtinGaloisNs1088 g → ℂ) (τ : ArtinGaloisNs1088 g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (poly_eq_lem_2 b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [poly_eq_lem_2]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [poly_eq_lem_2, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma coeff_eq_of_mvpoly_poly_lem_264 {M : ℕ} {b : κ → ℕ} {u : κ → ArtinGaloisNs1088 g → ℂ}
    (hu : ∀ i, NormStruct26 W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    NormStruct26 W Δ M k fun τ => (poly_eq_lem_2 b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (poly_eq_lem_2 b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [poly_eq_lem_2]
      rw [h]
      exact norm_eq_lem_92 a
    · have h : (fun τ => (poly_eq_lem_2 b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [poly_eq_lem_2]
      rw [h]
      exact matrix_linear_eq_lem_4488 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact matrix_linear_eq_lem_13688 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (poly_eq_lem_2 b u τ (p * X i)).coeff k =
        if b i ≤ k then (poly_eq_lem_2 b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : poly_eq_lem_2 b u τ (p * X i) =
          poly_eq_lem_2 b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [poly_eq_lem_2, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := matrix_linear_eq_lem_784 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact matrix_linear_eq_lem_4488 k

end Line

end CoreArithmeticNs192.PolynomialRingsNs1144
