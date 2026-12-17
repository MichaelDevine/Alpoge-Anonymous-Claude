import Proofs.Matrix.MatrixSubgroupSubmonoidEq
set_option autoImplicit false
noncomputable section
namespace AuxNs383.aux_sym_5238
open Matrix Complex MvPolynomial aux_sym_9078 AuxNs383.aux_sym_2533

variable {g : ℕ} {W : Set (aux_sym_3628 g)} {Δ : Subgroup (aux_sym_5458 g)}

section AuxNs5246

variable {M : ℕ}

lemma of_complex_lem_171 (c : ℂ) : SubgroupComplexNormStruct W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma aux_lem_10712 (k : ℕ) : SubgroupComplexNormStruct W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma of_complex_lem_941 {k : ℕ} {u v : aux_sym_3628 g → ℂ} (hu : SubgroupComplexNormStruct W Δ M k u) (aux_sym_6589 : SubgroupComplexNormStruct W Δ M k v) :
    SubgroupComplexNormStruct W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := aux_sym_6589.bdd
  refine ⟨hu.aux_sym_5811.add aux_sym_6589.aux_sym_5811, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, aux_sym_6589.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖aux_sym_9136 M τ‖ ^ k + C₂ * ‖aux_sym_9136 M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖aux_sym_9136 M τ‖ ^ k := by ring

lemma of_complex_lem_45 {a b : ℕ} {u v : aux_sym_3628 g → ℂ} (hu : SubgroupComplexNormStruct W Δ M a u) (aux_sym_6589 : SubgroupComplexNormStruct W Δ M b v) :
    SubgroupComplexNormStruct W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := aux_sym_6589.bdd
  refine ⟨hu.aux_sym_5811.mul aux_sym_6589.aux_sym_5811, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, aux_sym_6589.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖aux_sym_9136 M τ‖ ^ a) * (C₂ * ‖aux_sym_9136 M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖aux_sym_9136 M τ‖ ^ (a + b) := by ring

end AuxNs5246

section Line

variable {κ : Type}

def aux_sym_215 (b : κ → ℕ) (u : κ → aux_sym_3628 g → ℂ) (τ : aux_sym_3628 g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma eval_eq_of_mvpoly_complex_lem_22 (b : κ → ℕ) (u : κ → aux_sym_3628 g → ℂ) (τ : aux_sym_3628 g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (aux_sym_215 b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aux_sym_215]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [aux_sym_215, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma coeff_of_mvpoly_complex_lem {M : ℕ} {b : κ → ℕ} {u : κ → aux_sym_3628 g → ℂ}
    (hu : ∀ i, SubgroupComplexNormStruct W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    SubgroupComplexNormStruct W Δ M k fun τ => (aux_sym_215 b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (aux_sym_215 b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [aux_sym_215]
      rw [h]
      exact of_complex_lem_171 a
    · have h : (fun τ => (aux_sym_215 b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [aux_sym_215]
      rw [h]
      exact aux_lem_10712 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact of_complex_lem_941 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (aux_sym_215 b u τ (p * X i)).coeff k =
        if b i ≤ k then (aux_sym_215 b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : aux_sym_215 b u τ (p * X i) =
          aux_sym_215 b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [aux_sym_215, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := of_complex_lem_45 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact aux_lem_10712 k

end Line

end AuxNs383.aux_sym_5238
