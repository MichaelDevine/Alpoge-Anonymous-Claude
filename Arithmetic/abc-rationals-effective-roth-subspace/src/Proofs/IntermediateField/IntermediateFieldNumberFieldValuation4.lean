import Proofs.NumberField.NumberFieldFinrankIdeal23

noncomputable section
namespace aux_sym_5167.AuxNs5932
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev aux_sym_4014 := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra aux_sym_4014 Ω]

def aux_sym_9762 := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : aux_sym_4014, a ≠ 0 → v (algebraMap aux_sym_4014 Ω a) = 1}

def AuxNs3968 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : aux_sym_9762 Ω →₀ ℤ, N ≤ D.degree →
  (finrank aux_sym_4014 (Submodule.span aux_sym_4014 {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def auxDef_9401 (G : MvPolynomial (Fin 2) aux_sym_4014) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_4014 Ω) (x y : Ω) (g : ℕ),
    Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ AuxNs3968 Ω g

def AuxNs2861 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → auxDef_9401 (map i G) → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, aux_sym_4157.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end aux_sym_5167.AuxNs5932
