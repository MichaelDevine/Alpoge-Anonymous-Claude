import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation4
import Proofs.MvPolynomial.MvpolyCoeffList

noncomputable section
namespace aux_sym_5167.AuxNs4750
open NumberField MvPolynomial IntermediateField Module AuxNs5932 IsDedekindDomain

def auxDef_11957 (G : MvPolynomial (Fin 2) aux_sym_4014) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra aux_sym_4014 Ω) (x y : Ω),
    Transcendental aux_sym_4014 x ∧ aux_sym_4014⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ AuxNs3968 Ω g ∧
      {v : aux_sym_9762 Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def AuxNs1421 : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* aux_sym_4014) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → auxDef_11957 (map i G) g n →
    2 < 2 * g + n → (∀ m, aux_sym_4157.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      aux_sym_4157.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def mvpolyEvalDef_17 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), AuxNs302 f δ H →
  auxDef_11957 (map (Int.castRingHom aux_sym_4014) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ aux_decl_193 δ H

end aux_sym_5167.AuxNs4750
