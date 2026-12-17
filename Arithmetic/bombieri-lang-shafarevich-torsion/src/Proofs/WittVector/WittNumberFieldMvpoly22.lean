module
public import Proofs.WittVector.WittNumberFieldMvpoly21

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs477
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349

def primeProdDef_3 : Prop :=
  ∀ q s l m κ d r k : ℕ, wittMvpolyPrimeDef_10 q s l m κ → 1 ≤ d → 3 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → aux_decl_644 d q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ L : AuxNs3964 p (aux_sym_1256.aux_sym_7932 p) d q, ∀ τ : AuxNs4792 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ e : Fin d → ℕ, aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (∏ i, X (AuxNs4792.aux_sym_1845, i) ^ e i) ∈
        wittMvpolySubmoduleDef_25 p (aux_sym_1256.aux_sym_7932 p) d r m k (L.aux_decl_31 r (auxDef_2895 q m)) τ (auxDef_13068 d q r s l m κ τ)
          (auxDef_4798 d q s l m κ) (d + 1)


def mvpolyPolyAevalDef_5 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) : Polynomial R := aeval ![1, Polynomial.X] G

def AuxNs5376 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (q : ℕ) (G : MvPolynomial (Fin 2) (WittVector p (aux_sym_1256.aux_sym_7932 p))), 1 ≤ q →
    G.IsHomogeneous q → IsUnit (auxDef_426 G 0 1) →
    ∀ (h_step_54303 : WittVector p (aux_sym_1256.aux_sym_7932 p)) (u w : Polynomial (WittVector p (aux_sym_1256.aux_sym_7932 p))), IsUnit h_step_54303 →
      u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303 →
      ∃ θ : Fin q → WittVector p (aux_sym_1256.aux_sym_7932 p), Function.Injective (fun v => (θ v).coeff 0) ∧
        G = C (auxDef_426 G 0 1) * ∏ v, (X 1 - C (θ v) * X 0)

section Field
variable {F : Type} [Field F] [NumberField F]

structure MvpolyCoeffEvalStruct (d q r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (h o A N : ℝ)
    (z : AuxNs4792 r → 𝓞 F) : Prop where
  rel : ∀ i, eval z (aux_sym_282 (𝓞 F) r K' G s₀ n₀ M i) = 0
  aux_sym_5556 : G.IsHomogeneous q
  coeff : ∀ i, aux_sym_2211 (G.coeff i) ≤ o
  aux_sym_8326 : ∃ (h_step_54303 : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ = auxDef_426 G 0 1 * h_step_54303 ∧
    u * mvpolyPolyAevalDef_5 G + w * Polynomial.derivative (mvpolyPolyAevalDef_5 G) = Polynomial.C h_step_54303
  ne : s₀ ≠ 0 ∧ n₀ ≠ 0 ∧ M ≠ 0 ∧ Δ ≠ 0 ∧ z AuxNs4792.aux_sym_1845 ≠ 0
  const : r * aux_sym_17 s₀ ≤ o ∧ aux_sym_17 n₀ ≤ o ∧ aux_sym_17 M ≤ o ∧ aux_sym_2211 Δ ≤ o
  small : 0 ≤ o ∧ o ≤ h
  point : aux_sym_2211 (z AuxNs4792.aux_sym_1845) ≤ h + o ∧ aux_sym_2211 (z AuxNs4792.aux_decl_84) ≤ h + o
  norm_a : d * (h - o) ≤ aux_sym_17 (Algebra.norm ℤ (z AuxNs4792.aux_sym_1845))
  mean : 0 ≤ A ∧ A ≤ q * h + o
  beta : aux_sym_2211 (z AuxNs4792.beta) ≤ (q * h - A + o) / r
  core : aux_sym_2211 (z AuxNs4792.aux_sym_216) ≤ A + o
  lead : d * (K' * (h - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤ aux_sym_17 (Algebra.norm ℤ (z AuxNs4792.lead))
  all : ∀ x, aux_sym_2211 (z x) ≤ (2 * K' + 9 * d * q) * h

end Field

def numberFieldFinrankDef_95 (cF : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d q r K' : ℕ), Module.finrank ℚ F = d → 3 ≤ q → 2 ≤ r →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, 0 ≤ B → (∀ i, aux_sym_2211 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → auxDef_426 G a b ≠ 0 →
      cF d q r * (aux_sym_7133 F + B) ≤ aux_sym_4157.ht ((a : F) / b) →
      ∃ (h : ℝ) (G' : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ : 𝓞 F) (A : ℝ) (z : AuxNs4792 r → 𝓞 F),
        aux_sym_4157.ht ((a : F) / b) ≤ h ∧
        MvpolyCoeffEvalStruct d q r K' G' s₀ n₀ M Δ h (cF d q r * (aux_sym_7133 F + B)) A (mvpolyFinrankIdealDef_2 q G a b) z

end aux_sym_5167.AuxNs477
