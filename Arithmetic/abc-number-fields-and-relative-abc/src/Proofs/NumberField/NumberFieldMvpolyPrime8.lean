import Proofs.NumberField.NumberFieldMvpolyFinrank129
import Proofs.NumberField.NumberFieldMvpolyCard12

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

def auxDef_8719 (r : ℕ) : AuxNs477.AuxNs4792 r → auxDef_13814 r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def auxDef_11101 (r : ℕ) : ℕ → auxDef_13814 r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def auxDef_10827 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => auxDef_11499 s l m
  | _ + 1 => auxDef_4798 1 q s l m κ 1

def auxDef_4955 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def primeCoeffDef_5 : Prop :=
  ∀ q s l m κ r k : ℕ, wittMvpolyPrimeDef_10 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      aux_decl_644 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : AuxNs265 p) (θ : Fin q → AuxNs265 p) (s₀ n₀ M : AuxNs265 p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : auxDef_13814 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, aux_sym_2528 p (fun _ : auxDef_13814 r => m + 1) (aux_sym_1256.aux_sym_7932 p) (X (.inl 0) ^ E) ∈
        wittMvpolySubmoduleDef_24 p (m + 1) k (mvpolyDef_215 r (auxDef_2895 q m) (auxDef_4955 g₀ θ) s₀ n₀ M) (auxDef_11101 r)
          (auxDef_10827 q s l m κ) τ (auxDef_13068 1 q r s l m κ (τ ∘ auxDef_8719 r)) 2

end aux_sym_5167.aux_sym_10058.AuxNs781
