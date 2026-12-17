import Proofs.Measure.MeasureFinrankFilter
import Proofs.MvPolynomial.MvpolyZmodPrime3
import Proofs.Measure.MeasureZmodPrimeDefs12

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_5792
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

def zmodPrimeDef_19 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : AuxStruct286) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
    (E : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    AuxNs4096.AuxNs124 ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.zmodEvalDef s ζ E σ ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) → x'.AuxNs366 (AuxNs4792.AuxNs149 k) →
      AuxNs4096.AuxNs5507.aux_decl_877 x + AuxNs4096.AuxNs5507.aux_decl_877 x' ≤ k →
      |AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y x) (G.aux_sym_7206 s ζ E σ y x') - G.zmodEvalDef s ζ E σ * aux_sym_8177 p dep (s.N * σ) y x x'| ≤
        1 / k * G.zmodEvalDef s ζ E σ

def measureDef_12 : Prop := G.ZmodPrimeNnrealStruct → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → finrankEvalDef dep C 1 → ε ≤ 1 → 100 * ((aux_sym_5 dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : AuxNs4096.AuxNs5507.aux_sym_5591, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.AuxNs149 (AuxNs4096.AuxNs5507.aux_sym_10603 dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (AuxNs4096.AuxNs5507.auxDef_11378 (AuxNs4096.aux_sym_9450.aux_sym_384 dep) P.N)) →
  zmodPrimeDef_19 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def auxDef_987 : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ aux_sym_10846 b ∧ aux_sym_10846 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < auxDef_11389 b k ∧ auxDef_11389 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * auxDef_11389 b k ≤ 1 ∧
    aux_sym_10846 b * k * auxDef_11389 b k ≤ 1 / k

def auxDef_9982 : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ logSqrtDef_6 b n (auxDef_11389 b k) ∧
  1 ≤ (aux_decl_712 b n k : ℝ) * (auxDef_11389 b k / logSqrtDef_6 b n (auxDef_11389 b k)) ∧
  logSqrtDef_6 b n (auxDef_11389 b k) ≤ aux_decl_712 b n k ∧
  1 ≤ (aux_decl_712 b n k : ℝ) * (auxDef_3513 b n (auxDef_11389 b k) / 2) ∧
  max (auxDef_11294 b n (auxDef_11389 b k)) (auxDef_2818 b n (auxDef_11389 b k)) ≤ aux_decl_712 b n k
def auxDef_10635 : Prop := auxDef_987 → auxDef_9982

def auxDef_5601 : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → aux_decl_712 b n k ≤ aux_decl_712 b' n' k'
def computableDef_84 : Prop := Computable aux_decl_896

end aux_sym_5167.E.aux_sym_5792
