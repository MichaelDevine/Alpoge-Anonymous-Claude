import Proofs.Topology.ZmodPrimeTendsto3
import Proofs.MvPolynomial.MvpolySubmodulePrime21
import Proofs.MvPolynomial.Mvpoly46

namespace aux_sym_5167.E
open aux_sym_349
def aux_decl_915 (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))

def aux_sym_3576 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
end aux_sym_5167.E

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 MvPolynomial aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

structure LogStruct3 (T : AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (aux_sym_17 (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  aux_sym_734 : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * aux_sym_17 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def auxDef_1642 {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def zmodPrimeCardDef_2 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : AuxStruct286, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
      (E : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      AuxNs4096.AuxNs124 ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.zmodEvalDef s ζ E σ ∧ ∀ x x' : aux_sym_7815 (AuxNs4792 ι V), x.AuxNs366 (AuxNs4792.AuxNs149 k) → x'.AuxNs366 (AuxNs4792.AuxNs149 k) →
        AuxNs4096.AuxNs5507.aux_decl_877 x + AuxNs4096.AuxNs5507.aux_decl_877 x' ≤ k →
        |AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y x) (G.aux_sym_7206 s ζ E σ y x') - G.zmodEvalDef s ζ E σ * aux_sym_8177 p dep (s.N * σ) y x x'| ≤
          1 / k * G.zmodEvalDef s ζ E σ
def computableDef_126 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ zmodPrimeCardDef_2 F
def sumDef_13 (T : AuxNs4834) (len : aux_sym_7815 (AuxNs4792 T.ι T.V) → aux_sym_7815 (AuxNs4792 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def mvpolyPrimeLogDef_3 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ aux_sym_17 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (aux_sym_17 (w j f) / J)) →
    M ≠ 0 → aux_sym_17 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (aux_sym_17 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, AuxNs296 k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, auxDef_1642 q ((p : ℤ) ^ n) y e z → aux_sym_10514.mvpolyPrimeAevalDef_2 n s k p z ρ (fun j f => X (pl j f)) g τ γ

end aux_sym_5167.E
