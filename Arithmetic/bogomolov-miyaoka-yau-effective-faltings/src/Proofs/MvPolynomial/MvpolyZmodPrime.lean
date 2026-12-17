import Proofs.Topology.ZmodPrimeTendsto
import Proofs.MvPolynomial.MvpolySubmodulePrime6
import Proofs.MvPolynomial.MvpolyComputableCard

namespace aux_sym_5167.E
open aux_sym_349
def aux_decl_982 (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def aux_decl_915 (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def aux_decl_628 (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (aux_sym_10514.aux_sym_5464 k) + 1) * aux_sym_10514.aux_sym_5464 k
def aux_sym_3576 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def aux_decl_1003 (D P : ℕ → ℕ) : ℕ → ℕ := aux_sym_3576 (aux_decl_628 (aux_decl_915 D P))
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

def primeDef_102 (T : AuxNs4834) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct3 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.primeSumDef_5 p N y' fun v l => aux_sym_17 (y v l) / J
def auxDef_7352 (F : ℕ → ℕ) : Prop := ∀ T : AuxNs4834, T.AuxNs406 → (∀ l, T.τ l ≤ 1) → primeDef_102 T (F T.k) (F T.k)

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

def zmodPrimeDef_3 (T : AuxNs4834) (s : AuxStruct286) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct3 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W T.n) (σ : ℝ)
      (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ AuxNs4096.AuxNs124 ζ (σ ^ 2) ∧
      aux_sym_1256.AuxNs2909 (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        sumDef_13 T (fun x x' => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' x) (G.aux_sym_7206 s ζ E σ y' x')) (fun v l => aux_sym_17 (y v l) / J) (1 / m)
def auxDef_7866 (F : ℕ → ℕ) : Prop := ∀ (T : AuxNs4834) (s : AuxStruct286) (m : ℕ), T.AuxNs406 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → zmodPrimeDef_3 T s m (F m) J
def auxDef_3851 : Prop := ∀ D P : ℕ → ℕ, zmodPrimeCardDef_2 D → auxDef_7866 P → auxDef_7352 (aux_decl_915 D P)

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
def cardDef_15 (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → mvpolyPrimeLogDef_3 ι κ φ n s k (F k) (F k)
def computableDef_127 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ cardDef_25 F
def auxDef_4576 : Prop := ∀ F : ℕ → ℕ, auxDef_7352 F → cardDef_15 (aux_decl_628 F)
def AuxNs5223 : Prop := ∀ F : ℕ → ℕ, cardDef_15 F → cardDef_25 (aux_sym_3576 F)
def auxDef_8597 : Prop := ∀ n A : ℕ, aux_sym_4157.aux_sym_6738 1 (1 / (n + 1)) A → aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (3 ^ A : ℕ)

theorem aux_lem_9336 {D P : ℕ → ℕ} (hD : zmodPrimeCardDef_2 D) (hP : auxDef_7866 P) (h₁ : auxDef_3851) (h₂ : auxDef_4576) (h₃ : AuxNs5223) :
    cardDef_25 (aux_decl_1003 D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def computableDef_54 : Prop := ∀ (aux_sym_10515 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable aux_sym_10515 → Computable₂ cF → cardDef_132 aux_sym_10515 → numberFieldFinrankDef_95 cF →
  primeProdDef_3 → AuxNs1830 → computableDef_193 → computableDef_127 → aux_sym_4157.computableDef_123
def auxDef_5735 : Prop := aux_sym_4157.computableDef_123 → aux_sym_4157.computableDef_115
def computableDef_66 : Prop := Computable aux_decl_982 ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (aux_decl_1003 D P)
theorem aux_lem_5658 (h : aux_sym_4157.computableDef_123) : aux_sym_4157.computableDef_129 :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end aux_sym_5167.E
