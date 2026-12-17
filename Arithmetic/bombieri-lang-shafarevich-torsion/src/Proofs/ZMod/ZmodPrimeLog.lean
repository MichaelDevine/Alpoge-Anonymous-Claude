import Proofs.Prime.CoprimeLogCard
import Proofs.MvPolynomial.MvpolySubmodulePrime6
import Proofs.ZMod.ZmodPrimeList

namespace aux_sym_5167.AuxNs6095
def logSqrtDef_11 (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def logDef_136 (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * logSqrtDef_11 (c * n) ^ 2) *
  (128 * n ^ 3 * logSqrtDef_11 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def auxDef_10039 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * logDef_136 c n E ^ 2)
def auxDef_9770 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def aux_sym_3224 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (auxDef_9770 s k) (aux_sym_6479.auxDef_11267 a s n k) + 1) * aux_sym_6479.auxDef_11267 a s n k
def auxDef_10945 (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := aux_sym_6479.auxDef_13421 (aux_sym_3224 (auxDef_10039 L))
end aux_sym_5167.AuxNs6095

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 E
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)
open aux_sym_4249.AuxNs4096.aux_sym_9450 (AuxStruct4 aux_sym_8139 submoduleDef_41 submoduleComapDef aux_sym_5845 wittDef_21 ev)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section aux_sym_8238
variable {ι V : Type}
def auxDef_3354 (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : aux_sym_7815 (AuxNs4792 ι V) :=
  .listDef_3 (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def aux_sym_3626 (e : ℝ) : AuxNs4792 ι V → AuxNs4792 ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def auxDef_10325 (x : ℝ) : AuxNs4792 ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def aux_decl_205 (aux_sym_5190 : V → ℝ) (r : AuxNs441 ι V) : aux_sym_7815 (AuxNs4792 ι V) := .atom (.t r.z r.T (aux_sym_5190 r.z))

structure aux_decl_949 [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : aux_sym_7815 (AuxNs4792 ι V) → aux_sym_7815 (AuxNs4792 ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ submoduleDef_41 p dep (aux_sym_7932 p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ submoduleComapDef dep (aux_sym_7932 p) (wittDef_21 p (aux_sym_7932 p) (y v)) (aux_sym_5845 T) ((c - a - 2 * e) * N)) →
      ev (aux_sym_7932 p) dep (wittDef_21 p (aux_sym_7932 p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (auxDef_3354 w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : aux_sym_7815 (AuxNs4792 ι V)) (F : AuxStruct4 (aux_sym_7932 p) dep), T.Nonempty → 3 * e ≤ a →
    K.AuxNs366 (AuxNs4792.AuxNs149 k) → aux_decl_877 K ≤ k → ev (aux_sym_7932 p) dep (wittDef_21 p (aux_sym_7932 p) (y z)) F ≠ 0 →
    (∀ G ∈ submoduleDef_41 p dep (aux_sym_7932 p) 1 (3 * e * N), ∃ h : F * G ∈ aux_sym_8139 p dep (aux_sym_7932 p) N,
      (⟨F * G, h⟩ : aux_sym_8139 p dep (aux_sym_7932 p) N) ∈ aux_sym_10514.aux_sym_5434 p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end aux_sym_8238

def AuxNs5507 (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : AuxStruct286, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W n) (σ : ℝ)
      (X : G.AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      AuxNs4096.AuxNs124 ζ (σ ^ 2) → aux_sym_1256.AuxNs2909 (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      aux_decl_949 p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        AuxStruct315.rel (G.aux_sym_7206 s ζ X σ y (x.map (aux_sym_3626 (1 / E)))) (G.aux_sym_7206 s ζ X σ y (x'.map (aux_sym_3626 (1 / E))))

section IntermediateFieldAlgHomStruct2
variable (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ)
def sumDef_221 (len : aux_sym_7815 (AuxNs4792 T.ι T.V) → aux_sym_7815 (AuxNs4792 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (aux_decl_205 aux_sym_5190 r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (aux_decl_205 aux_sym_5190 r) f.P + len (aux_decl_205 aux_sym_5190 r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def zmodPrimeDef_6 (s : AuxStruct286) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, LogStruct3 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs5297 W T.n)
      (σ : ℝ) (X : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ AuxNs4096.AuxNs124 ζ (σ ^ 2) ∧
      aux_sym_1256.AuxNs2909 (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        sumDef_221 T aux_sym_5190 (fun x x' => AuxStruct315.rel (G.aux_sym_7206 s ζ X σ y' x) (G.aux_sym_7206 s ζ X σ y' x'))
          (fun v l => aux_sym_17 (y v l) / J) 0 (1 / m)
def primeDef_20 (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → aux_sym_17 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, LogStruct3 T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        aux_decl_949 p T.dep N e T.k y' len ∧ sumDef_221 T aux_sym_5190 len (fun v l => aux_sym_17 (y v l) / J) (2 * e) (1 / T.k)
def auxDef_7664 (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).AuxNs366 (auxDef_10325 (2 * e))
end IntermediateFieldAlgHomStruct2

def auxDef_12971 (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (s : AuxStruct286) (m : ℕ) (J : ℝ),
  AuxNs3967.AuxNs327 T s m → (∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) → L T.n m ≤ J → zmodPrimeDef_6 T aux_sym_5190 s m (L T.n m) J
def cardDef_107 (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (c E : ℕ), T.AuxNs406 →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → auxDef_7664 T aux_sym_5190 (1 / E) →
  primeDef_20 T aux_sym_5190 (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def auxDef_12529 : Prop := AuxNs258.finsetDef_199 → auxDef_12971 AuxNs258.aux_sym_4564
def auxDef_12365 : Prop := AuxNs5507 logDef_136 → ∀ L, auxDef_12971 L → cardDef_107 (auxDef_10039 L)
def auxDef_789 : Prop :=
  aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927 → ∀ F, cardDef_107 F → aux_sym_6479.cardDef_135 mvpolyPrimeLogDef_3 (aux_sym_3224 F)
def auxDef_4604 : Prop := aux_sym_6479.auxDef_11104 → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (aux_sym_6479.depth j + 1) ^ 2 ≤ m → L (aux_sym_6479.depth j + 1) m ≤ m ^ K) →
  aux_sym_6479.aux_sym_8016 (auxDef_10945 L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (aux_sym_6479.depth j + 1) ^ 2 * K)

end aux_sym_5167.AuxNs6095
