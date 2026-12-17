import Proofs.Metric.ZmodDistLogDefs
import Proofs.Topology.ZmodPrimeFilter21

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def auxDef_5088 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → aux_sym_5701 Q x w → w ≤ w' → aux_sym_5701 Q x w'
def auxDef_8806 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w] [aux_sym_5701 Q y w'], aux_sym_5701 Q (x * y) (w + w')
def auxDef_6771 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [aux_sym_5701 Q x w] [aux_sym_5701 Q y w'], aux_sym_5701 Q (x + y) (max w w' + 1)
def auxDef_7341 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w], aux_sym_5701 Q (x ^ k) (k * w)
def auxDef_11870 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w], aux_sym_5701 Q (√x) ((w + 1) / 2)
def auxDef_3212 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], aux_sym_5701 Q (k : ℝ) k
def finsetCardSumDef_5 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q → (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, aux_sym_5701 Q (f i) w) → aux_sym_5701 Q (∑ i ∈ s, f i) (k + w)

def auxDef_10166 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.AuxNs6603 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.AuxNs6603 m' q'
def auxDef_6740 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m m' : ℝ) (q q' : Nat.Primes → Prop),
  S.AuxNs6603 m q → S.AuxNs6603 m' q' → S.AuxNs6603 (m + m') fun P => q P ∧ q' P
def finsetCardDef_8 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {ι : Type} (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.AuxNs6603 m (r i)) → S.AuxNs6603 (s.card * m) fun P => ∀ i ∈ s, r i P
def cardDef_134 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m : ℝ) (q : Nat.Primes → Prop),
  S.AuxNs6603 m q → m < S.W.card → ∃ P ∈ S.W, q P
def auxDef_5340 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.AuxNs6603 0 q
def logFinsetSumDef_9 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (f : Nat.Primes → ℝ) (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.AuxNs6603 (2 * T / ε) fun P => f P ≤ ε
def zmodExpDef : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (u : ℤ) (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.AuxNs6603 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

open Classical in
def zmodPrimeDistDef_3 {A : aux_sym_279} (d : AuxNs273 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), aux_sym_1256.AuxNs1114 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_1256.aux_sym_231 ((Real.log J)⁻¹ ^ 2) l ≤ aux_sym_1256.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        aux_sym_1256.AuxNs1114 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').zmodDistNnrealDef_4 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : aux_sym_1797 → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → aux_sym_1256.AuxNs131 J z L →
        ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ), A.AuxNs1526 y ∧ y.aux_sym_181 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * aux_sym_1256.lo ((Real.log J)⁻¹ ^ 2) l *
            aux_sym_1256.aux_sym_197 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (aux_sym_8494.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ aux_sym_8494 → ∀ (E : aux_sym_1797 → ZMod ((p : ℕ) ^ n)) (I : Finset aux_sym_247), AuxNs2909 E →
            aux_sym_384.aux_sym_7508 (Setoid.ker E) I → aux_sym_384.aux_sym_7508 (Setoid.ker L) I →
            aux_sym_1256.finsetDef_295 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.auxDef_6224 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

def logDef_129 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A) (c₀ : ℝ), d.aux_decl_646 c₀ → ∀ (n C₀ m b c : ℕ) (C₁ J : ℝ),
  10 ≤ C₀ → n ≤ m → C₀ ≤ m → C₁ ≤ m → c₀ ≤ m → 17 * 1755 ^ n + m + 5 ≤ b → 1729 * 2 ^ n ≤ c →
  10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ Real.log J → Real.log J ^ (b * c) ≤ J →
  zmodPrimeDistDef_3 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n C₀ C₁ b (max (b * c) (10 * ((n + 4) * C₀ + 21))) J

def logDef_133 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ), d.aux_decl_646 c₀ → aux_sym_6058 n b C c₀ J (Real.log J) →
  zmodPrimeDistDef_3 d (fun p _ _ _ 𝒥 => AuxNs4096.AuxNs1004 (p := p) 𝒥) n 10 2 b C J →
  ∃ W : AuxNs1686 d n, W.J = J ∧ W.b = b ∧ W.C = C ∧ W.c₀ = c₀

def aux_sym_5687 (M n : ℕ) : ℕ := max (max n 10) M
def aux_sym_2422 (M n : ℕ) : ℕ := 17 * 1755 ^ n + aux_sym_5687 M n + 5
def aux_sym_3954 (n : ℕ) : ℕ := 1729 * 2 ^ n
def aux_sym_4221 (M n : ℕ) : ℕ := max (aux_sym_2422 M n * aux_sym_3954 n) (10 * ((n + 4) * 10 + 21))

def aux_sym_5477 (M n : ℕ) : ℕ := aux_sym_4221 M n + 10 * (aux_sym_2422 M n + 30) + aux_sym_2422 M n * aux_sym_3954 n
def aux_sym_7208 (M n : ℕ) : ℕ := aux_sym_5477 M n ^ 2 + 10 ^ 6 * (aux_sym_5687 M n + 1) ^ 3 + aux_sym_4221 M n + 11 * n + 20 + 10 ^ 30
def AuxNs5377 (M n : ℕ) : ℕ := 3 ^ aux_sym_7208 M n

def logDef_62 : Prop := ∀ (M n : ℕ) (J : ℝ), (AuxNs5377 M n : ℝ) ≤ J → aux_sym_8380 ≤ Real.log J ∧
  10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧ Real.log J ^ (aux_sym_2422 M n * aux_sym_3954 n) ≤ J ∧
  ∀ c₀ : ℝ, c₀ ≤ M → aux_sym_6058 n (aux_sym_2422 M n) (aux_sym_4221 M n) c₀ J (Real.log J)

def auxDef_414 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A) (c₀ : ℝ) (M : ℕ), d.aux_decl_646 c₀ → c₀ ≤ M →
  ∀ (n : ℕ) (J : ℝ), (AuxNs5377 M n : ℝ) ≤ J →
    ∃ W : AuxNs1686 d n, W.J = J ∧ W.c₀ = c₀ ∧ W.b = aux_sym_2422 M n ∧ W.C = aux_sym_4221 M n ∧ W ∈ {W : AuxNs1686 d n | aux_sym_8380 ≤ W.t}

def finsetDef_195 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ ZmodDistLogStruct d W.c₀ W.b W.C W.J (aux_sym_10288 W.J W.Λ) W.ζ j z (aux_sym_1256.aux_decl_140 z 0) y aux_sym_8494 err

def primeNnrealFinsetDef_2 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ → ∀ (a : σ × Fin n → ℝ≥0),
  aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ),
  𝒥.zmodDistNnrealDef_4 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 η x ≤ l) → 2 * k + 8 ≤ p →
  aux_sym_2011 (aux_sym_2084 𝒥) (∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) α γ a k
    (η * (n * ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def auxDef_7846 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (aux_sym_5528 J : ℝ)

def auxDef_5859 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n),
  ((aux_sym_7722 W.b W.J : ℕ) : ℝ) ^ 2 / 3 ≤ aux_sym_10288 W.J W.Λ ∧ aux_sym_10288 W.J W.Λ ≤ AuxNs4096.finsetSumDef_40 (aux_sym_36 W.J) W.Λ ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * aux_sym_10288 W.J W.Λ ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.J) W.Λ ≤ 2 / 5 * ((aux_sym_7722 W.b W.J : ℕ) : ℝ) ^ 2

def primeFinsetDef_13 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime).subtype Nat.Prime

namespace AuxNs1686
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n)
def auxDef_10000 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def aux_sym_7648 : ℝ := 3 / √W.t
def auxDef_7543 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def auxDef_4589 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def auxDef_10428 : ℝ := √(2 * n) * aux_sym_36 W.J * (aux_sym_7722 W.b W.J : ℝ)
def cardDef_123 (k : ℕ) (s : ℝ) : ℝ := aux_sym_36 W.J * (n * aux_sym_10288 W.J W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (aux_sym_7722 W.b W.J : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end AuxNs1686

def logFinsetCardDef_6 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (aux_sym_5528 J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((primeFinsetDef_13 J) \ B).card ∧
    ∀ P ∈ primeFinsetDef_13 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J
def auxDef_2666 : Prop := auxDef_7846 → logFinsetCardDef_6

def distFinsetCardDef_3 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y W.auxDef_10000 ∧ d.D y ≤ (1 + W.aux_sym_7648) * ((j : ℕ) + 1) * aux_sym_10288 W.J W.Λ * z + W.auxDef_7543 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * aux_sym_5528 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ primeFinsetDef_13 W.J, P ∉ B → ∃ E, zmodDef_125 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.auxDef_6224 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.auxDef_4589
def auxDef_6594 : Prop := finsetDef_195 → distFinsetCardDef_3

def nnrealSumDef_17 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n),
  (∀ P ∈ primeFinsetDef_13 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    aux_sym_2011 (W.ζ P) (aux_sym_10288 W.J W.Λ) α γ a k (W.cardDef_123 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.cardDef_123 k s ∧ W.cardDef_123 k s ≤ n * ((aux_sym_7722 W.b W.J : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def auxDef_5224 : Prop := primeNnrealFinsetDef_2 → nnrealSumDef_17

def zmodDistNnrealDef_6 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n), ∀ P ∈ primeFinsetDef_13 W.J,
  ZmodDistNnrealStruct (W.ζ P) (aux_sym_10288 W.J W.Λ) (aux_sym_4666 W.J W.Λ) (aux_sym_7722 W.b W.J) ∧
  AuxNs4096.AuxNs124 (W.ζ' P) (AuxNs4096.finsetSumDef_40 (aux_sym_36 W.J) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.auxDef_10428 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    AuxNs2909 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def finsetCardDef_32 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : AuxNs1460 d n, aux_sym_25 S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.c₀ = W.c₀ ∧ S.ζ = W.ζ ∧ S.ζ' = W.ζ'

def auxDef_11232 : Prop := logFinsetCardDef_6 → distFinsetCardDef_3 → nnrealSumDef_17 → zmodDistNnrealDef_6 → auxDef_5859 → finsetCardDef_32

def auxDef_6156 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ), aux_sym_25 S b J t →
  aux_sym_6058 n b C S.c₀ J t → S.aux_sym_5341 ≤ 5 * J ^ 5 ∧ S.aux_sym_79 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.aux_sym_2300 p ≤ S.lam / t ^ 6

def auxDef_8241 : Prop :=
  auxDef_5088 ∧ auxDef_8806 ∧ auxDef_6771 ∧ auxDef_7341 ∧ auxDef_11870 ∧ auxDef_3212 ∧ finsetCardSumDef_5 ∧
  auxDef_10166 ∧ auxDef_6740 ∧ finsetCardDef_8 ∧ cardDef_134 ∧ auxDef_5340 ∧ logFinsetSumDef_9 ∧ zmodExpDef ∧
  auxDef_414 ∧ finsetCardDef_32 ∧ auxDef_6156

end aux_sym_5167.E
