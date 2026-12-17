import Proofs.Metric.ZmodDistLogDefs3
import Proofs.Topology.ZmodPrimeFilter

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

def auxDef_5088 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → aux_sym_5701 Q x w → w ≤ w' → aux_sym_5701 Q x w'
def auxDef_8806 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w] [aux_sym_5701 Q y w'],
    aux_sym_5701 Q (x * y) (w + w')
def auxDef_6771 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [aux_sym_5701 Q x w] [aux_sym_5701 Q y w'],
    aux_sym_5701 Q (x + y) (max w w' + 1)
def auxDef_7341 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w], aux_sym_5701 Q (x ^ k) (k * w)
def auxDef_11870 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [aux_sym_5701 Q x w], aux_sym_5701 Q (√x) ((w + 1) / 2)
def auxDef_3212 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], aux_sym_5701 Q (k : ℝ) k
def finsetCardSumDef_5 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ), 1 ≤ Q →
    (s.card : ℝ) ≤ Q ^ k →
  (∀ i ∈ s, aux_sym_5701 Q (f i) w) → aux_sym_5701 Q (∑ i ∈ s, f i) (k + w)

def auxDef_10166 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.AuxNs6603 m q → m ≤ m' → (∀ P ∈ S.W, q P → q' P) → S.AuxNs6603 m' q'
def auxDef_6740 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m m' : ℝ)
    (q q' : Nat.Primes → Prop),
  S.AuxNs6603 m q → S.AuxNs6603 m' q' → S.AuxNs6603 (m + m') fun P => q P ∧ q' P
def finsetCardDef_8 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) {ι : Type}
    (s : Finset ι) (m : ℝ)
  (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.AuxNs6603 m (r i)) → S.AuxNs6603 (s.card * m) fun P =>
      ∀ i ∈ s, r i P
def cardDef_134 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (m : ℝ)
    (q : Nat.Primes → Prop),
  S.AuxNs6603 m q → m < S.W.card → ∃ P ∈ S.W, q P
def auxDef_5340 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n)
    (q : Nat.Primes → Prop),
  (∀ P ∈ S.W, q P) → S.AuxNs6603 0 q
def logFinsetSumDef_9 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (f : Nat.Primes → ℝ)
    (T ε : ℝ),
  (∀ P, 0 ≤ f P) → 0 < ε → (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.AuxNs6603 (2 * T / ε) fun P => f P ≤ ε
def zmodExpDef : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (u : ℤ) (T : ℝ), u ≠ 0 →
    (|u| : ℝ) ≤ Real.exp T →
  S.AuxNs6603 (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

def aux_sym_5687 (M n : ℕ) : ℕ := max (max n 10) M
def aux_sym_2422 (M n : ℕ) : ℕ := 17 * 1755 ^ n + aux_sym_5687 M n + 5
def aux_sym_3954 (n : ℕ) : ℕ := 1729 * 2 ^ n
def aux_sym_4221 (M n : ℕ) : ℕ := max (aux_sym_2422 M n * aux_sym_3954 n) (10 * ((n + 4) * 10 + 21))
def aux_sym_5477 (M n : ℕ) : ℕ := aux_sym_4221 M n + 10 * (aux_sym_2422 M n + 30) + aux_sym_2422 M n * aux_sym_3954 n

def primeNnrealFinsetDef_2 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
    ∀ (a : σ × Fin n → ℝ≥0),
  aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
      ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p)
  (η : ℝ) (Λ : Finset ℝ) (𝒥 : aux_sym_1256.AuxNs1114 W n η Λ) (l : ℝ),
  𝒥.zmodDistNnrealDef_4 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ aux_sym_1256.aux_sym_231 η x ≤ l) → 2 * k + 8 ≤ p →
  aux_sym_2011 (aux_sym_2084 𝒥) (∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) α γ a k
    (η * (n * ∑ x ∈ Λ, aux_sym_1256.lo η x ^ 2 * aux_sym_1256.aux_sym_197 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def auxDef_7846 : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (aux_sym_5528 J : ℝ)

def primeFinsetDef_13 (J : ℝ) : Finset Nat.Primes := ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter
    Nat.Prime).subtype Nat.Prime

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
    ∀ P ∈ primeFinsetDef_13 J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧ ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧
        Real.log (P : ℕ) ≤ 11 * Real.log J
def auxDef_2666 : Prop := auxDef_7846 → logFinsetCardDef_6

def auxDef_6156 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ),
    aux_sym_25 S b J t →
  aux_sym_6058 n b C S.c₀ J t → S.aux_sym_5341 ≤ 5 * J ^ 5 ∧ S.aux_sym_79 ≤ 3 * J ^ (-7 / 8 : ℝ) ∧
    ∀ p : ℝ, 0 ≤ p → p ≤ 2 * J ^ (-1 / 3 : ℝ) → S.aux_sym_2300 p ≤ S.lam / t ^ 6

def auxDef_8241 : Prop :=
  auxDef_5088 ∧ auxDef_8806 ∧ auxDef_6771 ∧ auxDef_7341 ∧ auxDef_11870 ∧ auxDef_3212 ∧ finsetCardSumDef_5 ∧
  auxDef_10166 ∧ auxDef_6740 ∧ finsetCardDef_8 ∧ cardDef_134 ∧ auxDef_5340 ∧ logFinsetSumDef_9 ∧ zmodExpDef ∧
  auxDef_6156

end aux_sym_5167.E
