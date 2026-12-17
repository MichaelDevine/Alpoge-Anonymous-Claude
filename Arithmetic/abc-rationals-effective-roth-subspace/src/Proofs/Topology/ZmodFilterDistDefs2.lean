import Proofs.Measure.MeasureZmodDist2
import Proofs.Topology.PrimeFilterNnreal2
import Proofs.Metric.ZmodDistLogDefs2
import Proofs.Prime.PrimeLogFinset3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

structure AuxNs1686 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.aux_decl_646 c₀
  aux_sym_9862 : aux_sym_4781.LogStruct7 n b C c₀ J t
  ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  aux_sym_7346 : AuxNs4072 d b C J t (aux_sym_8493 (1 / 2) (aux_sym_36 t) (t ^ b)) ζ
  aux_sym_5309 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    AuxNs4096.AuxNs3623.AuxNs5031 (aux_sym_36 t) (aux_sym_8493 (1 / 2) (aux_sym_36 t) (t ^ b)) (aux_sym_7722 b t) (ζ' P) (ζ P)

def AuxNs1686.Λ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) : Finset ℝ := aux_sym_8493 (1 / 2) (aux_sym_36 W.t) (W.t ^ W.b)

def finsetDef_195 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (aux_sym_8494 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ ZmodDistLogStruct d W.c₀ W.b W.C W.J W.t (aux_sym_10288 W.t W.Λ) W.ζ j z (aux_sym_1256.aux_decl_140 z 0) y aux_sym_8494 err

def auxDef_5859 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n),
  ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ aux_sym_10288 W.t W.Λ ∧ aux_sym_10288 W.t W.Λ ≤ AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * aux_sym_10288 W.t W.Λ ∧
  AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ ≤ 2 / 5 * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2

namespace AuxNs1686
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n)
def auxDef_10000 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def aux_sym_7648 : ℝ := 3 / √W.t
def auxDef_7543 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def auxDef_4589 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def auxDef_10428 : ℝ := √(2 * n) * aux_sym_36 W.t * (aux_sym_7722 W.b W.t : ℝ)
def cardDef_123 (k : ℕ) (s : ℝ) : ℝ := aux_sym_36 W.t * (n * aux_sym_10288 W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (aux_sym_7722 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end AuxNs1686

def distFinsetCardDef_3 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y W.auxDef_10000 ∧ d.D y ≤ (1 + W.aux_sym_7648) * ((j : ℕ) + 1) * aux_sym_10288 W.t W.Λ * z + W.auxDef_7543 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * aux_sym_5528 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ aux_sym_4781.primeFinsetDef_10 W.J, P ∉ B → ∃ E, aux_sym_4781.AuxNs2068 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.auxDef_6224 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.auxDef_4589
def auxDef_6594 : Prop := finsetDef_195 → distFinsetCardDef_3

def nnrealSumDef_17 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n),
  (∀ P ∈ aux_sym_4781.primeFinsetDef_10 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    aux_sym_2011 (W.ζ P) (aux_sym_10288 W.t W.Λ) α γ a k (W.cardDef_123 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.cardDef_123 k s ∧ W.cardDef_123 k s ≤ n * ((aux_sym_7722 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def auxDef_5224 : Prop := aux_sym_4781.primeNnrealFinsetDef_3 → nnrealSumDef_17

def zmodDistNnrealDef_6 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n), ∀ P ∈ aux_sym_4781.primeFinsetDef_10 W.J,
  ZmodDistNnrealStruct (W.ζ P) (aux_sym_10288 W.t W.Λ) (aux_sym_4666 W.t W.Λ) (aux_sym_7722 W.b W.t) ∧
  AuxNs4096.AuxNs124 (W.ζ' P) (AuxNs4096.finsetSumDef_40 (aux_sym_36 W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.auxDef_10428 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    AuxNs2909 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def finsetCardDef_32 : Prop := ∀ {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (W : AuxNs1686 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : aux_sym_4781.AuxNs2854 d n, aux_sym_4781.CardStruct S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.aux_sym_9884 = W.c₀ ∧ S.aux_sym_5969 = W.ζ ∧ S.fld_1627 = W.ζ'

def auxDef_11232 : Prop := aux_sym_4781.logFinsetCardDef_5 → distFinsetCardDef_3 → nnrealSumDef_17 → zmodDistNnrealDef_6 → auxDef_5859 → finsetCardDef_32

end aux_sym_5167.E.AuxNs5582
