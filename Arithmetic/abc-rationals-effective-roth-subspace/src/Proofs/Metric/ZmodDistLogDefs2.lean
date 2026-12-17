import Proofs.Measure.MeasureZmodNnreal
import Proofs.Topology.PrimeFilterLogDefs
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Prime.PrimeExpLogLe2
import Proofs.Metric.ZmodPrimeDistEq3
import Proofs.Measure.MeasurePrimeFilterMem
import Proofs.Measure.MeasureSubmoduleZmod

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

structure AuxNs2854 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  aux_sym_9884 : ℝ
  aux_sym_9712 : d.aux_decl_646 aux_sym_9884
  aux_sym_5528 : Finset Nat.Primes
  fld_1468 : ℕ
  fld_2324 : ℝ
  log_fld_30 : ∀ P ∈ aux_sym_5528, fld_1468 ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ fld_2324
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  fld_2906 : 0 ≤ κ
  aux_sym_2535 : ℝ
  aux_sym_5969 : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  fld_1627 : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  fld_76 : ∀ P ∈ aux_sym_5528, ZmodDistNnrealStruct (aux_sym_5969 P) κ κ₁ lam
  fld_2802 : ∀ P ∈ aux_sym_5528, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    AuxNs2909 (fun ω α => E α ω) → aux_sym_5969 P (fun α ω => β α * E α ω) a = aux_sym_5969 P E a
  isExact : ∀ P ∈ aux_sym_5528, AuxNs4096.AuxNs124 (fld_1627 P) κ'
  fld_2160 : ∀ P ∈ aux_sym_5528, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (fld_1627 P E a) (aux_sym_5969 P E a) ≤ aux_sym_2535 * ∑ q, (a q : ℝ)
  aux_sym_3088 : ℕ → ℝ → ℝ
  aux_sym_3671 : ∀ P ∈ aux_sym_5528, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ fld_1468 → aux_sym_2011 (aux_sym_5969 P) κ α γ a k (aux_sym_3088 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  fld_812 : ∀ z ∈ sizes, 0 ≤ z
  aux_sym_9537 : ℕ
  aux_sym_4213 : ℝ
  aux_sym_2456 : ℝ
  aux_sym_3221 : ℝ
  fld_2872 : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.AuxNs1526 (lift z j) ∧ aux_sym_10033.AuxNs2652 (lift z j) aux_sym_9537 ∧
    d.D (lift z j) ≤ (1 + aux_sym_4213) * ((j : ℕ) + 1) * κ * z + aux_sym_2456 ∧
    ∀ P ∈ aux_sym_5528, ∃ E, AuxNs2068 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E fld_2872 ∧
      dist (A.auxDef_6224 P (lift z j)) (aux_sym_5969 P E (Pi.single ((), j) 1)) ≤ aux_sym_3221
  aux_sym_1745 : ℕ
  aux_sym_8016 : ℝ
  η : ℝ
  fld_1139 : 1 ≤ aux_sym_1745
  fld_2681 : 0 < η

namespace AuxNs2854
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n)

def AuxNs4488 (y : A.M.F) : Prop := A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y S.aux_sym_1745 ∧ d.D y ≤ S.aux_sym_8016

def auxDef_1307 : ℝ := 4 * (S.aux_sym_8016 + S.aux_sym_9884 * (S.aux_sym_1745 : ℝ) ^ 2) / S.η

def auxDef_9810 : ℝ := √(8 * S.aux_sym_1745 * S.η)

def auxDef_8258 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.fld_2324))

def AuxNs6862 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.aux_sym_5528, P ∉ B → q P

end AuxNs2854

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}

structure CardStruct (S : AuxNs2854 d n) (b : ℕ) (J t : ℝ) : Prop where
  card_fld_5 : J ^ 9 / 2 ≤ S.aux_sym_5528.card
  fld_348 : ∀ P ∈ S.aux_sym_5528, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  fld_1468 : J ^ 10 ≤ S.fld_1468
  fld_2324 : S.fld_2324 = 11 * t
  aux_sym_9884 : S.aux_sym_9884 ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  aux_sym_406 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  aux_sym_2535 : 0 ≤ S.aux_sym_2535 ∧ S.aux_sym_2535 ≤ √(2 * n) * S.lam / t ^ 2
  aux_sym_3088 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.aux_sym_3088 k s ∧ S.aux_sym_3088 k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  aux_sym_9537 : (S.aux_sym_9537 : ℝ) ≤ t ^ (b + 5)
  aux_sym_4213 : S.aux_sym_4213 = 3 / √(t)
  aux_sym_2456 : 0 ≤ S.aux_sym_2456 ∧ S.aux_sym_2456 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  aux_sym_3221 : S.aux_sym_3221 ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  fld_2872 : 0 ≤ S.fld_2872 ∧ S.fld_2872 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  aux_sym_1745 : S.aux_sym_1745 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  aux_sym_8016 : S.aux_sym_8016 = J ^ 3
  η : S.η = J⁻¹ ^ 2

end aux_sym_4781
