import Proofs.Measure.MeasureZmodNnreal2
import Proofs.Topology.FilterLogNnrealDefs2
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Prime.PrimeExpLogLe2
import Proofs.Metric.ZmodPrimeDistEq3
import Proofs.Measure.MeasurePrimeFilterMem
import Proofs.Measure.MeasureSubmoduleZmod

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

structure AuxNs1460 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  c₀ : ℝ
  hA : d.aux_decl_646 c₀
  W : Finset Nat.Primes
  pmin : ℕ
  aux_sym_8911 : ℝ
  hP : ∀ P ∈ W, pmin ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ aux_sym_8911
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  fld_2906 : 0 ≤ κ
  aux_sym_4936 : ℝ
  ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  aux_sym_9699 : ∀ P ∈ W, ZmodDistNnrealStruct (ζ P) κ κ₁ lam
  unit : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) a
    (β : σ → (ZMod ((P : ℕ) ^ n))ˣ), AuxNs2909 (fun ω α => E α ω) →
        ζ P (fun α ω => β α * E α ω) a = ζ P E a
  exact : ∀ P ∈ W, AuxNs4096.AuxNs124 (ζ' P) κ'
  aux_sym_3679 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n))
      (a : σ × Fin n → ℝ≥0),
    AuxNs2909 (fun ω α => E α ω) → dist (ζ' P E a) (ζ P E a) ≤ aux_sym_4936 * ∑ q, (a q : ℝ)
  fld_1686 : ℕ → ℝ → ℝ
  aux_sym_3044 : ∀ P ∈ W, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0)
      (k : ℕ), α ≠ γ →
    aux_sym_437 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ pmin →
        aux_sym_2011 (ζ P) κ α γ a k (fld_1686 k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  fld_812 : ∀ z ∈ sizes, 0 ≤ z
  aux_sym_4694 : ℕ
  hL : ℝ
  aux_sym_10696 : ℝ
  eL : ℝ
  fld_15 : ℝ
  lift : ℝ → Fin n → A.M.F
  fld_804 : ∀ z ∈ sizes, ∀ j : Fin n, A.AuxNs1526 (lift z j) ∧ aux_sym_10033.AuxNs2652 (lift z j) aux_sym_4694 ∧
    d.D (lift z j) ≤ (1 + hL) * ((j : ℕ) + 1) * κ * z + aux_sym_10696 ∧
    ∀ P ∈ W, ∃ E, zmodDef_125 ((P : ℕ) ^ n) (fun _ : Unit => aux_sym_1256.aux_decl_140 z 0) E fld_15 ∧
      dist (A.auxDef_6224 P (lift z j)) (ζ P E (Pi.single ((), j) 1)) ≤ eL
  aux_sym_4644 : ℕ
  aux_sym_9049 : ℝ
  η : ℝ
  one_le : 1 ≤ aux_sym_4644
  fld_2681 : 0 < η

namespace AuxNs1460
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n)

def AuxNs1402 (y : A.M.F) : Prop := A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y S.aux_sym_4644 ∧ d.D y ≤ S.aux_sym_9049
def aux_sym_5341 : ℝ := 4 * (S.aux_sym_9049 + S.c₀ * (S.aux_sym_4644 : ℝ) ^ 2) / S.η
def aux_sym_79 : ℝ := √(8 * S.aux_sym_4644 * S.η)
def aux_sym_2300 (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.aux_sym_8911))
def AuxNs6603 (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.W, P ∉ B → q P
end AuxNs1460

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}
structure aux_sym_25 (S : AuxNs1460 d n) (b : ℕ) (J t : ℝ) : Prop where
  card : J ^ 9 / 2 ≤ S.W.card
  aux_sym_3054 : ∀ P ∈ S.W, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  pmin : J ^ 10 ≤ S.pmin
  aux_sym_8911 : S.aux_sym_8911 = 11 * t
  c₀ : S.c₀ ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  aux_sym_10288 : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧ S.κ' ≤
          2 / 5 * (S.lam : ℝ) ^ 2
  aux_sym_4936 : 0 ≤ S.aux_sym_4936 ∧ S.aux_sym_4936 ≤ √(2 * n) * S.lam / t ^ 2
  fld_1686 : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J → 0 ≤ S.fld_1686 k s ∧ S.fld_1686 k s ≤
          n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  aux_sym_4694 : (S.aux_sym_4694 : ℝ) ≤ t ^ (b + 5)
  hL : S.hL = 3 / √(t)
  aux_sym_10696 : 0 ≤ S.aux_sym_10696 ∧ S.aux_sym_10696 ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  eL : S.eL ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  fld_15 : 0 ≤ S.fld_15 ∧ S.fld_15 ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  aux_sym_4644 : S.aux_sym_4644 = ⌊J ^ (1 / 4 : ℝ)⌋₊
  aux_sym_9049 : S.aux_sym_9049 = J ^ 3
  η : S.η = J⁻¹ ^ 2
end aux_sym_5167.E
