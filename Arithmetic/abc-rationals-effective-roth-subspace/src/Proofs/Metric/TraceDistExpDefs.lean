import Proofs.Topology.ZmodPrimeFilter11
import Proofs.Measure.MeasureMatrixTendstoDefs2
import Proofs.Metric.DistLogSqrt2
import Proofs.Metric.ZmodDistNnreal5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

structure AuxNs3387 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  level : AuxNs2854 d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  aux_sym_6269 : ℝ
  fld_228 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def aux_sym_10771 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_3536) : τ → auxDef_3536 :=
  fun β ω => φ (fun α => Z α ω) β

def aux_sym_6676 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def auxDef_2870 {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def AuxNs1235 {A : aux_sym_279} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → auxDef_3536)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : aux_sym_4202, auxDef_8549 (auxDef_14037 g Z) (aux_sym_10771 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : AuxNs3387 d n)

def auxDef_482 : ℝ := K.level.lam

def auxDef_10380 (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def auxDef_12364 : ℝ := K.J / (K.Q : ℝ) ^ 13

def auxDef_5095 : ℝ := √K.level.κ'

def AuxNs1251 (c : ℕ) (y : A.M.F) : Prop :=
  A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def AuxNs1034 (y : A.M.F) : Prop := aux_sym_10033.AuxNs2652 y K.ρ₀ ∧ d.D y ≤ K.D₁

def AuxNs3167 (y : A.M.F) : Prop :=
  A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def AuxNs6121 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.AuxNs1251 c y ∧ AuxNs6801.AuxNs4748 K.level Z a y e (i * K.π) (c * K.μ)

def auxDef_8140 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, AuxNs1028.aux_sym_127 n K.level.κ (fun j => a (α, j)) * z α

structure AuxNs6394 : Prop where
  fld_374 : 100 ≤ K.Q
  aux_sym_974 : 0 < n
  aux_sym_9024 : n ≤ K.Q
  aux_sym_1946 : (K.Q : ℝ) ^ 60 ≤ K.J
  fld_682 : (K.Q : ℝ) ^ 60 ≤ K.auxDef_482
  aux_sym_406 : K.auxDef_482 ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.auxDef_482 ^ 2
  fld_1806 : 0 ≤ K.level.aux_sym_2535 ∧ K.level.aux_sym_2535 * (K.Q : ℝ) ^ 2 ≤ K.auxDef_10380 60
  trace : K.level.auxDef_9810 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  aux_sym_2476 : 2 * K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.aux_sym_1745 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.aux_sym_8016 ∧
      K.J ≤ K.D₀ ∧
    K.auxDef_482 ≤ K.ρ
  aux_sym_5341 : 0 ≤ K.level.auxDef_1307 ∧ K.level.auxDef_1307 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  aux_sym_7415 : (K.Q : ℝ) ^ 60 * K.μ < K.level.aux_sym_5528.card
  aux_sym_10912 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.aux_sym_6269) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.fld_2324 - K.aux_sym_6269) ≤ K.π
  aux_sym_2227 : 0 ≤ K.aux_sym_6269 ∧ 0 ≤ K.level.fld_2324 ∧ K.aux_sym_6269 + K.level.fld_2324 ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.aux_sym_6269 ≤ K.fld_228 ∧ K.fld_228 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  aux_sym_10105 : K.aux_sym_6269 ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.fld_228 + i * K.auxDef_12364 ∈ K.level.sizes
  aux_sym_6851 : ∀ P ∈ K.level.aux_sym_5528, K.auxDef_482 ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def nnrealCardSumDef : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ aux_decl_627 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.AuxNs1034 y ∧ K.AuxNs6121 Z a y (K.auxDef_10380 60) 100 1 ∧
      d.D y ≤ K.auxDef_8140 z a + K.auxDef_10380 60 * K.auxDef_482 * K.J

structure NnrealCardSumStruct {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  aux_sym_662 : measureDef_6 Z z 0
  aux_sym_7269 : ∀ δ, K.aux_sym_6269 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  aux_sym_10411 : z γ + K.aux_sym_6269 ≤ z α
  aux_sym_5339 : K.AuxNs1034 y
  rep : K.AuxNs6121 Z a y (K.auxDef_10380 60) 100 1
  aux_sym_10025 : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def distExpNnrealDef : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.NnrealCardSumStruct Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.AuxNs6121 (auxDef_9074 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.auxDef_10380 60)) 98 2)
          ∧
    K.level.AuxNs6862 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.auxDef_10380 60

def expNnrealDef_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.NnrealCardSumStruct Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.AuxNs6121 (auxDef_9074 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.auxDef_10380 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * AuxNs4896.aux_sym_10995 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure AuxNs1447 : Prop where
  aux_sym_3841 : K.AuxNs6394
  aux_sym_6509 : K.nnrealCardSumDef
  aux_sym_5227 : K.distExpNnrealDef
  aux_sym_9234 : K.expNnrealDef_3

end AuxNs3387

def auxDef_3556 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def finsetDef_365 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => auxDef_3556 J t Q + i * (J / (Q : ℝ) ^ 13))

def auxDef_13504 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    AuxNs3387 d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  aux_sym_6269 := t ^ 2
  fld_228 := auxDef_3556 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure AuxNs940 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs2854 d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : CardStruct S b J t
  aux_sym_7269 : LogStruct7 n b C S.aux_sym_9884 J t
  fld_374 : 100 ≤ Q
  aux_sym_974 : 0 < n
  aux_sym_9024 : n ≤ Q
  fld_360 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = finsetDef_365 J t Q

end aux_sym_4781.AuxStruct286
