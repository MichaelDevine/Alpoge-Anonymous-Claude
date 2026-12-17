import Proofs.Metric.ZmodDistLogDefs
import Proofs.Metric.ZmodDistNnreal3
import Proofs.Finset.LogEnnrealNnreal
import Proofs.Topology.ZmodPrimeTendsto

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

structure aux_sym_190 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  S : AuxNs1460 d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  aux_sym_10236 : ℝ
  aux_sym_1296 : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def aux_sym_387 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263) : τ → auxDef_263 := fun β ω => φ (fun α => Z α ω) β
def aux_sym_7135 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def AuxNs163 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'
def aux_sym_8306 {A : aux_sym_279} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace aux_sym_190
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n)
def lam : ℝ := K.S.lam
def aux_sym_5656 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ'
def AuxNs1457 (c : ℕ) (y : A.M.F) : Prop := A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (c * K.ρ) ∧ d.D y ≤ c * K.D₀
def AuxNs3690 (y : A.M.F) : Prop := aux_sym_10033.AuxNs2652 y K.ρ₀ ∧ d.D y ≤ K.D₁
def aux_sym_7899 (y : A.M.F) : Prop := A.AuxNs1526 y ∧ aux_sym_10033.AuxNs2652 y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀
def aux_sym_8586 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.AuxNs1457 c y ∧ AuxNs5071 K.S Z a y e (i * K.π) (c * K.μ)
def aux_decl_372 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, AuxNs1028.aux_sym_127 n K.S.κ (fun j => a (α, j)) * z α

structure AuxNs2514 : Prop where
  fld_374 : 100 ≤ K.Q
  aux_sym_974 : 0 < n
  aux_sym_9024 : n ≤ K.Q
  aux_sym_1946 : (K.Q : ℝ) ^ 60 ≤ K.J
  aux_sym_6560 : (K.Q : ℝ) ^ 60 ≤ K.lam
  aux_sym_10288 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ K.S.κ' ∧ K.S.κ' ≤ 2 / 5 * K.lam ^ 2
  aux_sym_4936 : 0 ≤ K.S.aux_sym_4936 ∧ K.S.aux_sym_4936 * (K.Q : ℝ) ^ 2 ≤ K.aux_sym_5656 60
  tr : K.S.aux_sym_79 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  aux_sym_9945 : 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.S.aux_sym_4644 ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.S.aux_sym_9049 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  aux_sym_5341 : 0 ≤ K.S.aux_sym_5341 ∧ K.S.aux_sym_5341 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ
  aux_sym_7415 : (K.Q : ℝ) ^ 60 * K.μ < K.S.W.card
  aux_sym_10912 : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.aux_sym_10236) ≤ K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) ≤ K.π
  aux_sym_9445 : 0 ≤ K.aux_sym_10236 ∧ 0 ≤ K.S.aux_sym_8911 ∧ K.aux_sym_10236 + K.S.aux_sym_8911 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.aux_sym_10236 ≤ K.aux_sym_1296 ∧ K.aux_sym_1296 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizes : K.aux_sym_10236 ∈ K.S.sizes ∧ ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.aux_sym_1296 + i * K.L ∈ K.S.sizes
  aux_sym_3054 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def nnrealCardSumDef_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
  (∀ α, z α ∈ K.S.sizes ∧ AuxNs302 (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 → ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
  ∃ y, K.AuxNs3690 y ∧ K.aux_sym_8586 Z a y (K.aux_sym_5656 60) 100 1 ∧ d.D y ≤ K.aux_decl_372 z a + K.aux_sym_5656 60 * K.lam * K.J
structure NnrealCardSumStruct2 {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) : Prop where
  aux_sym_662 : AuxNs6477 Z z 0
  aux_sym_7269 : ∀ δ, K.aux_sym_10236 ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  aux_sym_10411 : z γ + K.aux_sym_10236 ≤ z α
  aux_sym_5339 : K.AuxNs3690 y
  aux_sym_5381 : K.aux_sym_8586 Z a y (K.aux_sym_5656 60) 100 1
  aux_sym_3428 : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)
  sum : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28
def distExpNnrealDef_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.NnrealCardSumStruct2 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J → K.aux_sym_8586 (aux_sym_6009 Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.aux_sym_5656 60)) 98 2) ∧
    K.S.AuxNs6603 K.μ fun q => ∀ m : ℕ, dist ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).aux_sym_344 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.aux_sym_5656 60
def expNnrealDef_8 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_263) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0)
  (y : A.M.F), K.NnrealCardSumStruct2 Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.aux_sym_8586 (aux_sym_6009 Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s) (K.k * (2 * K.aux_sym_5656 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * AuxNs1675.logSumDef_29 A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤ K.k * d.D y - d.D (h 0) + K.J
structure Std : Prop where
  num : K.AuxNs2514
  aux_sym_6667 : K.nnrealCardSumDef_6
  step : K.distExpNnrealDef_2
  con : K.expNnrealDef_8
end aux_sym_190

def auxDef_3739 (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2
open Classical in
def finsetDef_304 (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image fun i : ℕ => auxDef_3739 J t Q + i * (J / (Q : ℝ) ^ 13))
def auxDef_14240 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b : ℕ) (J t : ℝ) (Q : ℕ) : aux_sym_190 d n where
  S := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  aux_sym_10236 := t ^ 2
  aux_sym_1296 := auxDef_3739 J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122
structure AuxStruct28 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (S : AuxNs1460 d n) (b C : ℕ) (J t : ℝ) (Q : ℕ) : Prop where
  num : aux_sym_25 S b J t
  aux_sym_7269 : aux_sym_6058 n b C S.c₀ J t
  fld_374 : 100 ≤ Q
  aux_sym_974 : 0 < n
  aux_sym_9024 : n ≤ Q
  fld_360 : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = finsetDef_304 J t Q

end aux_sym_5167.E.AuxStruct286
