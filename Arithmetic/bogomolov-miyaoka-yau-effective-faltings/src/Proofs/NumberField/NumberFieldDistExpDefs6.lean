import Proofs.Metric.ZmodDistNnreal4
import Proofs.NumberField.NumberFieldKaehlerMvpoly5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 aux_sym_7135 AuxNs163)
open aux_sym_5167.E.AuxStruct286 (aux_sym_6278 nnrealDef_157)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

structure aux_sym_190 (A : AuxStruct6) (n : ℕ) where
  S : AuxNs218 A n
  r : ℕ
  mon : Finset (Fin r) → A.AuxStruct4
  fld_1778 : mon ∅ = 1
  x : ℝ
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
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class AuxNs75 (σ : Type) where
  int : σ → Bool
def aux_sym_8306 {X : Type} [MetricSpace X] [MulAction aux_sym_4202 X] {σ : Type} [Fintype σ] (Z : σ → auxDef_263) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : aux_sym_4202, aux_sym_10349 (auxDef_1178 g Z) (aux_sym_387 φ Z) p ∧ dist (g • pt) pt ≤ δ
def finsetDef_372 {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def auxDef_2226 {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def finsetSumDef_120 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace aux_sym_190
variable {A : AuxStruct6} {n : ℕ} (K : aux_sym_190 A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def aux_sym_5656 (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.AuxStruct4 := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.AuxStruct4 := ∑ I, (c I : A.AuxStruct4) * K.mon I
def aux_sym_6674 (σ : Type) [DecidableEq σ] [AuxNs75 σ] (α : σ) (l : σ × K.C) : A.AuxStruct4 := if l.1 = α then K.row (AuxNs75.int α) l.2 else 0
def aux_sym_90 (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def aux_decl_311 {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.aux_sym_10236 (z l.1 - K.aux_sym_90 l.2)
def AuxNs32 (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.aux_sym_10236) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.aux_sym_1296 + i * K.L
def aux_sym_7415 (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.aux_sym_90 I else -3 * K.J
def AuxNs1457 (c : ℕ) (y : A.M.F) : Prop := A.AuxNs12 (c * K.ρ) (c * K.D₀) y
def AuxNs3690 (y : A.M.F) : Prop := A.AuxNs12 K.ρ₀ K.D₁ y
def aux_sym_7899 (y : A.M.F) : Prop := A.AuxNs12 (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def aux_sym_8586 {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → auxDef_263) (w : σ → 𝒜 → A.AuxStruct4) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.AuxNs1457 c y ∧ K.S.AuxNs5071 Z w a y e (i * K.π) (c * K.μ)
def aux_decl_372 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, AuxNs1028.aux_sym_127 n K.S.κ (fun j => a (α, j)) * z α

structure AuxNs2514 : Prop where
  fld_374 : 100 ≤ K.Q
  aux_sym_974 : 0 < n
  aux_sym_9024 : n ≤ K.Q
  aux_sym_1946 : (K.Q : ℝ) ^ 60 ≤ K.J
  aux_sym_6560 : (K.Q : ℝ) ^ 60 ≤ K.lam
  aux_sym_10288 : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.aux_sym_79 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  aux_sym_9945 : K.S.aux_sym_9945 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.aux_sym_4644 ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.aux_sym_9049 ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  aux_sym_5341 : 0 ≤ K.S.aux_sym_5341 ∧ (K.Q : ℝ) ^ 20 * K.S.aux_sym_5341 ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  aux_sym_7415 : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  aux_sym_10912 : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.aux_sym_8911 - K.aux_sym_10236) ≤ K.π
  aux_sym_9445 : 1 ≤ K.aux_sym_10236 ∧ 0 ≤ K.S.aux_sym_8911 ∧ K.aux_sym_10236 + K.S.aux_sym_8911 ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.aux_sym_10236 ≤ K.aux_sym_1296 ∧ K.aux_sym_1296 ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  aux_sym_3054 : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.aux_sym_10236 ∧
    aux_sym_10964 K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  aux_sym_5339 : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.aux_sym_5656 60
  field : aux_sym_9469 A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, aux_sym_2211 (K.mon I) ≤ K.aux_sym_90 I
  flat : 3 * K.x ≤ numberFieldFinrankLogDef_47 n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def auxDef_13466 : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → auxDef_263), K.AuxNs32 b z →
  AuxNs6477 V (fun I => max K.aux_sym_10236 (z - K.aux_sym_90 I)) 0 →
  ∃ y, A.AuxNs12 K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.aux_sym_5656 90 * K.lam * K.J) y ∧
    K.S.AuxNs5071 V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.aux_sym_5656 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def expDef_45 : Prop := ∀ (y : A.AuxStruct4) (z : ℝ), auxDef_11231 n y → aux_sym_2211 y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.AuxNs2514
  one : K.auxDef_13466
  fld_2961 : K.expDef_45
end aux_sym_190

variable {A : AuxStruct6} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : AuxNs75 (AuxStruct196 dep) := ⟨Prod.snd⟩
structure AuxNs38 (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  fld_1694 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (aux_sym_788 dep) ≤ K.Q

section h_step_6043
variable (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev aux_sym_404 : Type := aux_sym_788 dep × Fin (K.Q ^ 13 + 1)
abbrev aux_sym_6119 : Type := aux_sym_404 K dep ⊕ AuxStruct196 dep
def aux_sym_74 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (aux_sym_74 K τ l) K.r₀
def aux_decl_713 (β : aux_sym_788 dep) : ℕ → aux_sym_6119 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.aux_sym_788.aux_sym_73 β) - (i + 1)))
def aux_decl_53 : aux_sym_6119 K dep → ℝ
  | .inl x => K.aux_sym_1296 + ((top K τ (G.aux_sym_788.aux_sym_73 x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.aux_sym_1296
  | .inr (_, true) => K.aux_sym_10236
def aux_sym_10625 (x : aux_sym_404 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.aux_sym_788.aux_sym_73 x.1.1) then aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1.1) (top K τ (G.aux_sym_788.aux_sym_73 x.1.1) - x.1.2) x.2 else 0
def aux_decl_275 : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl x, j) => aux_sym_10625 K dep τ (x, j)
  | (.inr _, _) => 0
def aux_sym_7430 : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl x, j) => aux_sym_10625 K dep τ (x, j)
  | (.inr (β, false), j) => aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) 0 j
  | (.inr (_, true), _) => 0
def aux_sym_363 : AuxStruct196 dep → aux_sym_6119 K dep
  | (β, false) => aux_decl_713 K dep τ β (top K τ (G.aux_sym_788.aux_sym_73 β))
  | (β, true) => .inr (β, true)
def aux_sym_5344 (ω : ι → ℝ≥0) : AuxStruct196 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β) then aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) j else 0
  | ((_, false), _) => 0
def nnrealDef_177 (ω : ι → ℝ≥0) : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => aux_sym_5344 K dep τ ω (x, j)
def aux_sym_3809 (u : ℤ) (v : aux_sym_6119 K dep → ℤ) : aux_sym_6119 K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.aux_sym_788.aux_sym_73 x.1) then ∑ k ∈ Finset.range (top K τ (G.aux_sym_788.aux_sym_73 x.1) - x.2 + 1),
      u ^ (top K τ (G.aux_sym_788.aux_sym_73 x.1) - x.2 - k) * v (aux_decl_713 K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : AuxNs75 (aux_sym_404 K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : AuxNs75 (aux_sym_6119 K dep) := ⟨Sum.elim AuxNs75.int fun _ => true⟩
def aux_sym_7287 (z : ι → K.C → ℤ) : (aux_sym_6119 K dep × K.C → ℤ) → aux_sym_6119 K dep × K.C → ℤ :=
  finsetSumDef_120 (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.aux_sym_788.aux_sym_73 β)
def auxDef_13614 (y : ι → K.C → ℤ) : (aux_sym_6119 K dep × K.C → ℤ) → aux_sym_6119 K dep × K.C → ℤ :=
  finsetSumDef_120 (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true)) fun β => y (G.aux_sym_788.aux_sym_73 β)
def auxDef_1630 (z : ι → K.C → ℤ) : (AuxStruct196 dep × K.C → ℤ) → AuxStruct196 dep × K.C → ℤ :=
  finsetSumDef_120 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) (fun β => (β, true)) fun β => z (G.aux_sym_788.aux_sym_73 β)
def auxDef_5215 (z : ι → K.C → ℤ) : AuxStruct196 dep → AuxStruct196 dep × K.C → A.AuxStruct4 := G.aux_sym_53 dep (fun l => K.val (z l)) (K.aux_sym_6674 (AuxStruct196 dep))

structure AuxNs62 where
  I₀ : Finset aux_sym_247
  I : Finset aux_sym_247
  I' : Finset aux_sym_247
  Z : aux_sym_6119 K dep × K.C → auxDef_263
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → aux_sym_4202
  aux_sym_9193 : Disjoint I I'
  fld_878 : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set aux_sym_247)
  fld_2982 : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set aux_sym_247)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set aux_sym_247)) ∧ ∀ l, AuxNs5301 I₀ (h l)
  aux_sym_662 : AuxNs6477 Z (K.aux_decl_311 (aux_decl_53 K dep τ)) 0
  fld_1525 : AuxNs6477 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (K.aux_decl_311 (aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ)) 0
  aux_sym_4390 : K.aux_sym_8586 (Z ∘ Prod.map Sum.inl id) (K.aux_sym_6674 (aux_sym_404 K dep)) (aux_sym_10625 K dep τ) y₀ (K.aux_sym_5656 60) 100 1
  fld_1797 : K.aux_sym_8586 Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ (K.aux_sym_5656 60) 100 1
  aux_sym_4476 : K.AuxNs3690 yp ∧ K.aux_sym_8586 Z (K.aux_sym_6674 _) (aux_sym_7430 K dep τ) yp (K.aux_sym_5656 60) 100 1
  fld_2 : ∀ ω, K.aux_sym_8586 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (K.aux_sym_6674 (AuxStruct196 dep)) (aux_sym_5344 K dep τ ω) (Θ ω) (K.aux_sym_5656 60) 100 1
  fld_2411 : ∀ ω, K.aux_sym_8586 Z (K.aux_sym_6674 _) (nnrealDef_177 K dep τ ω) (Θ ω) (K.aux_sym_5656 60) 100 1
  aux_sym_5050 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.AuxNs1457 (K.Q ^ 43) (U l) ∧
    aux_sym_2804 (U l).aux_sym_2728 ≤ √2 ^ l * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 + 2 ^ l * (2 * K.aux_sym_5656 60)
variable {K dep τ}
def AuxNs62.F (R : AuxNs62 K dep τ) : AuxStruct196 dep × K.C → auxDef_263 := R.Z ∘ Prod.map (aux_sym_363 K dep τ) id
def AuxNs62.aux_sym_283 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.y₀)
def AuxNs62.aux_sym_8456 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure aux_sym_8606 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.aux_sym_10236
  step : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ top K τ (G.aux_sym_788.aux_sym_73 β) → aux_sym_8306 (X := A.X q) R.Z ((A.aux_sym_68 q).aux_sym_344 ((m : ℝ≥0) • R.yp))
    (finsetDef_372 (auxDef_2226 (aux_decl_713 K dep τ β (i + 1)) (aux_decl_713 K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59)
  merge : ∀ l < K.j₀, A.B.aux_sym_139 q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.aux_sym_139 q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def AuxNs62.AuxNs259 (R : AuxNs62 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.aux_sym_139 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def AuxNs62.auxDef_5240 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  aux_sym_8306 R.Z (R.aux_sym_283 q m) (finsetDef_372 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_step_6043

section Laws
variable (K : aux_sym_190 A n) {dep : ι → ℕ} (q : Nat.Primes) (aux_sym_9930 : ι → ℕ) (Λ : A.X q) (F : AuxStruct196 dep × K.C → auxDef_263)
def expDef_79 (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ aux_sym_9930 l * Real.exp (K.aux_sym_7415 (aux_sym_9930 l * Real.log (q : ℕ)) I))
def auxDef_12699 (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.aux_sym_7415 (aux_sym_9930 l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ aux_sym_9930 l
def distLogDef : Prop := Real.log (q : ℕ) * dist Λ AuxNs423.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def auxDef_10952 : Prop := ∀ (y : A.M.F) (e : ℝ), K.aux_sym_7899 y → 0 ≤ e → K.S.auxDef_12039 F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.logDef_120 q Λ y ≤ K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.aux_sym_5656 40 * K.J
def logNnrealDef_2 (aux_sym_10777 : AuxStruct196 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.aux_sym_8586 F (K.aux_sym_6674 (AuxStruct196 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  N * (K.aux_decl_372 aux_sym_10777 (G.wt dep s t) - K.aux_sym_5656 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.aux_sym_68 q).b y Λ
def distLogDef_3 : Prop := ∀ z, auxDef_12699 K q aux_sym_9930 z →
  ∃ h : aux_sym_4202, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.aux_sym_5656 10 * K.J ∧ aux_sym_10349 (auxDef_1178 h F) (aux_sym_387 (auxDef_1630 K dep z) F) K.π
def distLogNnrealDef_3 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.aux_sym_8586 F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) x (K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (aux_sym_2804 x.aux_sym_2728 + K.aux_sym_5656 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.aux_sym_68 q).b v Λ + K.J * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728 - K.aux_sym_5656 10 * K.J * aux_sym_2804 v.aux_sym_2728 ≤ Real.log (q : ℕ) * (A.aux_sym_68 q).b v p
end Laws

structure AuxNs97 (K : aux_sym_190 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : AuxStruct196 dep × K.C → auxDef_263
  aux_sym_10777 : AuxStruct196 dep → ℝ
  aux_sym_9930 : ι → ℕ
  mv : (ι → K.C → ℤ) → aux_sym_4202
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  aux_sym_10069 : (A.aux_sym_68 q).aux_sym_10069 Λ = 0
  aux_sym_662 : AuxNs6477 F (K.aux_decl_311 aux_sym_10777) 0
  size : ∀ α, K.AuxNs32 α.2 (aux_sym_10777 α) ∧ K.aux_sym_10236 ≤ aux_sym_10777 α
  aux_sym_4537 : ∀ l, τ l * K.J ≤ aux_sym_9930 l * Real.log (q : ℕ) ∧ aux_sym_9930 l * Real.log (q : ℕ) ≤ 2 * K.J
  aux_sym_4690 : mv 0 = 1
  fld_1858 : ∀ z, expDef_79 K q aux_sym_9930 2 z → aux_sym_10349 (auxDef_1178 (mv z) F) (aux_sym_387 (auxDef_1630 K dep z) F) K.π
  aux_sym_10973 : distLogDef K q Λ
  top : auxDef_10952 K q Λ F
  aux_sym_5421 : logNnrealDef_2 K q Λ F aux_sym_10777
  small : distLogDef_3 K q aux_sym_9930 Λ F

abbrev auxDef_1434 (K : aux_sym_190 A n) (dep : ι → ℕ) := ∀ P : A.aux_sym_7730, aux_sym_7357 A n P (AuxStruct196 dep × K.C) → (A.aux_sym_81 P).M.Sub Unit
def aux_sym_4865 (K : aux_sym_190 A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ) : auxDef_1434 K dep :=
  fun P E => (K.S.aux_sym_283 (auxDef_5215 K dep z) (G.wt dep s t) P E).step b
def auxDef_594 {K : aux_sym_190 A n} {dep : ι → ℕ} (U : auxDef_1434 K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, AuxNs2909 (fun ω α => E α ω) →
  ∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → ((A.aux_sym_81 P).act.hom h).app Unit (U P E) = U P E

namespace AuxNs97
variable {K : aux_sym_190 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)
abbrev aux_sym_7570 (z : ι → K.C → ℤ) : Prop := expDef_79 K a.q a.aux_sym_9930 1 z
def nnrealDef_178 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.aux_sym_68 a.q).aux_sym_10069 p = 0 ∧ distLogNnrealDef_3 K a.q a.Λ a.F ω p ∧
  ∀ z, a.aux_sym_7570 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.aux_sym_5656 10 * K.J
def AuxNs149 (x : G.AuxNs470 dep (ι → K.C → ℤ)) : Prop := a.aux_sym_7570 x.y ∧ nnrealDef_157 x.s x.t
def auxDef_140 (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.AuxNs3026 a.q (a.mv z • a.Λ) T
def AuxNs915 (T : A.M.Sub Unit) (U : auxDef_1434 K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.AuxNs457 T ∧ -A.aux_sym_377 T + 4 ≤ c * K.D₀ ∧ K.S.AuxNs6603 (c * K.μ) fun P =>
    ∀ E, zmodDef_125 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → AuxStruct315.aux_decl_247 (A.aux_sym_27 P T) (U P E) ≤ ϱ
structure AuxNs3819 where
  x : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → A.M.F
  aux_sym_5807 : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.AuxNs1526 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.AuxNs3690 (x s t) ∧ K.aux_sym_8586 a.F (K.aux_sym_6674 (AuxStruct196 dep)) (G.wt dep s t) (x s t) (K.aux_sym_5656 60) 100 1 ∧
    A.D (x s t) ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 (x s t).aux_sym_2728 ≤ K.Q * K.lam ∧
    A.logDef_120 a.q a.Λ (x s t) ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J
  aux_sym_3054 : ∀ s t b, b * K.sig ≤ aux_sym_5807 s t b ∧ aux_sym_5807 s t b ≤ b * K.sig + 2 * K.aux_sym_5656 4
  aux_sym_10867 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.aux_sym_5656 4 * K.J) ≤ A.AuxNs3026 a.q a.Λ ((x s t).step (aux_sym_5807 s t b))
variable {a}
def AuxNs3819.val (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.aux_decl_657 (a.mv x.y) ((V.x x.s x.t).step (V.aux_sym_5807 x.s x.t x.β))
def AuxNs3819.aux_sym_3124 (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → K.C → ℤ)) : auxDef_1434 K dep := aux_sym_4865 K x.y x.s x.t (V.aux_sym_5807 x.s x.t x.β)
end AuxNs97

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
