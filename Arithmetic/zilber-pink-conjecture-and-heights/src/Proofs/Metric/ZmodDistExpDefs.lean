import Proofs.Metric.DistExpNnrealDefs
import Proofs.Measure.MeasureMatrixFilter24

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure AuxNs38 (K : aux_sym_190 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  fld_1694 : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (aux_sym_788 dep) ≤ K.Q

def aux_sym_6278 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_step_6043
variable (K : aux_sym_190 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev aux_sym_404 : Type := aux_sym_788 dep × Fin (K.Q ^ 13 + 1)
abbrev aux_sym_6119 : Type := aux_sym_404 K dep ⊕ AuxStruct196 dep
def aux_sym_74 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def aux_decl_713 (β : aux_sym_788 dep) : ℕ → aux_sym_6119 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def aux_decl_53 : aux_sym_6119 K dep → ℝ
  | .inl x => K.aux_sym_1296 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.aux_sym_1296
  | .inr (_, true) => K.aux_sym_10236
def aux_sym_10625 (x : aux_sym_404 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1.1) then aux_sym_6278 (G.aux_sym_788.aux_decl_404 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def aux_decl_275 : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl x, j) => aux_sym_10625 K dep τ (x, j)
  | (.inr _, _) => 0
def aux_sym_7430 : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl x, j) => aux_sym_10625 K dep τ (x, j)
  | (.inr (β, false), j) => aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) 0 j
  | (.inr (_, true), _) => 0
def aux_sym_363 : AuxStruct196 dep → aux_sym_6119 K dep
  | (β, false) => aux_decl_713 K dep β (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β))
  | (β, true) => .inr (β, true)
def aux_sym_5344 (ω : ι → ℝ≥0) : AuxStruct196 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β) then aux_sym_6278 (G.aux_sym_788.aux_decl_404 β) (aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β)) j else 0
  | ((_, false), _) => 0
def nnrealDef_177 (ω : ι → ℝ≥0) : aux_sym_6119 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => aux_sym_5344 K dep τ ω (x, j)
def aux_sym_3809 (u : ℤ) (v : aux_sym_6119 K dep → ℤ) : aux_sym_6119 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (aux_decl_713 K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def aux_sym_7287 (z : ι → ℤ) : (aux_sym_6119 K dep → ℤ) → aux_sym_6119 K dep → ℤ :=
  aux_sym_7135 (fun β : aux_sym_788 dep => aux_sym_363 K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.aux_sym_788.aux_sym_73 β)
def auxDef_13614 (y : ι → ℤ) : (aux_sym_6119 K dep → ℤ) → aux_sym_6119 K dep → ℤ :=
  aux_sym_7135 (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true)) fun β => y (G.aux_sym_788.aux_sym_73 β)

structure AuxNs62 where
  I : Finset aux_sym_247
  I' : Finset aux_sym_247
  Z : aux_sym_6119 K dep → auxDef_263
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  aux_sym_9193 : Disjoint I I'
  fld_878 : ∀ x, DependsOn (Z (.inl x)) (I : Set aux_sym_247)
  fld_2982 : ∀ x, DependsOn (Z (.inr x)) (I' : Set aux_sym_247)
  aux_sym_662 : AuxNs6477 Z (aux_decl_53 K dep) 0
  fld_1525 : AuxNs6477 (Z ∘ aux_sym_363 K dep τ) (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) 0
  aux_sym_4390 : K.aux_sym_8586 (Z ∘ Sum.inl) (aux_sym_10625 K dep τ) y₀ (K.aux_sym_5656 60) 100 1
  fld_1797 : K.aux_sym_8586 Z (aux_decl_275 K dep τ) y₀ (K.aux_sym_5656 60) 100 1
  aux_sym_4476 : K.AuxNs3690 yp ∧ K.aux_sym_8586 Z (aux_sym_7430 K dep τ) yp (K.aux_sym_5656 60) 100 1
  fld_2 : ∀ ω, K.aux_sym_8586 (Z ∘ aux_sym_363 K dep τ) (aux_sym_5344 K dep τ ω) (Θ ω) (K.aux_sym_5656 60) 100 1
  fld_2411 : ∀ ω, K.aux_sym_8586 Z (nnrealDef_177 K dep τ ω) (Θ ω) (K.aux_sym_5656 60) 100 1
variable {K dep τ}
def AuxNs62.F (R : AuxNs62 K dep τ) : AuxStruct196 dep → auxDef_263 := R.Z ∘ aux_sym_363 K dep τ
def AuxNs62.aux_sym_283 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).aux_sym_344 ((m : ℝ≥0) • R.y₀)
def AuxNs62.aux_sym_8456 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).aux_sym_344 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure aux_sym_8606 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.aux_sym_10236
  step : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ aux_sym_74 K τ (G.aux_sym_788.aux_sym_73 β) → aux_sym_8306 (A := A) (q := q) R.Z ((A.pl q).aux_sym_344 ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (aux_decl_713 K dep β (i + 1)) (v (aux_decl_713 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (aux_decl_713 K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.aux_sym_5656 59)
def AuxNs62.AuxNs259 (R : AuxNs62 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.aux_sym_139 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def AuxNs62.auxDef_5240 (R : AuxNs62 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  aux_sym_8306 R.Z (R.aux_sym_283 q m) (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end h_step_6043

section Laws
variable (K : aux_sym_190 d n) {dep : ι → ℕ} (q : Nat.Primes) (aux_sym_9930 : ι → ℕ) (Λ : A.X q) (F : AuxStruct196 dep → auxDef_263)
def expDef_79 (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def auxDef_12699 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ aux_sym_9930 l
def distLogDef : Prop := Real.log (q : ℕ) * dist Λ AuxNs423.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def auxDef_10952 : Prop := ∀ (y : A.M.F) (e : ℝ), K.aux_sym_7899 y → 0 ≤ e → AuxNs96.auxDef_12039 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -logDef_120 d q Λ y ≤ K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.aux_sym_5656 40 * K.J
def logNnrealDef_2 (aux_sym_10777 : AuxStruct196 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.aux_sym_8586 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  N * (K.aux_decl_372 aux_sym_10777 (G.wt dep s t) - K.aux_sym_5656 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def distLogDef_3 : Prop := ∀ z, auxDef_12699 K q aux_sym_9930 z →
  ∃ h : aux_sym_4202, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.aux_sym_5656 10 * K.J ∧ aux_sym_10349 (auxDef_1178 h F) (G.aux_sym_53 dep z F) K.π
def distLogNnrealDef_3 (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.aux_sym_8586 F (G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) x (K.aux_sym_5656 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (aux_sym_2804 x.aux_sym_2728 + K.aux_sym_5656 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728 - K.aux_sym_5656 10 * K.J * aux_sym_2804 v.aux_sym_2728 ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure AuxNs97 (K : aux_sym_190 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : AuxStruct196 dep → auxDef_263
  aux_sym_10777 : AuxStruct196 dep → ℝ
  aux_sym_9930 : ι → ℕ
  mv : (ι → ℤ) → aux_sym_4202
  mem : q ∈ K.S.W
  aux_sym_10069 : (A.pl q).aux_sym_10069 Λ = 0
  aux_sym_662 : AuxNs6477 F aux_sym_10777 0
  size : ∀ α, aux_sym_10777 α ∈ K.S.sizes ∧ K.aux_sym_10236 ≤ aux_sym_10777 α
  aux_sym_10411 : ∀ β, aux_sym_10777 (β, true) + K.aux_sym_10236 ≤ aux_sym_10777 (β, false)
  aux_sym_4537 : ∀ l, τ l * K.J ≤ aux_sym_9930 l * Real.log (q : ℕ) ∧ aux_sym_9930 l * Real.log (q : ℕ) ≤ 2 * K.J
  aux_sym_4690 : mv 0 = 1
  fld_1858 : ∀ z, expDef_79 K q aux_sym_9930 z → aux_sym_10349 (auxDef_1178 (mv z) F) (G.aux_sym_53 dep z F) K.π
  aux_sym_10973 : distLogDef K q Λ
  top : auxDef_10952 K q Λ F
  aux_sym_5421 : logNnrealDef_2 K q Λ F aux_sym_10777
  small : distLogDef_3 K q aux_sym_9930 Λ F

def aux_decl_774 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (aux_sym_9930 : ι → ℕ) (z : ι → ℤ) (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) : AuxStruct196 dep → aux_sym_1797 → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * E (β, true) ω
abbrev auxDef_1434 (A : aux_sym_279) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def nnrealDef_157 {dep : ι → ℕ} (s t : aux_sym_788 dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace AuxNs97
variable {K : aux_sym_190 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)
abbrev aux_sym_7570 (z : ι → ℤ) : Prop := expDef_79 K a.q a.aux_sym_9930 z
def nnrealDef_178 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).aux_sym_10069 p = 0 ∧ distLogNnrealDef_3 K a.q a.Λ a.F ω p ∧
  ∀ z, a.aux_sym_7570 z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.aux_sym_5656 10 * K.J
def AuxNs149 (x : G.AuxNs470 dep (ι → ℤ)) : Prop := a.aux_sym_7570 x.y ∧ nnrealDef_157 x.s x.t
def auxDef_140 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := AuxNs3026 d a.q (a.mv z • a.Λ) T
def aux_sym_4865 (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ) : auxDef_1434 A n (AuxStruct196 dep) :=
  fun P E => (K.S.ζ' P (aux_decl_774 a.q a.aux_sym_9930 z E) (G.wt dep s t)).step b
def AuxNs915 (T : A.M.Sub Unit) (U : auxDef_1434 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.AuxNs457 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.AuxNs6603 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, zmodDef_125 ((P : ℕ) ^ n) a.F E (90 * K.π) → AuxStruct315.aux_decl_247 (A.red P T) (U P E) ≤ ϱ
def auxDef_594 (U : auxDef_1434 A n (AuxStruct196 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, AuxNs2909 (fun ω α => E α ω) →
  ∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure AuxNs3819 where
  x : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → A.M.F
  aux_sym_5807 : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.AuxNs1526 (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.AuxNs3690 (x s t) ∧ K.aux_sym_8586 a.F (G.wt dep s t) (x s t) (K.aux_sym_5656 60) 100 1 ∧
    d.D (x s t) ≤ K.aux_decl_372 a.aux_sym_10777 (G.wt dep s t) + K.aux_sym_5656 60 * K.lam * K.J ∧ aux_sym_2804 (x s t).aux_sym_2728 ≤ K.Q * K.lam ∧
    logDef_120 d a.q a.Λ (x s t) ≤ 2 * K.aux_sym_5656 9 * K.lam * K.J
  aux_sym_3054 : ∀ s t b, b * K.sig ≤ aux_sym_5807 s t b ∧ aux_sym_5807 s t b ≤ b * K.sig + 2 * K.aux_sym_5656 4
  aux_sym_10867 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.aux_sym_5656 4 * K.J) ≤ AuxNs3026 d a.q a.Λ ((x s t).step (aux_sym_5807 s t b))
variable {a}
def AuxNs3819.val (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → ℤ)) : A.M.Sub Unit :=
  aux_decl_657 A (a.mv x.y) ((V.x x.s x.t).step (V.aux_sym_5807 x.s x.t x.β))
def AuxNs3819.aux_sym_3124 (V : a.AuxNs3819) (x : G.AuxNs470 dep (ι → ℤ)) : auxDef_1434 A n (AuxStruct196 dep) := a.aux_sym_4865 x.y x.s x.t (V.aux_sym_5807 x.s x.t x.β)
end AuxNs97

end aux_sym_5167.E.AuxStruct286
