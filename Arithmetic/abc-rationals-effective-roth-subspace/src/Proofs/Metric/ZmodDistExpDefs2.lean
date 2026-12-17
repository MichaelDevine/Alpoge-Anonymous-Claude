import Proofs.Metric.TraceDistExpDefs
import Proofs.Measure.MeasureFilterDist
import Proofs.Metric.CoprimeDistLog2
import Proofs.Metric.ZmodDistSqrt2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure NnrealCardStruct (K : AuxNs3387 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  fld_103 : ∀ l, 0 < dep l ∧ dep l ≤ n
  aux_sym_9139 : ∀ l, τ l ≤ 1
  card_fld_6 : Fintype.card (aux_sym_788 dep) ≤ K.Q

def nnrealDef_150 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section h_step_6043
variable (K : AuxNs3387 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev auxDef_7075 : Type := aux_sym_788 dep × Fin (K.Q ^ 13 + 1)

abbrev auxDef_689 : Type := auxDef_7075 K dep ⊕ AuxStruct196 dep

def auxDef_2913 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def aux_decl_713 (β : aux_sym_788 dep) : ℕ → auxDef_689 K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def auxDef_10393 : auxDef_689 K dep → ℝ
  | .inl x => K.fld_228 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.auxDef_12364
  | .inr (_, false) => K.fld_228
  | .inr (_, true) => K.aux_sym_6269

def nnrealDef_134 (x : auxDef_7075 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 x.1.1) then
    nnrealDef_150 (G.aux_sym_788.aux_decl_404 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def nnrealDef_115 : auxDef_689 K dep × Fin n → ℝ≥0
  | (.inl x, j) => nnrealDef_134 K dep τ (x, j)
  | (.inr _, _) => 0

def nnrealDef_167 : auxDef_689 K dep × Fin n → ℝ≥0
  | (.inl x, j) => nnrealDef_134 K dep τ (x, j)
  | (.inr (β, false), j) => nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) 0 j
  | (.inr (_, true), _) => 0

def auxDef_11022 : AuxStruct196 dep → auxDef_689 K dep
  | (β, false) => aux_decl_713 K dep β (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β))
  | (β, true) => .inr (β, true)

def nnrealDef_117 (ω : ι → ℝ≥0) : AuxStruct196 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.aux_sym_788.aux_sym_73 β) = τ (G.aux_sym_788.aux_sym_73 β) then nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) (auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) j
    else 0
  | ((_, false), _) => 0

def nnrealDef_173 (ω : ι → ℝ≥0) : auxDef_689 K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => nnrealDef_117 K dep τ ω (x, j)

def aux_sym_1233 (u : ℤ) (v : auxDef_689 K dep → ℤ) : auxDef_689 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (aux_decl_713 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def auxDef_7645 (z : ι → ℤ) : (auxDef_689 K dep → ℤ) → auxDef_689 K dep → ℤ :=
  aux_sym_6676 (fun β : aux_sym_788 dep => auxDef_11022 K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.aux_sym_788.aux_sym_73 β)

def auxDef_10358 (y : ι → ℤ) : (auxDef_689 K dep → ℤ) → auxDef_689 K dep → ℤ :=
  aux_sym_6676 (fun β : aux_sym_788 dep => (Sum.inr (β, false) : auxDef_689 K dep)) (fun β => .inr (β, true))
    fun β => y (G.aux_sym_788.aux_sym_73 β)

structure aux_sym_4113 where
  I : Finset aux_sym_247
  I' : Finset aux_sym_247
  Z : auxDef_689 K dep → auxDef_3536
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  aux_sym_9193 : Disjoint I I'
  fld_878 : ∀ x, DependsOn (Z (.inl x)) (I : Set aux_sym_247)
  fld_2982 : ∀ x, DependsOn (Z (.inr x)) (I' : Set aux_sym_247)
  aux_sym_662 : measureDef_6 Z (auxDef_10393 K dep) 0
  fld_1525 : measureDef_6 (Z ∘ auxDef_11022 K dep τ) (auxDef_10393 K dep ∘ auxDef_11022 K dep τ) 0
  aux_sym_4390 : K.AuxNs6121 (Z ∘ Sum.inl) (nnrealDef_134 K dep τ) y₀ (K.auxDef_10380 60) 100 1
  fld_1797 : K.AuxNs6121 Z (nnrealDef_115 K dep τ) y₀ (K.auxDef_10380 60) 100 1
  aux_sym_4476 : K.AuxNs1034 yp ∧ K.AuxNs6121 Z (nnrealDef_167 K dep τ) yp (K.auxDef_10380 60) 100 1
  fld_2 : ∀ ω, K.AuxNs6121 (Z ∘ auxDef_11022 K dep τ) (nnrealDef_117 K dep τ ω) (Θ ω) (K.auxDef_10380 60) 100 1
  fld_2411 : ∀ ω, K.AuxNs6121 Z (nnrealDef_173 K dep τ ω) (Θ ω) (K.auxDef_10380 60) 100 1

variable {K dep τ}

def aux_sym_4113.aux_sym_288 (R : aux_sym_4113 K dep τ) : AuxStruct196 dep → auxDef_3536 := R.Z ∘ auxDef_11022 K dep τ

def aux_sym_4113.aux_decl_422 (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).aux_sym_344 ((m : ℝ≥0) • R.y₀)

def aux_sym_4113.nnrealDef_83 (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).aux_sym_344 ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure AuxNs2605 (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.aux_sym_5528
  pos : 0 < m
  lo : K.auxDef_12364 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.auxDef_12364 - K.aux_sym_6269
  step : ∀ (β : aux_sym_788 dep) (i : ℕ), i + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β) →
    AuxNs1235 (A := A) (q := q) R.Z ((A.pl q).aux_sym_344 ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (aux_decl_713 K dep β (i + 1))
        (v (aux_decl_713 K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (aux_decl_713 K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.auxDef_10380 59)

def aux_sym_4113.nnrealDef_107 (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.aux_sym_139 q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def aux_sym_4113.auxDef_6778 (R : aux_sym_4113 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  AuxNs1235 R.Z (R.aux_decl_422 q m) (aux_sym_1233 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.auxDef_482))

end h_step_6043

section Laws
variable (K : AuxNs3387 d n) {dep : ι → ℕ} (q : Nat.Primes) (aux_sym_9930 : ι → ℕ) (Λ : A.X q)
  (F : AuxStruct196 dep → auxDef_3536)

def expDef_83 (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def expDef_76 (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ aux_sym_9930 l

def distLogDef_7 : Prop := Real.log (q : ℕ) * dist Λ AuxNs423.o ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J

def auxDef_5690 : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.AuxNs3167 y → 0 ≤ e →
    AuxNs114.auxDef_12039 K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -AuxNs4466.logDef_98 d q Λ y ≤ K.auxDef_10380 10 * K.J * aux_sym_2804 y.aux_sym_2728 + (K.Q : ℝ) ^ 11 *
        K.auxDef_482 * K.J * e +
      K.auxDef_10380 40 * K.J

def logNnrealDef_2 (aux_sym_10777 : AuxStruct196 dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.AuxNs6121 F ((N : ℝ≥0) • G.wt dep s t) y (N * K.auxDef_10380 50) 10 (K.Q ^ 10) →
    N * (K.auxDef_8140 aux_sym_10777 (G.wt dep s t) - K.auxDef_10380 9 * K.auxDef_482 * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def distLogDef_5 : Prop :=
  ∀ z, expDef_76 K q aux_sym_9930 z → ∃ h : aux_sym_4202,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.auxDef_10380 10 * K.J ∧ auxDef_8549 (auxDef_14037 h F) (G.aux_sym_53 dep z
        F) K.π

def distLogNnrealDef_2 (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.AuxNs6121 F (G.wt dep 0 fun β => ω (G.aux_sym_788.aux_sym_73 β)) x (K.auxDef_10380 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (aux_sym_2804 x.aux_sym_2728 + K.auxDef_10380 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * aux_sym_6129 v.aux_sym_2728 x.aux_sym_2728 - K.auxDef_10380 10 * K.J * aux_sym_2804 v.aux_sym_2728 ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure AuxNs97 (K : AuxNs3387 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : AuxStruct196 dep → auxDef_3536
  aux_sym_7746 : AuxStruct196 dep → ℝ
  fld_2222 : ι → ℕ
  move : (ι → ℤ) → aux_sym_4202
  mem : q ∈ K.level.aux_sym_5528
  aux_sym_10069 : (A.pl q).aux_sym_10069 Λ = 0
  aux_sym_662 : measureDef_6 frame aux_sym_7746 0
  size : ∀ α, aux_sym_7746 α ∈ K.level.sizes ∧ K.aux_sym_6269 ≤ aux_sym_7746 α
  aux_sym_10411 : ∀ β, aux_sym_7746 (β, true) + K.aux_sym_6269 ≤ aux_sym_7746 (β, false)
  log_fld_34 : ∀ l, τ l * K.J ≤ fld_2222 l * Real.log (q : ℕ) ∧
    fld_2222 l * Real.log (q : ℕ) ≤ 2 * K.J
  aux_sym_10017 : move 0 = 1
  aux_sym_3615 : ∀ z, expDef_83 K q fld_2222 z →
    auxDef_8549 (auxDef_14037 (move z) frame) (G.aux_sym_53 dep z frame) K.π
  aux_sym_10973 : distLogDef_7 K q Λ
  top : auxDef_5690 K q Λ frame
  aux_sym_5421 : logNnrealDef_2 K q Λ frame aux_sym_7746
  small : distLogDef_5 K q fld_2222 Λ frame

def zmodDef_266 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (aux_sym_9930 : ι → ℕ) (z : ι → ℤ)
    (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) : AuxStruct196 dep → aux_sym_1797 → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.aux_sym_788.aux_sym_73 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 β) * E (β, true) ω

abbrev zmodDef_171 (A : aux_sym_279) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def nnrealDef_17 {dep : ι → ℕ} (s t : aux_sym_788 dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace AuxNs97
variable {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)

abbrev AuxNs331 (z : ι → ℤ) : Prop := expDef_83 K a.q a.fld_2222 z

def distLogNnrealDef_6 (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).aux_sym_10069 p = 0 ∧ distLogNnrealDef_2 K a.q a.Λ a.frame ω p ∧
    ∀ z, a.AuxNs331 z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.auxDef_10380 10 * K.J

def auxDef_10619 (x : G.AuxNs470 dep (ι → ℤ)) : Prop := a.AuxNs331 x.y ∧ nnrealDef_17 x.s x.t

def auxDef_9464 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := AuxNs4466.auxDef_9464 d a.q (a.move z •
    a.Λ) T

def nnrealDef_164 (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (b : ℝ) : zmodDef_171 A n (AuxStruct196 dep) :=
  fun P E => (K.level.fld_1627 P (zmodDef_266 a.q a.fld_2222 z E) (G.wt dep s t)).step b

def AuxNs1308 (T : A.M.Sub Unit) (U : zmodDef_171 A n (AuxStruct196 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.AuxNs457 T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.AuxNs6862 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, AuxNs2068 ((P : ℕ) ^ n) a.frame E (90 * K.π) → AuxStruct315.aux_decl_247 (A.red P T) (U P E) ≤ ϱ

def auxDef_6700 (U : zmodDef_171 A n (AuxStruct196 dep)) : Prop :=
  ∀ P ∈ K.level.aux_sym_5528, P ≠ a.q → ∀ E, AuxNs2909 (fun ω α => E α ω) →
    ∀ h : aux_sym_4202, (∀ α, aux_decl_574 h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure AuxNs117 where
  rep : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → A.M.F
  level : (aux_sym_788 dep → ℝ≥0) → (aux_sym_788 dep → ℝ≥0) → ℝ → ℤ
  fld_1060 : ∀ s t, A.AuxNs1526 (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.AuxNs1034 (rep s t) ∧
    K.AuxNs6121 a.frame (G.wt dep s t) (rep s t) (K.auxDef_10380 60) 100 1 ∧
    d.D (rep s t) ≤
      K.auxDef_8140 a.aux_sym_7746 (G.wt dep s t) + K.auxDef_10380 60 * K.auxDef_482 * K.J ∧
    aux_sym_2804 (rep s t).aux_sym_2728 ≤ K.Q * K.auxDef_482 ∧
    AuxNs4466.logDef_98 d a.q a.Λ (rep s t) ≤ 2 * K.auxDef_10380 9 * K.auxDef_482 * K.J
  fld_888 : ∀ s t b, b * K.auxDef_5095 ≤ level s t b ∧
    level s t b ≤ b * K.auxDef_5095 + 2 * K.auxDef_10380 4
  fld_117 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.auxDef_10380 4 * K.J) ≤ AuxNs4466.auxDef_9464 d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def AuxNs117.auxDef_2123 (V : a.AuxNs117) (x : G.AuxNs470 dep (ι → ℤ)) : A.M.Sub Unit :=
  AuxNs4466.auxDef_12378 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def AuxNs117.auxDef_9433 (V : a.AuxNs117) (x : G.AuxNs470 dep (ι → ℤ)) :
    zmodDef_171 A n (AuxStruct196 dep) :=
  a.nnrealDef_164 x.y x.s x.t (V.level x.s x.t x.β)

end AuxNs97

end aux_sym_4781.AuxStruct286
