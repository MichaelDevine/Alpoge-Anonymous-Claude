import Proofs.WittVector.WittNumberFieldMvpoly66
import Proofs.Topology.ZmodPrimeTendsto2
import Proofs.General.AuxLemmas405

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

section h_step_14433
variable {ι : Type} (dep : ι → ℕ)

abbrev aux_sym_788 : Type := AuxNs4096.aux_sym_9450.aux_sym_384 dep
def aux_sym_788.aux_sym_73 {dep : ι → ℕ} (β : aux_sym_788 dep) : ι := β.1.1
def aux_sym_788.aux_decl_404 {dep : ι → ℕ} (β : aux_sym_788 dep) : ℕ := β.1.2
abbrev AuxStruct196 : Type := aux_sym_788 dep × Bool

def aux_sym_53 {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : AuxStruct196 dep → M) : AuxStruct196 dep → M
  | (β, false) => E (β, false) + y (aux_sym_788.aux_sym_73 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : aux_sym_788 dep → ℝ≥0) : AuxStruct196 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = aux_sym_788.aux_decl_404 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def aux_sym_5 [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : aux_sym_788 dep => aux_sym_788.aux_sym_73 β ∈ T).card

structure AuxNs470 (V : Type) where
  y : V
  s : aux_sym_788 dep → ℝ≥0
  t : aux_sym_788 dep → ℝ≥0
  β : ℝ

variable {dep}
def AuxNs470.map {V V' : Type} (f : V → V') (x : AuxNs470 dep V) : AuxNs470 dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def AuxNs470.AuxNs11 {V : Type} (x : AuxNs470 dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def aux_sym_7011 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
    (ζ : AuxNs1028.AuxNs5297 W n) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ)
    (x : AuxNs470 dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (aux_sym_53 dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def auxDef_14061 {V V' : Type} (f : V → V') : AuxNs4792 ι V → AuxNs4792 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace AuxStruct286
variable (dep) (s : AuxStruct286) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def aux_sym_10069 (β : aux_sym_788 dep) (α : ℝ) : AuxNs470 dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def aux_sym_23 (ω : ι → ℝ≥0) (γ : ℝ) : AuxNs470 dep V := ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), γ * s.N⟩
def aux_sym_3679 (z : V) (T : Finset ι) (θ : ℝ) : AuxNs470 dep V :=
  ⟨z, fun β => if aux_sym_788.aux_sym_73 β ∈ T then 1 else 0, 0, aux_sym_5 dep T * s.A - θ * s.N⟩
def aux_sym_1920 (β : aux_sym_788 dep) : aux_sym_7815 (AuxNs470 dep V) := .atom (aux_sym_10069 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : aux_sym_7815 (AuxNs470 dep V) :=
  match (Finset.univ : Finset (aux_sym_788 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .listDef_6 (aux_sym_1920 dep s β) (l.map (aux_sym_1920 dep s))
def AuxStruct4 : aux_sym_7815 (AuxNs470 dep V) :=
  M dep s ⊓ .listDef_3 (.atom (aux_sym_23 dep s 1 1)) ((Finset.univ : Finset (aux_sym_788 dep)).toList.map fun β =>
    .atom (aux_sym_10069 dep β (s.A + s.ε * s.N)))
def S : AuxNs4792 ι V → aux_sym_7815 (AuxNs470 dep V)
  | .t z T θ => (M dep s ⊓ .atom (aux_sym_3679 dep s z T θ)) ⊔ AuxStruct4 dep s
  | .c ω γ => (M dep s ⊓ .atom (aux_sym_23 dep s ω γ)) ⊔ AuxStruct4 dep s
end AuxStruct286
end h_step_14433

section AuxNs1686
variable {ι : Type}

def AuxNs331 (R : AuxNs6363) (τ : ι → ℝ≥0) (x : ι → auxDef_283) : Prop :=
  ∀ l, R.AuxNs408 (x l) ∧ R.aux_decl_53 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def logDef_61 (R : AuxNs6363) (x : ι → auxDef_283) : Prop :=
  ∀ l, R.AuxNs408 (x l) ∧ R.aux_decl_53 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def auxDef_11271 (i m : ℕ) (x : ι → auxDef_283) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure AuxNs4822 (X : aux_sym_2678) (R : AuxNs6363) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : aux_sym_7861 𝔏]
  val : AuxNs470 dep (ι → auxDef_283) → 𝔏
  Tight : (ι → auxDef_283) → Set 𝔏
  aux_sym_9982 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, AuxNs331 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : aux_sym_788 dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  aux_sym_1162 : ∀ x : AuxNs470 dep (ι → auxDef_283), AuxNs331 R τ x.y → x.AuxNs11 → val x ∈ Tight x.y
  aux_sym_11002 : ∀ x : AuxNs470 dep (ι → auxDef_283), logDef_61 R x.y → x.AuxNs11 → val x ∈ Tight 0
  fld_2105 : ∀ z, AuxNs331 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  fld_1161 : ∀ z, AuxNs331 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  aux_sym_1447 : ∀ u g S S', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_9982 u g S S' ≤
      (aux_sym_360.fin u).depth R * g * AuxStruct315.rel S S'
  aux_sym_7907 : ∀ u g S S' S'', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → aux_sym_9982 u g S S'' ≤ aux_sym_9982 u g S S' + aux_sym_9982 u g S' S''
  aux_sym_3769 : ∀ u g z S', (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → AuxNs331 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    aux_sym_9982 u g (S₁ ⊔ S₂) S' ≤ aux_sym_9982 u g S₁ S' + aux_sym_9982 u g S₂ S'
  aux_sym_1935 : ∀ u g z S, (aux_sym_360.fin u).AuxNs149 R → 0 ≤ g → AuxNs331 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    aux_sym_9982 u g S (S₁ ⊓ S₂) ≤ aux_sym_9982 u g S S₁ + aux_sym_9982 u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (aux_sym_360.fin u).AuxNs149 R → 0 < (aux_sym_360.fin u).depth R →
      2 * (aux_sym_360.fin u).depth R < τ l →
    0 ≤ g → AuxNs331 R τ z → z l = aux_sym_2745 u → (∀ b, s b = if aux_sym_788.aux_sym_73 b = l then 1 else 0) →
    aux_sym_9982 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  aux_sym_8576 : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f'))) →
    AuxNs331 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), γ⟩ ≤ K →
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - γ) * AuxStruct315.rel S K ≤ ∑ f, aux_sym_9982 (u f) (g f) S K
  W : ∀ P : Nat.Primes, aux_sym_1256.zmodPrimeDef_17 P
  ζ : ∀ p : ℕ × Nat.Primes, AuxNs5297 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterComapDef, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ aux_sym_1256.AuxNs2909 fun ω α => E p α ω
  aux_sym_7269 : Tendsto σ R.filterComapDef atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterComapDef, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : aux_sym_7815 (AuxNs470 dep (ι → auxDef_283)), x.AuxNs366 (fun a => AuxNs331 R τ a.y ∧ a.AuxNs11) →
    x'.AuxNs366 (fun a => AuxNs331 R τ a.y ∧ a.AuxNs11) →
    Tendsto (fun p : ℕ × Nat.Primes => AuxStruct315.rel
        ((x.map (AuxNs470.map (auxDef_11271 p.1 _))).eval (aux_sym_7011 (ζ p) (E p) (σ p)))
      ((x'.map (AuxNs470.map (auxDef_11271 p.1 _))).eval (aux_sym_7011 (ζ p) (E p) (σ p)))) R.filterComapDef
      (𝓝 (AuxStruct315.rel (x.eval val) (x'.eval val)))

attribute [instance] AuxNs4822.rk

variable {dep}
def AuxNs4822.eval {X : aux_sym_2678} {R : AuxNs6363} {τ : ι → ℝ≥0} (W : AuxNs4822 dep X R τ) (s : AuxStruct286)
    {V : Type} (Y : V → ι → auxDef_283)
    (x : aux_sym_7815 (AuxNs4792 ι V)) : W.𝔏 :=
  (x.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 Y a)).eval W.val
end AuxNs1686

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}
def aux_sym_7206 (s : AuxStruct286) (ζ : AuxNs1028.AuxNs5297 W n) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : aux_sym_7815 (AuxNs4792 ι V)) : W.M.Sub Unit :=
  (x.aux_decl_5 fun a => AuxStruct286.S dep s (auxDef_14061 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (aux_sym_7011 ζ E σ)
def zmodEvalDef (s : AuxStruct286) (ζ : AuxNs1028.AuxNs5297 W n) (E : AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  AuxStruct315.rel ((AuxStruct286.M dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ))
      ((AuxStruct286.AuxStruct4 dep s (V := ι → ZMod (p ^ n))).eval (aux_sym_7011 ζ E σ))
end Mod

end aux_sym_5167.G
