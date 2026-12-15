import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart3
import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmetic364

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs WittSubspaceNs304 CoreArithmeticNs3364)

section h_step_hyp_16394
variable {ι : Type} (dep : ι → ℕ)

abbrev WittSubspaceNs122 : Type := MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep
def WittSubspaceNs122.core_arithmetic_mem_lem_6 {dep : ι → ℕ} (β : WittSubspaceNs122 dep) : ι := β.1.1
def WittSubspaceNs122.coreArithmeticDef_96 {dep : ι → ℕ} (β : WittSubspaceNs122 dep) : ℕ := β.1.2
abbrev MatrixLinearNs1586 : Type := WittSubspaceNs122 dep × Bool

def matrix_linear_exists_lem {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : MatrixLinearNs1586 dep → M) : MatrixLinearNs1586 dep → M
  | (β, false) => E (β, false) + y (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : WittSubspaceNs122 dep → ℝ≥0) : MatrixLinearNs1586 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = WittSubspaceNs122.coreArithmeticDef_96 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def absDef [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : WittSubspaceNs122 dep => WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T).card

structure CoreArithmeticModNs (V : Type) where
  y : V
  s : WittSubspaceNs122 dep → ℝ≥0
  t : WittSubspaceNs122 dep → ℝ≥0
  β : ℝ

variable {dep}
def CoreArithmeticModNs.map {V V' : Type} (f : V → V') (x : CoreArithmeticModNs dep V) : CoreArithmeticModNs dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def CoreArithmeticModNs.MatrixLinearProductsNs {V : Type} (x : CoreArithmeticModNs dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def primeZmodDef_38 [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
    (ζ : Heights.SchemesCurvesNs758 W n) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (σ : ℝ)
    (x : CoreArithmeticModNs dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (matrix_linear_exists_lem dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def absDef_576 {V V' : Type} (f : V → V') : CoreArithmeticNs2806 ι V → CoreArithmeticNs2806 ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace CoreArithmeticNs3364
variable (dep) (s : CoreArithmeticNs3364) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def convex_measure_eq_lem_7024 (β : WittSubspaceNs122 dep) (α : ℝ) : CoreArithmeticModNs dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def core_arithmetic_prop_lem_2 (ω : ι → ℝ≥0) (γ : ℝ) : CoreArithmeticModNs dep V := ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ * s.N⟩
def sum_ne_zero_of_abs_lem (z : V) (T : Finset ι) (θ : ℝ) : CoreArithmeticModNs dep V :=
  ⟨z, fun β => if WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ T then 1 else 0, 0, absDef dep T * s.A - θ * s.N⟩
def coreArithmeticDef_504 (β : WittSubspaceNs122 dep) : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) := .atom (convex_measure_eq_lem_7024 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) :=
  match (Finset.univ : Finset (WittSubspaceNs122 dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .coreArithmeticDef_104 (coreArithmeticDef_504 dep s β) (l.map (coreArithmeticDef_504 dep s))
def CoreArithmeticNs16 : ArtinGaloisJoinNs (CoreArithmeticModNs dep V) :=
  M dep s ⊓ .coreArithmeticDef_30 (.atom (core_arithmetic_prop_lem_2 dep s 1 1)) ((Finset.univ : Finset (WittSubspaceNs122 dep)).toList.map fun β =>
    .atom (convex_measure_eq_lem_7024 dep β (s.A + s.ε * s.N)))
def S : CoreArithmeticNs2806 ι V → ArtinGaloisJoinNs (CoreArithmeticModNs dep V)
  | .t z T θ => (M dep s ⊓ .atom (sum_ne_zero_of_abs_lem dep s z T θ)) ⊔ CoreArithmeticNs16 dep s
  | .c ω γ => (M dep s ⊓ .atom (core_arithmetic_prop_lem_2 dep s ω γ)) ⊔ CoreArithmeticNs16 dep s
end CoreArithmeticNs3364
end h_step_hyp_16394

section CombinatoricsGraphNs232
variable {ι : Type}

def MatrixLinearNs106 (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) (x : ι → convexMeasureDef_58) : Prop :=
  ∀ l, R.ConvexMeasureNs88 (x l) ∧ R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def IsLogAbsZmodEqZeroPred (R : ConvexMeasureNs2052) (x : ι → convexMeasureDef_58) : Prop :=
  ∀ l, R.ConvexMeasureNs88 (x l) ∧ R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def IsMvpolyPolyValLePred2 (i m : ℕ) (x : ι → convexMeasureDef_58) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure CoreArithmeticModNs2 (X : WittSubspaceNs304) (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CoreArithmeticExtendNs4 𝔏]
  val : CoreArithmeticModNs dep (ι → convexMeasureDef_58) → 𝔏
  Tight : (ι → convexMeasureDef_58) → Set 𝔏
  primeDef_258 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, MatrixLinearNs106 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : WittSubspaceNs122 dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  convex_measure_mem_lem_66 : ∀ x : CoreArithmeticModNs dep (ι → convexMeasureDef_58), MatrixLinearNs106 R τ x.y → x.MatrixLinearProductsNs → val x ∈ Tight x.y
  core_arithmetic_mem_lem_1320 : ∀ x : CoreArithmeticModNs dep (ι → convexMeasureDef_58), IsLogAbsZmodEqZeroPred R x.y → x.MatrixLinearProductsNs → val x ∈ Tight 0
  prop_fld_1666 : ∀ z, MatrixLinearNs106 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  prop_fld_892 : ∀ z, MatrixLinearNs106 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  convex_measure_le_lem_498 : ∀ u g S S', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → primeDef_258 u g S S' ≤
      (CoreArithmeticNs226.fin u).depth R * g * ConvexMeasureNs2062.rel S S'
  convex_measure_le_lem_3112 : ∀ u g S S' S'', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → primeDef_258 u g S S'' ≤ primeDef_258 u g S S' + primeDef_258 u g S' S''
  convex_measure_le_lem_1374 : ∀ u g z S', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → MatrixLinearNs106 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    primeDef_258 u g (S₁ ⊔ S₂) S' ≤ primeDef_258 u g S₁ S' + primeDef_258 u g S₂ S'
  convex_measure_le_lem_662 : ∀ u g z S, (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → MatrixLinearNs106 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    primeDef_258 u g S (S₁ ⊓ S₂) ≤ primeDef_258 u g S S₁ + primeDef_258 u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 < (CoreArithmeticNs226.fin u).depth R →
      2 * (CoreArithmeticNs226.fin u).depth R < τ l →
    0 ≤ g → MatrixLinearNs106 R τ z → z l = IsAbelianHeightsLePred24 u → (∀ b, s b = if WittSubspaceNs122.core_arithmetic_mem_lem_6 b = l then 1 else 0) →
    primeDef_258 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  sum_le_lem_1176 : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) →
    MatrixLinearNs106 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (WittSubspaceNs122.core_arithmetic_mem_lem_6 β), γ⟩ ≤ K →
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - γ) * ConvexMeasureNs2062.rel S K ≤ ∑ f, primeDef_258 (u f) (g f) S K
  W : ∀ P : Nat.Primes, MatrixLinearNs370.primeZmodDef_40 P
  ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.primeDef_32, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ MatrixLinearNs370.MatrixLinearNs1134 fun ω α => E p α ω
  matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto σ R.primeDef_32 atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.primeDef_32, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticModNs dep (ι → convexMeasureDef_58)), x.CoreArithmeticNs186 (fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs) →
    x'.CoreArithmeticNs186 (fun a => MatrixLinearNs106 R τ a.y ∧ a.MatrixLinearProductsNs) →
    Tendsto (fun p : ℕ × Nat.Primes => ConvexMeasureNs2062.rel
        ((x.map (CoreArithmeticModNs.map (IsMvpolyPolyValLePred2 p.1 _))).eval (primeZmodDef_38 (ζ p) (E p) (σ p)))
      ((x'.map (CoreArithmeticModNs.map (IsMvpolyPolyValLePred2 p.1 _))).eval (primeZmodDef_38 (ζ p) (E p) (σ p)))) R.primeDef_32
      (𝓝 (ConvexMeasureNs2062.rel (x.eval val) (x'.eval val)))

attribute [instance] CoreArithmeticModNs2.rk

variable {dep}
def CoreArithmeticModNs2.eval {X : WittSubspaceNs304} {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} (W : CoreArithmeticModNs2 dep X R τ) (s : CoreArithmeticNs3364)
    {V : Type} (Y : V → ι → convexMeasureDef_58)
    (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : W.𝔏 :=
  (x.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 Y a)).eval W.val
end CombinatoricsGraphNs232

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}
def zmodDef_250 (s : CoreArithmeticNs3364) (ζ : Heights.SchemesCurvesNs758 W n) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (σ : ℝ)
    {V : Type}
    (y : V → ι → ℤ) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 ι V)) : W.M.Sub Unit :=
  (x.polynomial_rings_eq_lem_4 fun a => CoreArithmeticNs3364.S dep s (absDef_576 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
      (primeZmodDef_38 ζ E σ)
def zmodDef_352 (s : CoreArithmeticNs3364) (ζ : Heights.SchemesCurvesNs758 W n) (E : MatrixLinearNs1586 dep → MatrixLinearNs370.towerBound → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  ConvexMeasureNs2062.rel ((CoreArithmeticNs3364.M dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ))
      ((CoreArithmeticNs3364.CoreArithmeticNs16 dep s (V := ι → ZMod (p ^ n))).eval (primeZmodDef_38 ζ E σ))
end Mod

end Arithmetic2.G
