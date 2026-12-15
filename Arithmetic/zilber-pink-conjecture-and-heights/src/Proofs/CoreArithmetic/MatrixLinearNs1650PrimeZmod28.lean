module

public import Proofs.CoreArithmetic.MatrixLinearNs1650ArtinGaloisJoinPart2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

abbrev primeZmodDef_28 := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ n)))) → ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 (ZMod (p ^ n)))) → ℝ
abbrev WittSubspaceNs304 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ), SchemesCurvesNs758 W n → ℝ → Prop

def mvpoly_poly_eq_lem : Finset (Fin 7) := {0, 1, 4, 5, 6}
def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : ArtinGaloisNs1088 A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
def coreArithmeticDef_2004 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : ArtinGaloisNs1088 A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def measurableDef_6 (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ))) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 A)) :=
  x.map (CoreArithmeticNs2806.map fun z l => (z l : A))

structure PolynomialRingsPointsNs where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  val_fld_1590 : ℝ≥0
  TensorLiouvilleStruct34 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  absDef_232 : ℝ

namespace PolynomialRingsPointsNs
variable (c : PolynomialRingsPointsNs)
def coreArithmeticDef_1960 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.val_fld_1590, c.TensorLiouvilleStruct34, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.val_fld_1590, c.TensorLiouvilleStruct34, c.val_fld_1590, c.TensorLiouvilleStruct34, 0, 0, 0]
def h {V : Type} : ArtinGaloisJoinNs (CoreArithmeticNs2806 V) := .atom (.c coreArithmeticDef_1960 c.θ)
def o (γ : ℝ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)) :=
  .coreArithmeticDef_30 (.atom (.t (sig v e 0) mvpoly_poly_eq_lem (5 * c.θ))) ((measurableDef_6 3 c.B).map fun z => .atom (.t (sig v e z) mvpoly_poly_eq_lem (5 * c.θ)))
def d (v : Fin 3) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)) :=
  .coreArithmeticDef_30 (.atom (.t (coreArithmeticDef_2004 v 0) Finset.univ (3 * c.θ)))
    ((measurableDef_6 2 c.B).map fun z => .atom (.t (coreArithmeticDef_2004 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)) :=
  .coreArithmeticDef_30 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 ℤ)) :=
  .coreArithmeticDef_30 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))

structure ConvexMeasureNs1966 (D : primeZmodDef_28) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : ArtinGaloisNs1088 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zmod_lt_fld_2 : ∀ (z z' : ArtinGaloisNs1088 (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  prop_fld_688 : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) mvpoly_poly_eq_lem (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  prop_fld_742 : ∀ v z, D p c.n N (.atom (.t (coreArithmeticDef_2004 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zmod_fld_10 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.absDef_232 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end PolynomialRingsPointsNs

def IsCoreArithmeticExistsPred74 (D : primeZmodDef_28) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (val_fld_1590 TensorLiouvilleStruct34 : ℝ≥0), 1 ≤ r₀ → val_fld_1590 ≤ 3 / 5 → 1 / 2 ≤ TensorLiouvilleStruct34 → TensorLiouvilleStruct34 ≤ 3 / 5 →
    ∃ (c : PolynomialRingsPointsNs) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.val_fld_1590 = val_fld_1590 ∧ c.TensorLiouvilleStruct34 = TensorLiouvilleStruct34 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.absDef_232 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((val_fld_1590 + TensorLiouvilleStruct34) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.ConvexMeasureNs1966 D p N

def IsPrimeZmodExistsPred18 (X : WittSubspaceNs304) (D : primeZmodDef_28) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2 ∧ q.2.CoreArithmeticNs186 CoreArithmeticNs2806.ConvexMeasureSitesNs2) → 0 < η →
    ∃ (s : CoreArithmeticNs3364) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (ζ : SchemesCurvesNs758 W n) (σ : ℝ)
      (E : MatrixLinearNs1586 n → towerBound → ZMod (p ^ n)) (y : V → ArtinGaloisNs1088 (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → MatrixLinearNs1134 (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 (ZMod (p ^ n))) n) => x.eval (primeZmodDef_38 ζ E σ)
      let h_prime_hyp := ConvexMeasureNs2062.rel (val (s.M n)) (val (s.CoreArithmeticNs16 n))
      v₀ ≤ h_prime_hyp ∧ ∀ q ∈ 𝒲,
        |ConvexMeasureNs2062.rel (val ((q.1.map (CoreArithmeticNs2806.map y)).polynomial_rings_eq_lem_4 (s.S n))) (val ((q.2.map (CoreArithmeticNs2806.map y)).polynomial_rings_eq_lem_4 (s.S n))) -
          h_prime_hyp * D p n (s.N * σ) (q.1.map (CoreArithmeticNs2806.map y)) (q.2.map (CoreArithmeticNs2806.map y))| ≤ η * h_prime_hyp

def ConvexMeasureNs1540 (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) (x : ArtinGaloisNs1088 convexMeasureDef_58) : Prop :=
  ∀ l, R.ConvexMeasureNs88 (x l) ∧ R.matrix_linear_le_lem_4 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def tensor_liouville_le_lem_2 (i m : ℕ) (x : ArtinGaloisNs1088 convexMeasureDef_58) : ArtinGaloisNs1088 (ZMod m) := fun l => (x l i : ZMod m)

structure CoreArithmeticNs1734 (X : WittSubspaceNs304) (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CoreArithmeticExtendNs4 𝔏]
  val : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n → 𝔏
  Tight : ArtinGaloisNs1088 convexMeasureDef_58 → Set 𝔏
  primeDef_258 : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, ConvexMeasureNs1540 R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : WittSubspaceNs122 R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  convex_measure_mem_lem_66 : ∀ x : CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n, ConvexMeasureNs1540 R τ x.y → x.MatrixLinearProductsNs → val x ∈ Tight x.y
  prop_fld_1666 : ∀ z, ConvexMeasureNs1540 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  prop_fld_892 : ∀ z, ConvexMeasureNs1540 R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  convex_measure_eq_lem_7500 : ∀ y : ArtinGaloisNs1088 ℤ, Tight (fun l => (y l : convexMeasureDef_58)) = Tight 0
  convex_measure_le_lem_498 : ∀ u g S S', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → primeDef_258 u g S S' ≤ (CoreArithmeticNs226.fin u).depth R * g * ConvexMeasureNs2062.rel S S'
  convex_measure_le_lem_3112 : ∀ u g S S' S'', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → primeDef_258 u g S S'' ≤ primeDef_258 u g S S' + primeDef_258 u g S' S''
  convex_measure_le_lem_1374 : ∀ u g z S', (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → ConvexMeasureNs1540 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    primeDef_258 u g (S₁ ⊔ S₂) S' ≤ primeDef_258 u g S₁ S' + primeDef_258 u g S₂ S'
  convex_measure_le_lem_662 : ∀ u g z S, (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 ≤ g → ConvexMeasureNs1540 R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    primeDef_258 u g S (S₁ ⊓ S₂) ≤ primeDef_258 u g S S₁ + primeDef_258 u g S S₂
  con : ∀ u g z s β, (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R → 0 < (CoreArithmeticNs226.fin u).depth R → 2 * (CoreArithmeticNs226.fin u).depth R < τ 6 → 0 ≤ g → ConvexMeasureNs1540 R τ z →
    z 6 = IsAbelianHeightsLePred24 u → (∀ b, s b = if WittSubspaceNs122.core_arithmetic_mem_lem_6 b = 6 then 1 else 0) → primeDef_258 u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  sum_le_lem_1176 : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f) → Pairwise (fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) →
    ConvexMeasureNs1540 R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.core_arithmetic_mem_lem_6, γ⟩ ≤ K →
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - γ) * ConvexMeasureNs2062.rel S K ≤ ∑ f, primeDef_258 (u f) (g f) S K
  W : ∀ P : Nat.Primes, MatrixLinearNs370.primeZmodDef_40 P
  ζ : ∀ p : ℕ × Nat.Primes, SchemesCurvesNs758 (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, MatrixLinearNs1586 R.n → towerBound → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.primeDef_32, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ MatrixLinearNs1134 fun ω α => E p α ω
  matrix_linear_mem_of_mvpoly_poly_lem_134 : Tendsto σ R.primeDef_32 atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.primeDef_32, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : ArtinGaloisJoinNs (CoreArithmeticModNs (ArtinGaloisNs1088 convexMeasureDef_58) R.n), x.CoreArithmeticNs186 (fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs) →
    x'.CoreArithmeticNs186 (fun a => ConvexMeasureNs1540 R τ a.y ∧ a.MatrixLinearProductsNs) →
    Tendsto (fun p : ℕ × Nat.Primes => ConvexMeasureNs2062.rel ((x.map (CoreArithmeticModNs.map (tensor_liouville_le_lem_2 p.1 _))).eval (primeZmodDef_38 (ζ p) (E p) (σ p)))
      ((x'.map (CoreArithmeticModNs.map (tensor_liouville_le_lem_2 p.1 _))).eval (primeZmodDef_38 (ζ p) (E p) (σ p)))) R.primeDef_32 (𝓝 (ConvexMeasureNs2062.rel (x.eval val) (x'.eval val)))

attribute [instance] CoreArithmeticNs1734.rk

def IsCoreArithmeticExistsPred170 (X : WittSubspaceNs304) : Prop :=
  ∀ (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (CoreArithmeticNs1734 X R τ)

end PlacedTensorLiouville.MatrixLinearNs1650
