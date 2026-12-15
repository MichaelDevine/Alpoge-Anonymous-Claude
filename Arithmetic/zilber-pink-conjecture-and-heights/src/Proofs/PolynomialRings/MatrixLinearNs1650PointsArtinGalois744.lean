module

public import Proofs.CoreArithmetic.MatrixLinearNs1650PrimeZmod28
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154Part2
public import Proofs.PolynomialRings.PlacedTensorLiouvilleCoprimeExistsPred4

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs1650
open Heights

abbrev artinGaloisDef_744 (R : ConvexMeasureNs2052) (n : ℕ) : ConvexMeasureNs2052 := { R with n := n }

structure ArtinGaloisNs2700 (R : ConvexMeasureNs2052) (δ : ℝ) (a b c : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i ∧ a i < b i
  add : ∀ i, a i + b i = c i
  core_arithmetic_eq_of_prime_lem_4 : ∀ i, Nat.Coprime (a i) (b i)
  scale : ∀ i, R.J i = 2 * Real.log (c i)
  sum_mem_of_ideal_lem_10 : ∀ i, Real.log (UniqueFactorizationMonoid.radical (a i * b i * c i) : ℕ) ≤ (1 - δ) * Real.log (c i)

structure CoreArithmeticNs772 (R : ConvexMeasureNs2052) (r₀ : ℕ) (a b c : ℕ → ℕ) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  v : ι → Fin 3
  e : ι → ℕ
  u : ι → ℕ → ℕ
  u' : ι → ℕ → ℕ
  he : ∀ f, 1 ≤ e f ∧ e f ≤ r₀ ^ 2
  eq : ∀ f i, ![a, b, c] (v f) i = u f i ^ e f * u' f i
  ok : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 < (CoreArithmeticNs226.fin (u f)).depth R
  lin_indep_submodule_disjoint_exists_lem : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))

attribute [instance] CoreArithmeticNs772.fin

def PolynomialRingsPointsNs.τ (k : PolynomialRingsPointsNs) : Fin 7 → ℝ≥0 := ![k.val_fld_1590, k.TensorLiouvilleStruct34, k.val_fld_1590, k.TensorLiouvilleStruct34, 1, 1, 3 / 2]

section Points
variable (a b c : ℕ → ℕ)
def z₁ : ArtinGaloisNs1088 convexMeasureDef_58 := ![IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, 0, 0, 0, 0, 0]
def z₂ : ArtinGaloisNs1088 convexMeasureDef_58 := ![IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, 0, 0, 0]
def schemesCurvesDef_654 (u u' : ℕ → ℕ) : ArtinGaloisNs1088 convexMeasureDef_58 := ![IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, 0, 0, IsAbelianHeightsLePred24 u, IsAbelianHeightsLePred24 u', IsAbelianHeightsLePred24 u]
def artinGaloisDef_98 (u : ℕ → ℕ) : ArtinGaloisNs1088 convexMeasureDef_58 := ![IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, IsAbelianHeightsLePred24 a, IsAbelianHeightsLePred24 b, 0, 0, IsAbelianHeightsLePred24 u]
end Points

abbrev polynomialRingsDef_112 (V : Type) := ArtinGaloisJoinNs (CoreArithmeticNs2806 V) × ArtinGaloisJoinNs (CoreArithmeticNs2806 V)

namespace PolynomialRingsPointsNs
variable (k : PolynomialRingsPointsNs) {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ}
def S₁ (a b : ℕ → ℕ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)) := .atom (.t (z₁ a b) mvpoly_poly_eq_lem (3 * k.θ))
def S₂ (a b : ℕ → ℕ) : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58)) := .atom (.t (z₂ a b) Finset.univ k.θ)
def polynomialRingsDef_96 (F : CoreArithmeticNs772 R k.r₀ a b c) (f : F.ι) : List (polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58)) :=
  let z := schemesCurvesDef_654 a b (F.u f) (F.u' f)
  [(k.S₁ a b, .atom (.t z mvpoly_poly_eq_lem (3 * k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z mvpoly_poly_eq_lem (3 * k.θ + k.θ)), up _ (k.a (F.v f) (F.e f))),
    (.atom (.t z mvpoly_poly_eq_lem (3 * k.θ + k.θ)), .atom (.t z {6} (3 * k.θ + k.θ)))]
def polynomialRingsDef_676 (a b c : ℕ → ℕ) (v : Fin 3) : List (polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58)) :=
  let z := artinGaloisDef_98 a b (![a, b, c] v)
  [(k.S₂ a b, .atom (.t z Finset.univ (k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t (z₁ a b) mvpoly_poly_eq_lem (k.θ + k.θ + k.θ)) ⊔ k.h),
    (.atom (.t z Finset.univ (k.θ + k.θ)), up _ (k.d v)),
    (.atom (.t z Finset.univ (k.θ + k.θ)), .atom (.t z {6} (k.θ + k.θ)))]
open Classical in
def absDef_100 (F : CoreArithmeticNs772 R k.r₀ a b c) : List (polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58)) :=
  ((Finset.univ.filter fun f => 0 < k.g (F.e f)).toList.flatMap (k.polynomialRingsDef_96 F)) ++ k.polynomialRingsDef_676 a b c 1 ++ k.polynomialRingsDef_676 a b c 2
def matrix_linear_prop_of_mvpoly_poly_lem_14 (a b : ℕ → ℕ) : polynomialRingsDef_112 (ArtinGaloisNs1088 convexMeasureDef_58) := (k.S₂ a b, up _ k.k₂)
structure CoreArithmeticPointsNs2 : Prop where
  θ : 0 < k.θ
  val_fld_1590 : 0 < k.val_fld_1590 ∧ k.val_fld_1590 ≤ 1
  TensorLiouvilleStruct34 : 1 / 2 < k.TensorLiouvilleStruct34 ∧ k.TensorLiouvilleStruct34 ≤ 1
  γ₁ : 0 ≤ k.γ₁
  γ₂ : 0 ≤ k.γ₂ ∧ k.γ₂ < k.g₂
end PolynomialRingsPointsNs

def CoreArithmeticNs2806.ConvexMeasureNs1540 (R : ConvexMeasureNs2052) (τ : Fin 7 → ℝ≥0) : CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58) → Prop
  | .t z _ _ => MatrixLinearNs1650.ConvexMeasureNs1540 R τ z
  | .c _ _ => True

def CoreArithmeticNs1734.ev {X : WittSubspaceNs304} {R : ConvexMeasureNs2052} {τ} (W : CoreArithmeticNs1734 X R τ) (s : CoreArithmeticNs3364) (x : ArtinGaloisJoinNs (CoreArithmeticNs2806 (ArtinGaloisNs1088 convexMeasureDef_58))) : W.𝔏 :=
  (x.polynomial_rings_eq_lem_4 (s.S R.n)).eval W.val

end PlacedTensorLiouville.MatrixLinearNs1650
