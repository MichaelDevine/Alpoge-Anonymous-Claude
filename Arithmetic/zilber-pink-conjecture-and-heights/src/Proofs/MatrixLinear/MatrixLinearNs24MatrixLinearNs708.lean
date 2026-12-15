module
public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

structure MatrixLinearNs708 (k : Type) [Field k] where
  Base : Type
  Red : Type
  ComplexAnalyticNs64 : Type
  Func : Type
  PolynomialRingsNs232 : Type
  Frame : Type
  Coord : Type
  [IsValAbsLePred4 : CommRing Base]
  [val_fld_5016 : CommRing Red]
  [val_fld_3254 : Algebra k Red]
  [val_fld_4620 : Fintype PolynomialRingsNs232]
  [val_fld_1868 : Fintype Func]
  [val_fld_6502 : Fintype Coord]
  [val_fld_5318 : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  polynomialRingsDef_1236 : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [IsMatrixLinearIffPred80 : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  val_fld_3806 : ℕ
  prop_fld_932 : ∀ f, red (jacobian f) ∈ grade val_fld_3806
  val_fld_294 : ℤ
  coreArithmeticDef_1082 : ℤ
  val_fld_3212 : ℤ

attribute [instance] MatrixLinearNs708.IsValAbsLePred4 MatrixLinearNs708.val_fld_5016 MatrixLinearNs708.val_fld_3254 MatrixLinearNs708.val_fld_4620
  MatrixLinearNs708.val_fld_1868 MatrixLinearNs708.val_fld_6502 MatrixLinearNs708.val_fld_5318 MatrixLinearNs708.IsMatrixLinearIffPred80

variable {k : Type} [Field k]

abbrev MatrixLinearNs708.ArtinGaloisNs38 (𝒮 : MatrixLinearNs708 k) : Type :=
  (Fin 𝒮.rank → 𝒮.Func) × (Fin 𝒮.dim ⊕ Fin 𝒮.rank → 𝒮.PolynomialRingsNs232)

def MatrixLinearNs708.mvpolyPolyIdealDef (𝒮 : MatrixLinearNs708 k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.val_fld_294 + (𝒮.dim + 𝒮.rank) * 𝒮.coreArithmeticDef_1082 +
    p * (𝒮.val_fld_3212 + 𝒮.dim * 𝒮.val_fld_3806)

structure ArtinGaloisNs80 (𝒮 : MatrixLinearNs708 k) (R : Type) [CommRing R] [Algebra k R] where
  val_fld_1912 : Type
  Lift : Type
  Total : Type
  [val_fld_4536 : CommRing val_fld_1912]
  [val_fld_5742 : CommRing Lift]
  [val_fld_6390 : CommRing Total]
  [matrixLinearDef_716 : Algebra 𝒮.Base val_fld_1912]
  [liftAlgebra : Algebra val_fld_1912 Lift]
  [val_fld_5664 : Algebra R Total]
  schemesCurvesDef_320 : SchemesCurvesNs262 𝒮.dim 𝒮.order 𝒮.polynomialRingsDef_1236 𝒮.ComplexAnalyticNs64 val_fld_1912 Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  prop_fld_1670 : ∀ t, schemesCurvesDef_320.base (algebraMap 𝒮.Base val_fld_1912 t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ val_fld_1912
  val_fld_5350 : Algebra.FormallySmooth 𝒮.Base val_fld_1912
  schemesCurvesDef_726 : ∀ f, SchemesCurvesNs160 ℤ (fun i => algebraMap 𝒮.Base val_fld_1912 (𝒮.frame f i))
    (algebraMap 𝒮.Base val_fld_1912 (𝒮.jacobian f))
  schemesCurvesDef_750 : schemesCurvesDef_320.MatrixLinearNs1306 𝒮.Func 𝒮.PolynomialRingsNs232
  matrix_linear_prop_lem_2332 : schemesCurvesDef_750.TensorLiouvilleNs20 𝒮.rank

attribute [instance] ArtinGaloisNs80.val_fld_4536 ArtinGaloisNs80.val_fld_5742 ArtinGaloisNs80.val_fld_6390 ArtinGaloisNs80.matrixLinearDef_716
  ArtinGaloisNs80.liftAlgebra ArtinGaloisNs80.val_fld_5664

structure ArtinGaloisNs80.MatrixLinearStruct12 {𝒮 : MatrixLinearNs708 k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : ArtinGaloisNs80 𝒮 R) (M' : ArtinGaloisNs80 𝒮 R')
    extends M.schemesCurvesDef_320.SchemesCurvesNs412 M'.schemesCurvesDef_320 where
  prop_fld_418 : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.val_fld_1912 t
  prop_fld_1528 : ∀ a, mvpolyPolySuppDef_80 (M.coord a) = M'.coord a
  inj_fld_4 : Function.Injective mvpolyPolySuppDef_80
  compatible : M.schemesCurvesDef_750.PolynomialRingsValuesNs M'.schemesCurvesDef_750 toSchemesCurvesNs576 1 1
  det_fld : matrix.det = 1

structure ArtinGaloisNs80.MatrixLinearNs2736 {𝒮 : MatrixLinearNs708 k} {R : Type} [CommRing R] [Algebra k R] (M : ArtinGaloisNs80 𝒮 R)
    (Γ : M.schemesCurvesDef_320.DegDegStruct) (t : kˣ) extends M.schemesCurvesDef_320.SchemesCurvesNs576 M.schemesCurvesDef_320 where
  val_fld_4256 : 𝒮.Red →ₐ[k] 𝒮.Red
  prop_fld_902 : ∀ d, ∀ a ∈ 𝒮.grade d, val_fld_4256 a = (t : k) ^ d • a
  prop_fld_1528 : ∀ a, mvpolyPolySuppDef_80 (M.coord a) = M.coord (val_fld_4256 a)
  deg_mem_fld : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.schemesCurvesDef_320.red v) = algebraMap k R ((t : k) ^ d) • M.schemesCurvesDef_320.red v
  compatible : M.schemesCurvesDef_750.PolynomialRingsValuesNs M.schemesCurvesDef_750 toSchemesCurvesNs576 (algebraMap k R (t ^ 𝒮.val_fld_294))
    (algebraMap k R (t ^ 𝒮.coreArithmeticDef_1082))
  det_fld : matrix.det = algebraMap k R (t ^ 𝒮.val_fld_3212)

structure MatrixLinearNs52 (𝒮 : MatrixLinearNs708 k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [val_fld_4700 : CommRing Gen]
  [val_fld_5896 : Nontrivial Gen]
  [val_fld_2220 : Algebra k Gen]
  [coreArithmeticDef_346 : ∀ a, CommRing (Loc a)]
  [prop_fld_434 : ∀ a, Algebra k (Loc a)]
  gen : ArtinGaloisNs80 𝒮 Gen
  loc : ∀ a, ArtinGaloisNs80 𝒮 (Loc a)
  res : ∀ a, (loc a).MatrixLinearStruct12 gen
  inj_prop_lem_228 : Function.Injective gen.coord
  convex_measure_eq_lem_4896 : ∀ z : Gen, (∀ a, ∃ w, (res a).mvpolyPolySuppDef_80 w = z) → ∃ w, gen.coord w = z
  prop_fld_2212 : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).schemesCurvesDef_750.MatrixLinearNs30
  schemesCurvesDef_280 : gen.schemesCurvesDef_320.DegDegStruct
  prop_fld_64 : ∀ f i, algebraMap _ gen.val_fld_1912 (𝒮.frame f i) ∈ schemesCurvesDef_280.val_fld_1308 1
  matrixLinearDef_136 : ∀ t, gen.MatrixLinearNs2736 schemesCurvesDef_280 t

attribute [instance] MatrixLinearNs52.val_fld_4700 MatrixLinearNs52.val_fld_5896 MatrixLinearNs52.val_fld_2220 MatrixLinearNs52.coreArithmeticDef_346
  MatrixLinearNs52.prop_fld_434

namespace MatrixLinearNs52

variable {𝒮 : MatrixLinearNs708 k} (𝒜 : MatrixLinearNs52 𝒮) {A : Type} [CommRing A]

def CoreArithmeticNs150 (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

def Regular2 (x : 𝒮.Red →+* A) : Prop :=
  ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* A), (∀ w, y ((𝒜.loc a).coord w) = x w) ∧
    (∃ e : (𝒜.loc a).schemesCurvesDef_320.artin_galois_eq_lem_7100 (𝒜.loc a).schemesCurvesDef_320.origin →+* A,
      ∀ w, e (algebraMap _ _ w) = y w) ∧
    ∃ β : Fin 𝒮.rank → 𝒮.Func, LinearIndependent A fun b => (𝒜.loc a).schemesCurvesDef_750.mvpolyPolyCoeffDef y
      ((𝒜.loc a).schemesCurvesDef_320.schemesCurvesDef_20 ((𝒜.loc a).schemesCurvesDef_750.func (β b)))

end MatrixLinearNs52

noncomputable def MatrixLinearNs708.value_2 (𝒮 : MatrixLinearNs708 k) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (f : 𝒮.Frame) (P : MvPolynomial 𝒮.Coord 𝒮.Red) : A :=
  eval₂ x (fun i => δ (𝒮.frame f i)) P

structure MatrixLinearNs52.AbelianHeightsNs520 {𝒮 : MatrixLinearNs708 k} (𝒜 : MatrixLinearNs52 𝒮) (p : ℕ)
    (P : 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop where
  totalDegree_le : ∀ f, (P f).totalDegree ≤ 𝒮.dim
  coeff_mem : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
    ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.mvpolyPolyIdealDef p ∧ (P f).coeff I ∈ 𝒮.grade d
  translate : ∀ f (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
    eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P f) = eval₂ x t (P f)
  cross : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.CoreArithmeticNs150 x →
    CoreArithmeticNs1076 p (x.comp 𝒮.red) 1 δ → ∀ f f',
      x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f (P f) =
        x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.value_2 x δ f' (P f')

def IsMvpolyPolyPrimeExistsPred16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮), ∃ P : 𝒮.ArtinGaloisNs38 → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red,
      (∀ l, 𝒜.AbelianHeightsNs520 p (P l)) ∧
      ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.Regular2 x →
        x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def IsPrimeExistsPred174 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : MatrixLinearNs708 k)
    (𝒜 : MatrixLinearNs52 𝒮) (D : Type) [Finite D] (A : D → Type) [∀ j, Field (A j)]
    [∀ j, Algebra k (A j)] (x : ∀ j, 𝒮.Red →ₐ[k] A j) (t : ∀ j, 𝒮.Coord → A j)
    (f : D → 𝒮.Frame), (∀ j, 𝒜.Regular2 (x j : 𝒮.Red →+* A j)) →
    (∀ j, x j (𝒮.red (𝒮.jacobian (f j))) ≠ 0) →
      ∃ P, 𝒜.AbelianHeightsNs520 p P ∧ ∀ j, eval₂ (x j : 𝒮.Red →+* A j) (t j) (P (f j)) ≠ 0

end Arithmetic2.AbelianHeights.MatrixLinearNs24
