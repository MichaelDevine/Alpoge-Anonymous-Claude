module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurves
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter Arithmetic2.V.SchemeSetting

abbrev Place (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace Place
variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : Place F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def LiesOver2 {k : Type} [Field k] [NumberField k] [Algebra k F] (w : Place F) (v : Place k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end Place

def discrFinrankLogDef_2 (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def IsPartOfParameters {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure SchemesCurvesPointsNs (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] SchemesCurvesPointsNs.isIntegral SchemesCurvesPointsNs.isProper SchemesCurvesPointsNs.smooth SchemesCurvesPointsNs.algebra

namespace SchemesCurvesPointsNs
variable {k : Type} [Field k] (V : SchemesCurvesPointsNs k)

abbrev K : Type := V.X.functionField

structure CoreArithmeticNs62 (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def CoreArithmeticNs62.value_2 {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def IsUnitAt (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ PolynomialRingsNs314 x f ∧ PolynomialRingsNs314 x f⁻¹

def MvpolyPolyIdealStruct80 (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, PolynomialRingsNs314 x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def finrankSubmoduleMatrixDef (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def IsIdealSumExistsPred (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, PolynomialRingsNs314 x (c a)) ∧
    (∀ a i, PolynomialRingsNs314 x (z a i)) ∧ ω = ∑ a, c a • finrankSubmoduleMatrixDef (z a)

variable (V) in
structure SchemesCurvesNs8 where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt y (eqn x / eqn y)

namespace SchemesCurvesNs8
variable (D : V.SchemesCurvesNs8)

def IsSchemesCurvesMemPred18 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt x (f / D.eqn x)

def supp_eventually_lem : Set V.X := {x | ¬ IsUnitAt x (D.eqn x)}

def AbelianHeightsNs520 (m : ℕ) (f : V.K) : Prop := ∀ x, PolynomialRingsNs314 x (f * D.eqn x ^ m)

def MatrixLinearNs2662 : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.AbelianHeightsNs520 m f})

def IsSchemesCurvesIffPred46 (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsIdealSumExistsPred x (f • ω) ↔ PolynomialRingsNs314 x (f * D.eqn x)

def WittSubspaceNs614 : Prop := ∃ ω, D.IsSchemesCurvesIffPred46 ω

def IsClosedExistsPred2 : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ HasNormalCrossings h
end SchemesCurvesNs8

variable (V) in
def SchemesCurvesNs790 : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.CoreArithmeticNs62 F → Place F → ℝ

def SchemesCurvesNs8.IsLogAbsExistsPred14 (D : V.SchemesCurvesNs8) (l : V.SchemesCurvesNs790) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.IsSchemesCurvesMemPred18 U f ∧
    MvpolyPolyIdealStruct80 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∉ D.supp_eventually_lem → (∀ j, w.norm (P.value_2 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value_2 f))| ≤ Real.log (w.bound N')

namespace SchemesCurvesNs790
variable (l : V.SchemesCurvesNs790) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F)

def height_2 : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (Place k))

def IsFinrankSumExistsPred : ℝ := (∑ᶠ (w : Place F) (_ : ∃ v ∈ S, w.LiesOver2 v), l F P w) / finrank k F

def idealDef_112 : ℝ := (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver2 v), min (l F P w) w.logNorm) / finrank k F
end SchemesCurvesNs790

end SchemesCurvesPointsNs
end Arithmetic2.CompleteVarieties
