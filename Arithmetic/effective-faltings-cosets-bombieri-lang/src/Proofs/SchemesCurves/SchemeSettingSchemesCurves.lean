module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

universe u

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial

def IsSchemesCurvesPropPred (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def SchemesCurvesNs636 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsSchemesCurvesPropPred (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def PolynomialRingsNs314 {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)

structure SchemesCurvesNs610 (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
  M : ℕ
  coord : Fin (M + 1) → X.functionField
  core_arithmetic_ne_zero_lem_780 : ∀ i, coord i ≠ 0
  artin_galois_eq_lem_7100 : Fin (M + 1) → X.affineOpens
  mvpoly_poly_eq_lem_1330 : ∀ b x, x ∈ (artin_galois_eq_lem_7100 b).1 ↔ ∀ i, PolynomialRingsNs314 x (coord i / coord b)
  prop_fld_1276 : ∀ x, ∃ b, x ∈ (artin_galois_eq_lem_7100 b).1
  prop_fld_1564 : ∀ b y, (∀ x ∈ (artin_galois_eq_lem_7100 b).1, PolynomialRingsNs314 x y) ↔
    y ∈ Algebra.adjoin k (Set.range fun i => coord i / coord b)

attribute [instance] SchemesCurvesNs610.isIntegral SchemesCurvesNs610.isProper
  SchemesCurvesNs610.smooth SchemesCurvesNs610.algebra

namespace SchemesCurvesNs610

variable {k : Type} [Field k] (V : SchemesCurvesNs610 k)

abbrev K : Type := V.X.functionField

noncomputable def const : k →+* Γ(V.X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.toBase.appTop).hom

structure CoreArithmeticNs62 (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  iso : V.X.residueField pt ≃+* F
  prop_fld_294 : ∀ c : k,
    iso ((V.X.residue pt).hom (V.X.presheaf.germ ⊤ pt trivial (V.const c))) = algebraMap k F c

variable {V}

def IsSchemesCurvesPropPred26 {F : Type} [Field F] [Algebra k F] (P : V.CoreArithmeticNs62 F) {ι E : Type}
    [AddCommGroup E] [Module V.K E] (v : ι → E) (z : ι → F) : Prop :=
  ∃ (w : E) (a : ι → V.X.presheaf.stalk P.pt), w ≠ 0 ∧
    (∀ i, v i = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w) ∧ (∃ i, IsUnit (a i)) ∧
      ∀ i, z i = P.iso ((V.X.residue P.pt).hom (a i))

variable (V)

def IsIdealSumExistsPred (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.X.presheaf.stalk x) (a : Fin T → Fin V.dim → V.X.presheaf.stalk x),
    ω = ∑ τ, algebraMap _ V.K (c τ) • exteriorPower.ιMulti V.K V.dim
      (fun i => KaehlerDifferential.D k V.K (algebraMap _ V.K (a τ i)))

def IsMvpolyPolyIdealExistsPred140 (D : V.X.IdealSheafData) (a : ℕ) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∀ x : V.X, ∃ b, x ∈ (V.artin_galois_eq_lem_7100 b).1 ∧ ∃ (U : V.X.affineOpens) (hx : x ∈ U.1) (h : Γ(V.X, U.1)),
    D.ideal U = Ideal.span {h} ∧
    V.IsIdealSumExistsPred x
      ((algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) * (V.coord 0 / V.coord b) ^ a) • ω)

def IsWittMvpolyPropPred12 [NumberField k] (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) : Prop :=
  (∃ e, g.IsHomogeneous e) ∧ ∀ x ∈ D.support, ∀ b, x ∈ (V.artin_galois_eq_lem_7100 b).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.coord i / V.coord b) (g.map (algebraMap (𝓞 k) k))

def IsPrimeSpectrumIdealPropPred [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (y : Fin (V.M + 1) → F) (w : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ g, V.IsWittMvpolyPropPred12 D g → ∃ b, y b ≠ 0 ∧ (∀ i, w.valuation F (y i) ≤ w.valuation F (y b)) ∧
    w.valuation F (aeval (fun i => y i / y b) (g.map (algebraMap (𝓞 k) k))) < 1

noncomputable def idealDef_112 [NumberField k] (D : V.X.IdealSheafData) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F) : ℝ :=
  (∑ᶠ (w : HeightOneSpectrum (𝓞 F)) (_ : V.IsPrimeSpectrumIdealPropPred D y w),
    Real.log (Ideal.absNorm w.asIdeal)) / finrank k F

end SchemesCurvesNs610

end Arithmetic2.V.SchemeSetting
