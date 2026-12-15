import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def SchemesCurvesNs714 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def SchemesCurvesNs742 {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  SchemesCurvesNs714 (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), SchemesCurvesNs714 (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure SchemesCurvesNs174 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  tower : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : tower.obj (op 0) ≅ X
  center : ∀ i : ℕ, (tower.obj (op i)).IdealSheafData
  prop_fld_1030 : ∀ i : ℕ, i < length →
    SchemesCurvesNs742 (tower.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace SchemesCurvesNs174

variable {X : Scheme.{u}}

abbrev IsAbsEqPred4 (s : SchemesCurvesNs174 X) (i : ℕ) : Scheme.{u} := s.tower.obj (op i)

def ideal_prime_eq_zero_lem (s : SchemesCurvesNs174 X) {i i' : ℕ} (h : i ≤ i') : s.IsAbsEqPred4 i' ⟶ s.IsAbsEqPred4 i :=
  s.tower.map (homOfLE h).op

def schemesCurvesDef_78 (s : SchemesCurvesNs174 X) (i : ℕ) : s.IsAbsEqPred4 (i + 1) ⟶ s.IsAbsEqPred4 i :=
  s.ideal_prime_eq_zero_lem (Nat.le_succ i)

def schemesCurvesDef_52 (s : SchemesCurvesNs174 X) (i : ℕ) : s.IsAbsEqPred4 i ⟶ X :=
  s.ideal_prime_eq_zero_lem (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : SchemesCurvesNs174 X) : Scheme.{u} := s.IsAbsEqPred4 s.length

def schemesCurvesDef_12 (s : SchemesCurvesNs174 X) : s.top ⟶ X := s.schemesCurvesDef_52 s.length

theorem schemes_curves_eq_lem_1100 (s : SchemesCurvesNs174 X) {i i' : ℕ} (h : i ≤ i') :
    s.ideal_prime_eq_zero_lem h ≫ s.schemesCurvesDef_52 i = s.schemesCurvesDef_52 i' :=
  Eq.trans (Category.assoc (s.ideal_prime_eq_zero_lem h) (s.ideal_prime_eq_zero_lem (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.ideal_prime_eq_zero_lem h ≫ s.ideal_prime_eq_zero_lem (Nat.zero_le i) = s.ideal_prime_eq_zero_lem (Nat.zero_le i') from
        (s.tower.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def schemeDef_2 (s : SchemesCurvesNs174 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.schemesCurvesDef_52 i') ⟶ pullback φ (s.schemesCurvesDef_52 i) :=
  pullback.map φ (s.schemesCurvesDef_52 i') φ (s.schemesCurvesDef_52 i) (𝟙 X') (s.ideal_prime_eq_zero_lem h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.schemesCurvesDef_52 i')).trans (s.schemes_curves_eq_lem_1100 h).symm)

def IsSuppSchemeLtPred4 (s : SchemesCurvesNs174 X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.schemesCurvesDef_52 i).base x ∈ S

end SchemesCurvesNs174

def schemeDef_152 {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def idealSchemeDef_26 {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def IsSchemesCurvesPropPred (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def SchemesCurvesNs636 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      IsSchemesCurvesPropPred (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def SchemesCurvesNs566 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : SchemesCurvesNs174 X') (s : SchemesCurvesNs174 X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.IsAbsEqPred4 i) (pullback φ (s.schemesCurvesDef_52 (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.schemesCurvesDef_52 i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.schemesCurvesDef_52 (r i)) = s'.schemesCurvesDef_52 i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.schemesCurvesDef_78 i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.schemeDef_2 φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.schemesCurvesDef_52 (r i))))

abbrev schemesCurvesDef_136 (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev injDef {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (schemesCurvesDef_136 k K)

abbrev schemeDef_130 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : injDef p K ⟶ X :=
  pullback.fst p (schemesCurvesDef_136 k K)

abbrev schemeDef_236 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    injDef p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (schemesCurvesDef_136 k K)

abbrev SchemeStruct64 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    SchemesCurvesNs174 X

def SchemeStruct48 (R : SchemeStruct64.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).schemesCurvesDef_12 ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).schemesCurvesDef_12 ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).schemesCurvesDef_12 f.smoothLocus) ∧
    Dense ((R k X f).schemesCurvesDef_12.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).IsSuppSchemeLtPred4 ((schemeDef_152 f : TopologicalSpace.Closeds X) : Set X) ∧
    SchemesCurvesNs636 (idealSchemeDef_26 (R k X f).schemesCurvesDef_12 (schemeDef_152 f))

def SchemeStruct80 (R : SchemeStruct64.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → SchemesCurvesNs566 φ (R k X' f') (R k X f)

def SchemeStruct74 (R : SchemeStruct64.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (injDef f K)],
    SchemesCurvesNs566 (schemeDef_130 f K)
      (R K (injDef f K) (schemeDef_236 f K)) (R k X f)

def IsSchemesCurvesExistsPred40 : Prop :=
  ∃ R : SchemeStruct64.{u},
    SchemeStruct48 R ∧ SchemeStruct80 R ∧ SchemeStruct74 R

def SchemeStruct44 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end SchemesCurvesNs936

end

end
