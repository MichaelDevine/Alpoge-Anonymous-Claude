import Mathlib

section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def AuxNs5008 {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (f : Γ(X, U.1)),
    x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f}

def AuxNs5124 {X X' : Scheme.{u}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop :=
  AuxNs5008 (I.comap π) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ X), AuxNs5008 (I.comap g) →
      ∃! h : W ⟶ X', h ≫ π = g

structure AuxStruct71 (X : Scheme.{u}) : Type (u + 1) where
  length : ℕ
  aux_sym_8097 : ℕᵒᵖ ⥤ Scheme.{u}
  isoZero : aux_sym_8097.obj (op 0) ≅ X
  center : ∀ i : ℕ, (aux_sym_8097.obj (op i)).IdealSheafData
  fld_1324 : ∀ i : ℕ, i < length →
    AuxNs5124 (aux_sym_8097.map (homOfLE (Nat.le_succ i)).op) (center i)

namespace AuxStruct71

variable {X : Scheme.{u}}

abbrev auxDef_136 (s : AuxStruct71 X) (i : ℕ) : Scheme.{u} := s.aux_sym_8097.obj (op i)

def aux_decl_44 (s : AuxStruct71 X) {i i' : ℕ} (h : i ≤ i') : s.auxDef_136 i' ⟶ s.auxDef_136 i :=
  s.aux_sym_8097.map (homOfLE h).op

def aux_sym_1013 (s : AuxStruct71 X) (i : ℕ) : s.auxDef_136 (i + 1) ⟶ s.auxDef_136 i :=
  s.aux_decl_44 (Nat.le_succ i)

def aux_sym_535 (s : AuxStruct71 X) (i : ℕ) : s.auxDef_136 i ⟶ X :=
  s.aux_decl_44 (Nat.zero_le i) ≫ s.isoZero.hom

abbrev top (s : AuxStruct71 X) : Scheme.{u} := s.auxDef_136 s.length

def auxDef_109 (s : AuxStruct71 X) : s.top ⟶ X := s.aux_sym_535 s.length

theorem aux_eq_lem_4611 (s : AuxStruct71 X) {i i' : ℕ} (h : i ≤ i') :
    s.aux_decl_44 h ≫ s.aux_sym_535 i = s.aux_sym_535 i' :=
  Eq.trans (Category.assoc (s.aux_decl_44 h) (s.aux_decl_44 (Nat.zero_le i)) s.isoZero.hom).symm
    (congrArg (fun g => g ≫ s.isoZero.hom)
      (show s.aux_decl_44 h ≫ s.aux_decl_44 (Nat.zero_le i) = s.aux_decl_44 (Nat.zero_le i') from
        (s.aux_sym_8097.map_comp (homOfLE h).op (homOfLE (Nat.zero_le i)).op).symm))

def schemeDef_5 (s : AuxStruct71 X) {X' : Scheme.{u}} (φ : X' ⟶ X) {i i' : ℕ} (h : i ≤ i') :
    pullback φ (s.aux_sym_535 i') ⟶ pullback φ (s.aux_sym_535 i) :=
  pullback.map φ (s.aux_sym_535 i') φ (s.aux_sym_535 i) (𝟙 X') (s.aux_decl_44 h) (𝟙 X)
    ((Category.comp_id φ).trans (Category.id_comp φ).symm)
    ((Category.comp_id (s.aux_sym_535 i')).trans (s.aux_eq_lem_4611 h).symm)

def auxDef_8758 (s : AuxStruct71 X) (S : Set X) : Prop :=
  ∀ i : ℕ, i < s.length → ∀ x ∈ (s.center i).support, (s.aux_sym_535 i).base x ∈ S

end AuxStruct71

def aux_sym_6247 {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    TopologicalSpace.Closeds X :=
  ⟨(f.smoothLocus : Set X)ᶜ, isClosed_compl_iff.mpr f.smoothLocus.isOpen⟩

def schemeSheafDef_13 {X X' : Scheme.{u}} (f : X' ⟶ X) (S : TopologicalSpace.Closeds X) :
    X'.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f.base ⁻¹' (S : Set X), IsClosed.preimage f.base.hom.continuous S.2⟩

def idealLocalRingDef (R : Type v) [CommRing R] [IsLocalRing R] (n : ℕ)
    (x : Fin n → R) : Prop :=
  Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R ∧ (n : WithBot ℕ∞) = ringKrullDim R

def AuxNs4531 {Y : Scheme.{u}} (D : Y.IdealSheafData) : Prop :=
  ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) ∧
    ∃ (U : Y.affineOpens) (hy : y ∈ U.1) (n : ℕ) (f : Fin n → Γ(Y, U.1)) (J : Finset (Fin n)),
      idealLocalRingDef (Y.presheaf.stalk y) n
          (fun i => Y.presheaf.germ U.1 y hy (f i)) ∧
        D.ideal U = Ideal.span {∏ i ∈ J, f i}

def AuxNs3978 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct71 X') (s : AuxStruct71 X) :
    Prop :=
  ∃ (r : ℕ → ℕ)
    (e : ∀ i, i ≤ s'.length →
      @CategoryTheory.Iso Scheme.{u} _ (s'.auxDef_136 i) (pullback φ (s.aux_sym_535 (r i)))),
    (∀ i, i < s'.length → r i < s.length) ∧
    (∀ i j, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i, i < s.length →
      ((∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.aux_sym_535 i))).support) ↔
        ∃ j, j < s'.length ∧ r j = i)) ∧
    (∀ i, ∀ hi : i ≤ s'.length,
      (e i hi).hom ≫ pullback.fst φ (s.aux_sym_535 (r i)) = s'.aux_sym_535 i) ∧
    (∀ i, ∀ hi : i < s'.length, ∀ hr : r i ≤ r (i + 1),
      s'.aux_sym_1013 i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ s.schemeDef_5 φ hr) ∧
    (∀ i, ∀ hi : i < s'.length,
      s'.center i
        = (s.center (r i)).comap ((e i hi.le).hom ≫ pullback.snd φ (s.aux_sym_535 (r i))))

abbrev schemeAlgHomDef_5 (k K : Type u) [Field k] [Field K] [Algebra k K] :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

abbrev aux_sym_125 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : Scheme.{u} :=
  pullback p (schemeAlgHomDef_5 k K)

abbrev schemeDef_148 {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] : aux_sym_125 p K ⟶ X :=
  pullback.fst p (schemeAlgHomDef_5 k K)

abbrev schemeDef_229 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (K : Type u) [Field K] [Algebra k K] :
    aux_sym_125 p K ⟶ Spec (CommRingCat.of K) :=
  pullback.snd p (schemeAlgHomDef_5 k K)

abbrev schemeDef_214 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AuxStruct71 X

def schemeDef_160 (R : schemeDef_214.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    AlgebraicGeometry.Smooth ((R k X f).auxDef_109 ≫ f) ∧
    AlgebraicGeometry.IsProper (R k X f).auxDef_109 ∧
    CategoryTheory.IsIso
      (AlgebraicGeometry.morphismRestrict (R k X f).auxDef_109 f.smoothLocus) ∧
    Dense ((R k X f).auxDef_109.base ⁻¹' (f.smoothLocus : Set X)) ∧
    (R k X f).auxDef_8758 ((aux_sym_6247 f : TopologicalSpace.Closeds X) : Set X) ∧
    AuxNs4531 (schemeSheafDef_13 (R k X f).auxDef_109 (aux_sym_6247 f))

def schemeDef_281 (R : schemeDef_214.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ],
    φ ≫ f = f' → AuxNs3978 φ (R k X' f') (R k X f)

def schemeDef_243 (R : schemeDef_214.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X]
    (K : Type u) [Field K] [CharZero K] [Algebra k K]
    [AlgebraicGeometry.IsReduced (aux_sym_125 f K)],
    AuxNs3978 (schemeDef_148 f K)
      (R K (aux_sym_125 f K) (schemeDef_229 f K)) (R k X f)

def auxDef_3075 : Prop :=
  ∃ R : schemeDef_214.{u},
    schemeDef_160 R ∧ schemeDef_281 R ∧ schemeDef_243 R

def schemeDef_152 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X),
      AlgebraicGeometry.Smooth (π ≫ f) ∧
      AlgebraicGeometry.IsProper π ∧
      CategoryTheory.IsIso (AlgebraicGeometry.morphismRestrict π f.smoothLocus) ∧
      Dense (π.base ⁻¹' (f.smoothLocus : Set X))

end AuxNs6572

end

end
