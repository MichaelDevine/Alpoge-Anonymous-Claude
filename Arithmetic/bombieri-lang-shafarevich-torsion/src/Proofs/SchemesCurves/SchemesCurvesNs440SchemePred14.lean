import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart3

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def IsSchemePropPred14 (Y : ArtinGaloisNs80 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.artin_galois_eq_lem_7100 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal

theorem schemes_curves_iff_of_scheme_lem_20 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : IsSchemePropPred18 Y f η ↔ ∃ ι, IsSchemePropPred14 Y f η ι := Iff.rfl

variable (K) in
abbrev schemeDef_232 : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def IsIdealPrimeSchemeEqPred {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (schemeDef_232 K) ⤳ x

theorem schemes_curves_prop_of_ideal_prime_lem_8 {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def idealPrimePrimeDef (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (schemes_curves_prop_of_ideal_prime_lem_8 q)

def idealPrimeDef_10 : Localization.AtPrime (schemeDef_232 K).asIdeal →+* K :=
  IsLocalization.lift (M := (schemeDef_232 K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def schemeDef_114 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : IsIdealPrimeSchemeEqPred η) (x : X) :
    X.presheaf.stalk x →+* K :=
  idealPrimeDef_10.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (schemeDef_232 K) ≫
    (Spec.stalkIso _ _).hom).hom

def IsIdealPrimeAbsExistsPred4 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem schemes_curves_eq_of_prime_lem_8 (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    idealPrimePrimeDef A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440
