import Proofs.General.AuxLemmas610

noncomputable section

open CategoryTheory AlgebraicGeometry aux_sym_5167.V.aux_sym_956

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def schemeAlgHomDef_12 (Y : AuxNs400 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.aux_sym_7565 b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.aux_sym_7565 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.aux_sym_7565 b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.aux_sym_7565 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.aux_sym_7565 b) ∉ q.asIdeal

theorem iff_of_scheme_lem_19 {Y : AuxNs400 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : schemeAlgHomDef_14 Y f η ↔ ∃ ι, schemeAlgHomDef_12 Y f η ι := Iff.rfl

variable (K) in
abbrev aux_decl_903 : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def auxDef_704 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (aux_decl_903 K) ⤳ x

theorem of_subalgebra_lem_29 {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def localizationRingHomSubalgebraDef (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (of_subalgebra_lem_29 q)

def idealLocalizationRingHomDef_4 : Localization.AtPrime (aux_decl_903 K).asIdeal →+* K :=
  IsLocalization.lift (M := (aux_decl_903 K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def schemeRingHomDef_15 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : auxDef_704 η) (x : X) :
    X.presheaf.stalk x →+* K :=
  idealLocalizationRingHomDef_4.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (aux_decl_903 K) ≫
    (Spec.stalkIso _ _).hom).hom

def sheafIdealDef {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem alg_hom_eq_of_subalgebra_lem_5 (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    localizationRingHomSubalgebraDef A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs3109
