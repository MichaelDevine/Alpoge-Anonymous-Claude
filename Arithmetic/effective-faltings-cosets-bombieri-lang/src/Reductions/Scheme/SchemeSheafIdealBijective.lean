import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Derivation.DerivationSubmoduleIdeal3
import Reductions.Derivation.DerivationKaehlerSubmoduleMem2
import Reductions.Scheme.SchemeSheafKaehler

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

private theorem aux_bijective_lem_49 {A B : CommRingCat.{u}} (i : A ≅ B) :
    Function.Bijective i.hom.hom :=
  ConcreteCategory.bijective_of_isIso i.hom

private theorem ideal_comap_eq_of_ring_hom_lem {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (ψ : B →+* A) (h1 : ∀ a, ψ (φ a) = a) (h2 : ∀ b, φ (ψ b) = b) (J : Ideal A) :
    Ideal.map φ J = Ideal.comap ψ J := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap, h1]
    exact ha
  · intro x hx
    rw [Ideal.mem_comap] at hx
    have hmem := Ideal.mem_map_of_mem φ hx
    rwa [h2 x] at hmem

private theorem comap_of_scheme_sheaf_lem_94 {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (V : X.affineOpens) (hU : IsAffineOpen (f ''ᵁ (V : X.Opens)))
    (e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens))) :
    (I.comap f).ideal V =
      (I.ideal ⟨f ''ᵁ (V : X.Opens), hU⟩).map
        (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I f V]
  have happ : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e = (f.appIso (V : X.Opens)).hom :=
    (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  rw [happ]
  have h1 : ∀ a, (f.appIso (V : X.Opens)).inv.hom ((f.appIso (V : X.Opens)).hom.hom a) = a :=
    fun a => CommRingCat.inv_hom_apply (f.appIso (V : X.Opens)) a
  have h2 : ∀ b, (f.appIso (V : X.Opens)).hom.hom ((f.appIso (V : X.Opens)).inv.hom b) = b :=
    fun b => CommRingCat.hom_inv_apply (f.appIso (V : X.Opens)) b
  exact (ideal_comap_eq_of_ring_hom_lem _ _ h1 h2 _).symm

private theorem bijective_of_scheme_lem_3 {Z W : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f]
    (V : W.Opens) (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) :
    Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (Scheme.Hom.appIso_hom' f V).symm
  rw [h]
  exact aux_bijective_lem_49 (f.appIso V)

private theorem eq_of_scheme_lem_71 (K : Type u) [CommRing K] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V e).hom (schemeRingHomDef_31 K q U a) = schemeRingHomDef_31 K (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (schemeRingHomDef_31 K q U)
      = schemeRingHomDef_31 K (f ≫ q) V := by
    rw [scheme_lem_8, scheme_lem_8, ← CommRingCat.hom_comp, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

private theorem ideal_of_ring_hom_alg_hom_lem (K : Type u) [CommRing K]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (φ : S →+* S') (hφ : Function.Bijective φ)
    (hcomp : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    [Module.FinitePresentation S Ω[S⁄K]]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (idealDef_24 K P r J) =
      idealDef_24 K (Ideal.map φ P) r (Ideal.map φ J) := by
  let _ : Algebra S S' := φ.toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective (hr := isUnit_one) (H := hφ)
  exact alg_hom_of_kaehler_ideal_lem_2 K (1 : S) hP r J

private theorem ideal_of_scheme_lem_2 (K : Type u) [CommRing K] [IsNoetherianRing K]
    {Z W : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : W ⟶ Z) [LocallyOfFiniteType (f ≫ q)]
    (U : Z.affineOpens) (V : W.affineOpens) (e : (V : W.Opens) ≤ f ⁻¹ᵁ (U : Z.Opens))
    (hbij : Function.Bijective (f.appLE (U : Z.Opens) (V : W.Opens) e).hom)
    (P A : Ideal Γ(Z, (U : Z.Opens))) (r : ℕ) :
    Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
        (@idealDef_24 K _ _ _ (schemeDef_172 K q (U : Z.Opens)) P r A) =
      @idealDef_24 K _ _ _ (schemeDef_172 K (f ≫ q) (V : W.Opens))
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom P) r
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom A) := by
  have hfp := @kaehler_of_scheme_alg_hom_lem K _ _ Z q _ U
    (schemeDef_172 K q (U : Z.Opens)) (alg_hom_eq_of_scheme_lem_2 K q (U : Z.Opens))
  have hno := @aux_lem_14163 K _ _ Z q _ U
    (schemeDef_172 K q (U : Z.Opens)) (alg_hom_eq_of_scheme_lem_2 K q (U : Z.Opens))
  have hP : P.FG := IsNoetherian.noetherian P
  have hcomp : ∀ a : K, (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
      (@algebraMap K Γ(Z, (U : Z.Opens)) _ _ (schemeDef_172 K q (U : Z.Opens)) a) =
      @algebraMap K Γ(W, (V : W.Opens)) _ _ (schemeDef_172 K (f ≫ q) (V : W.Opens)) a := by
    intro a
    rw [alg_hom_eq_of_scheme_lem_2, alg_hom_eq_of_scheme_lem_2]
    exact eq_of_scheme_lem_71 K q f (U : Z.Opens) (V : W.Opens) e a
  exact @ideal_of_ring_hom_alg_hom_lem K _ Γ(Z, (U : Z.Opens)) Γ(W, (V : W.Opens)) _ _
    (schemeDef_172 K q (U : Z.Opens)) (schemeDef_172 K (f ≫ q) (V : W.Opens))
    (f.appLE (U : Z.Opens) (V : W.Opens) e).hom hbij hcomp hfp P hP r A

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  (g : Y ⟶ X) [IsOpenImmersion g] [LocallyOfFiniteType (g ≫ p)]

theorem comap_of_sheaf_lem_15
    (P A : X.IdealSheafData) (r : ℕ) (V : Y.affineOpens) :
    ((schemeSheafDef_30 k p P r A).comap g).ideal V =
      (schemeSheafDef_30 k (g ≫ p) (P.comap g) r (A.comap g)).ideal V := by
  have hU : IsAffineOpen (g ''ᵁ (V : Y.Opens)) := V.2.image_of_isOpenImmersion g
  have e : (V : Y.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : Y.Opens)) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hbij : Function.Bijective
      (g.appLE (g ''ᵁ (V : Y.Opens)) (V : Y.Opens) e).hom :=
    bijective_of_scheme_lem_3 g (V : Y.Opens) e
  rw [comap_of_scheme_sheaf_lem_94 _ g V hU e, of_scheme_sheaf_lem_153,
    of_scheme_sheaf_lem_153, comap_of_scheme_sheaf_lem_94 P g V hU e,
    comap_of_scheme_sheaf_lem_94 A g V hU e]
  exact ideal_of_scheme_lem_2 k p g ⟨g ''ᵁ (V : Y.Opens), hU⟩ V e hbij _ _ r

theorem comap_of_sheaf_lem_6
    (P A : X.IdealSheafData) (r : ℕ) :
    (schemeSheafDef_30 k p P r A).comap g =
      schemeSheafDef_30 k (g ≫ p) (P.comap g) r (A.comap g) :=
  Scheme.IdealSheafData.ext
    (funext fun V => comap_of_sheaf_lem_15 k p g P A r V)

end AuxNs6572
