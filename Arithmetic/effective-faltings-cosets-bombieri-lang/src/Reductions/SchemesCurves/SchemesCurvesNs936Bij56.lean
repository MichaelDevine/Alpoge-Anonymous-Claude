import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.MatrixLinear.SchemesCurvesNs936SubmoduleIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart5

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

private theorem bij_prop_lem_56 {A B : CommRingCat.{u}} (i : A ≅ B) :
    Function.Bijective i.hom.hom :=
  ConcreteCategory.bijective_of_isIso i.hom

private theorem ideal_eq_lem_18 {A B : Type u} [CommRing A] [CommRing B]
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

private theorem schemes_curves_eq_of_ideal_scheme_lem_982 {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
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
  exact (ideal_eq_lem_18 _ _ h1 h2 _).symm

private theorem bij_prop_of_scheme_lem_6 {Z W : Scheme.{u}} (f : W ⟶ Z) [IsOpenImmersion f]
    (V : W.Opens) (e : V ≤ f ⁻¹ᵁ (f ''ᵁ V)) :
    Function.Bijective (f.appLE (f ''ᵁ V) V e).hom := by
  have h : f.appLE (f ''ᵁ V) V e = (f.appIso V).hom := (Scheme.Hom.appIso_hom' f V).symm
  rw [h]
  exact bij_prop_lem_56 (f.appIso V)

private theorem schemes_curves_eq_of_scheme_lem_136 (K : Type u) [CommRing K] {Z W : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of K)) (f : W ⟶ Z) (U : Z.Opens) (V : W.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (a : K) :
    (f.appLE U V e).hom (schemeDef_282 K q U a) = schemeDef_282 K (f ≫ q) V a := by
  have key : (f.appLE U V e).hom.comp (schemeDef_282 K q U)
      = schemeDef_282 K (f ≫ q) V := by
    rw [scheme_eq_lem_26, scheme_eq_lem_26, ← CommRingCat.hom_comp, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact DFunLike.congr_fun key a

private theorem ideal_eq_of_bij_lem_2 (K : Type u) [CommRing K]
    {S S' : Type u} [CommRing S] [CommRing S'] [Algebra K S] [Algebra K S']
    (φ : S →+* S') (hφ : Function.Bijective φ)
    (hcomp : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a)
    [Module.FinitePresentation S Ω[S⁄K]]
    {P : Ideal S} (hP : P.FG) (r : ℕ) (J : Ideal S) :
    Ideal.map φ (idealAbsDef_10 K P r J) =
      idealAbsDef_10 K (Ideal.map φ P) r (Ideal.map φ J) := by
  let _ : Algebra S S' := φ.toAlgebra
  have : IsScalarTower K S S' := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
  have : IsLocalization.Away (1 : S) S' :=
    IsLocalization.away_of_isUnit_of_bijective (hr := isUnit_one) (H := hφ)
  exact schemes_curves_eq_of_ideal_lem_320 K (1 : S) hP r J

private theorem ideal_prop_of_bij_lem (K : Type u) [CommRing K] [IsNoetherianRing K]
    {Z W : Scheme.{u}} (q : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (f : W ⟶ Z) [LocallyOfFiniteType (f ≫ q)]
    (U : Z.affineOpens) (V : W.affineOpens) (e : (V : W.Opens) ≤ f ⁻¹ᵁ (U : Z.Opens))
    (hbij : Function.Bijective (f.appLE (U : Z.Opens) (V : W.Opens) e).hom)
    (P A : Ideal Γ(Z, (U : Z.Opens))) (r : ℕ) :
    Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
        (@idealAbsDef_10 K _ _ _ (schemesCurvesDef_540 K q (U : Z.Opens)) P r A) =
      @idealAbsDef_10 K _ _ _ (schemesCurvesDef_540 K (f ≫ q) (V : W.Opens))
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom P) r
        (Ideal.map (f.appLE (U : Z.Opens) (V : W.Opens) e).hom A) := by
  have hfp := @schemes_curves_finite_of_scheme_lem_8 K _ _ Z q _ U
    (schemesCurvesDef_540 K q (U : Z.Opens)) (schemes_curves_eq_of_scheme_lem_832 K q (U : Z.Opens))
  have hno := @schemes_curves_prop_lem_690 K _ _ Z q _ U
    (schemesCurvesDef_540 K q (U : Z.Opens)) (schemes_curves_eq_of_scheme_lem_832 K q (U : Z.Opens))
  have hP : P.FG := IsNoetherian.noetherian P
  have hcomp : ∀ a : K, (f.appLE (U : Z.Opens) (V : W.Opens) e).hom
      (@algebraMap K Γ(Z, (U : Z.Opens)) _ _ (schemesCurvesDef_540 K q (U : Z.Opens)) a) =
      @algebraMap K Γ(W, (V : W.Opens)) _ _ (schemesCurvesDef_540 K (f ≫ q) (V : W.Opens)) a := by
    intro a
    rw [schemes_curves_eq_of_scheme_lem_832, schemes_curves_eq_of_scheme_lem_832]
    exact schemes_curves_eq_of_scheme_lem_136 K q f (U : Z.Opens) (V : W.Opens) e a
  exact @ideal_eq_of_bij_lem_2 K _ Γ(Z, (U : Z.Opens)) Γ(W, (V : W.Opens)) _ _
    (schemesCurvesDef_540 K q (U : Z.Opens)) (schemesCurvesDef_540 K (f ≫ q) (V : W.Opens))
    (f.appLE (U : Z.Opens) (V : W.Opens) e).hom hbij hcomp hfp P hP r A

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
  (g : Y ⟶ X) [IsOpenImmersion g] [LocallyOfFiniteType (g ≫ p)]

theorem schemes_curves_eq_of_ideal_lem_398
    (P A : X.IdealSheafData) (r : ℕ) (V : Y.affineOpens) :
    ((idealAbsDef_16 k p P r A).comap g).ideal V =
      (idealAbsDef_16 k (g ≫ p) (P.comap g) r (A.comap g)).ideal V := by
  have hU : IsAffineOpen (g ''ᵁ (V : Y.Opens)) := V.2.image_of_isOpenImmersion g
  have e : (V : Y.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : Y.Opens)) := by
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hbij : Function.Bijective
      (g.appLE (g ''ᵁ (V : Y.Opens)) (V : Y.Opens) e).hom :=
    bij_prop_of_scheme_lem_6 g (V : Y.Opens) e
  rw [schemes_curves_eq_of_ideal_scheme_lem_982 _ g V hU e, schemes_curves_eq_of_ideal_scheme_lem_544,
    schemes_curves_eq_of_ideal_scheme_lem_544, schemes_curves_eq_of_ideal_scheme_lem_982 P g V hU e,
    schemes_curves_eq_of_ideal_scheme_lem_982 A g V hU e]
  exact ideal_prop_of_bij_lem k p g ⟨g ''ᵁ (V : Y.Opens), hU⟩ V e hbij _ _ r

theorem schemes_curves_eq_of_ideal_lem_194
    (P A : X.IdealSheafData) (r : ℕ) :
    (idealAbsDef_16 k p P r A).comap g =
      idealAbsDef_16 k (g ≫ p) (P.comap g) r (A.comap g) :=
  Scheme.IdealSheafData.ext
    (funext fun V => schemes_curves_eq_of_ideal_lem_398 k p g P A r V)

end SchemesCurvesNs936
