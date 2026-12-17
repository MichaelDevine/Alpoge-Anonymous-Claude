import Mathlib
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Ideal.IdealRingHomAlgHomLe

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace AuxNs6572

private theorem eq_of_scheme_lem_477 {X Y Z : Scheme.{u}} (u : X ⟶ Y) (q : Y ⟶ Z) (U : Z.Opens)
    (a : Γ(Z, U)) : ((u ≫ q).app U).hom a = (u.app (q ⁻¹ᵁ U)).hom ((q.app U).hom a) := by
  have h : (u ≫ q).app U = q.app U ≫ u.app (q ⁻¹ᵁ U) := Scheme.Hom.comp_app u q U
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a

private theorem comap_le_of_scheme_sheaf_lem_17 {S X : Scheme.{u}} (ι : S ⟶ X) [IsAffineHom ι]
    (L : X.IdealSheafData) (D : S.IdealSheafData)
    (h : ∀ U : X.affineOpens, Ideal.map (ι.app (U : X.Opens)).hom (L.ideal U)
        ≤ D.ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩) :
    L.comap ι ≤ D := by
  have key : ∀ (U : X.affineOpens), L.ideal U
      ≤ RingHom.ker ((D.subschemeι ≫ ι).app (U : X.Opens)).hom := by
    intro U a ha
    have h1 := h U (Ideal.mem_map_of_mem _ ha)
    have h2 : (Scheme.Hom.ker D.subschemeι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩
        = RingHom.ker (D.subschemeι.app (ι ⁻¹ᵁ (U : X.Opens))).hom := by
      rw [Scheme.Hom.ker_apply]
    rw [Scheme.IdealSheafData.ker_subschemeι] at h2
    rw [h2] at h1
    refine RingHom.mem_ker.mpr ?_
    rw [eq_of_scheme_lem_477]
    exact RingHom.mem_ker.mp h1
  have hle : L ≤ Scheme.Hom.ker (D.subschemeι ≫ ι) := by
    unfold Scheme.Hom.ker
    exact Scheme.IdealSheafData.le_ofIdeals_iff.mpr key
  rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
  exact hle

private theorem le_of_ideal_lem_82 (k : Type u) [CommRing k] {T : Type u} [CommRing T]
    [Algebra k T] (r : ℕ) {I J : Ideal T} (h : I ≤ J) :
    idealDef_43 k r I ≤ idealDef_43 k r J := by
  induction r with
  | zero => exact h
  | succ r ih =>
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29]
      exact aux_mono_lem_67 k ih

private theorem eq_of_scheme_lem_470 (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) :
    (ι.app U).hom.comp (schemeRingHomDef_31 k p U) = schemeRingHomDef_31 k (ι ≫ p) (ι ⁻¹ᵁ U) := by
  have happ : ι.appLE U (ι ⁻¹ᵁ U) le_rfl = ι.app U := Scheme.Hom.appLE_eq_app ι
  have hc : p.appLE ⊤ U (le_of_scheme_lem_19 k p U) ≫ ι.appLE U (ι ⁻¹ᵁ U) le_rfl
      = (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (le_of_scheme_lem_19 k (ι ≫ p) (ι ⁻¹ᵁ U)) :=
    Scheme.Hom.appLE_comp_appLE ι p ⊤ U (ι ⁻¹ᵁ U) (le_of_scheme_lem_19 k p U) le_rfl
  have h_step_30233 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U (le_of_scheme_lem_19 k p U))
        ≫ ι.app U
      = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ≫ (ι ≫ p).appLE ⊤ (ι ⁻¹ᵁ U) (le_of_scheme_lem_19 k (ι ≫ p) (ι ⁻¹ᵁ U)) := by
    rw [Category.assoc, ← happ, hc]
  rw [scheme_lem_8 k p U, scheme_lem_8 k (ι ≫ p) (ι ⁻¹ᵁ U)]
  exact congrArg CommRingCat.Hom.hom h_step_30233

private theorem eq_of_scheme_lem_199 (k : Type u) [CommRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (ι : S ⟶ X) (U : X.Opens) (a : k) :
    (ι.app U).hom (schemeRingHomDef_31 k p U a) = schemeRingHomDef_31 k (ι ≫ p) (ι ⁻¹ᵁ U) a :=
  DFunLike.congr_fun (eq_of_scheme_lem_470 k p ι U) a

private theorem ideal_comap_le_of_scheme_lem
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) (U : X.affineOpens) :
    Ideal.map (ι.app (U : X.Opens)).hom ((schemeSheafDef_30 k p ι.ker r A).ideal U)
      ≤ (schemeSheafDef_58 k (ι ≫ p) r (A.comap ι)).ideal
          ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
  have hcomm : ∀ a : k,
      (ι.app (U : X.Opens)).hom
          (@algebraMap k _ _ _ (schemeDef_172 k p (U : X.Opens)) a)
        = @algebraMap k _ _ _ (schemeDef_172 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) a := by
    intro a
    have e1 : @algebraMap k _ _ _ (schemeDef_172 k p (U : X.Opens))
        = schemeRingHomDef_31 k p (U : X.Opens) :=
      alg_hom_eq_of_scheme_lem_2 k p (U : X.Opens)
    have e2 : @algebraMap k _ _ _ (schemeDef_172 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
        = schemeRingHomDef_31 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)) :=
      alg_hom_eq_of_scheme_lem_2 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))
    rw [e1, e2]
    exact eq_of_scheme_lem_199 k p ι (U : X.Opens) a
  have h_step_13887 : ∀ (V : S.affineOpens) (e : (V : S.Opens) ≤ ι ⁻¹ᵁ (U : X.Opens)),
      Ideal.map (ι.appLE (U : X.Opens) (V : S.Opens) e).hom (A.ideal U)
        ≤ (A.comap ι).ideal V := by
    intro V e
    apply Scheme.IdealSheafData.comap_le_of_sheaf_lem_3
  have aux_sym_5060 : Ideal.map (ι.app (U : X.Opens)).hom (A.ideal U)
      ≤ (A.comap ι).ideal ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact h_step_13887 ⟨ι ⁻¹ᵁ (U : X.Opens), U.2.preimage ι⟩ le_rfl
  have halg := @ideal_le_of_ring_hom_alg_hom_lem_2 k _ _ _ _ _
      (schemeDef_172 k p (U : X.Opens))
      (schemeDef_172 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens)))
      (@AlgHom.mk k _ _ _ _ _ (schemeDef_172 k p (U : X.Opens))
        (schemeDef_172 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) (ι.app (U : X.Opens)).hom hcomm)
      (Scheme.Hom.app_surjective ι (U : X.Opens) U.2) _ rfl r (A.ideal U)
  rw [of_scheme_sheaf_lem_153, Scheme.Hom.ker_apply, of_scheme_sheaf_lem_181]
  refine le_trans halg ?_
  exact @le_of_ideal_lem_82 k _ _ _ (schemeDef_172 k (ι ≫ p) (ι ⁻¹ᵁ (U : X.Opens))) r _ _
    aux_sym_5060

private theorem comap_le_of_scheme_sheaf_lem_4
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (schemeSheafDef_30 k p ι.ker r A).comap ι
      ≤ schemeSheafDef_58 k (ι ≫ p) r (A.comap ι) :=
  comap_le_of_scheme_sheaf_lem_17 ι (schemeSheafDef_30 k p ι.ker r A)
    (schemeSheafDef_58 k (ι ≫ p) r (A.comap ι))
    (ideal_comap_le_of_scheme_lem k p ι A r)

theorem comap_le_of_scheme_sheaf_lem_10
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) (r : ℕ) :
    (schemeSheafDef_30 k p ι.ker r A).comap ι
      ≤ schemeSheafDef_58 k (ι ≫ p) r (A.comap ι) :=
  comap_le_of_scheme_sheaf_lem_4 k p ι A r

theorem comap_le_of_scheme_sheaf_lem_3
    (k : Type u) [CommRing k] [IsNoetherianRing k] {X S : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (ι : S ⟶ X) [IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ p)]
    (A : X.IdealSheafData) :
    (schemeSheafDef_21 k p ι.ker A).comap ι ≤ schemeSheafDef_53 k (ι ≫ p) (A.comap ι) := by
  have h := comap_le_of_scheme_sheaf_lem_10 k p ι A 1
  rwa [eq_of_scheme_sheaf_lem_85, eq_of_scheme_sheaf_lem_56] at h

end AuxNs6572
