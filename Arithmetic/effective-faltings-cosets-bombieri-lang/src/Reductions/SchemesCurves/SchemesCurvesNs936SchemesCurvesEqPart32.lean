import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme242
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly920
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves836
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_scheme_lem_144 (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) (W : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ W) :
    (h.appLE W V e).hom.comp (schemeDef_282 k p W) = schemeDef_282 k (h ≫ p) V := by
  rw [scheme_eq_lem_26, scheme_eq_lem_26, ← CommRingCat.hom_comp, Category.assoc,
    Scheme.Hom.appLE_comp_appLE]

theorem schemes_curves_eq_of_scheme_lem_148 (k : Type u) [CommRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) (W : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ W) (a : k) :
    (h.appLE W V e).hom (schemeDef_282 k p W a) = schemeDef_282 k (h ≫ p) V a :=
  DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_144 k p h W V e) a

private theorem artin_galois_exists_of_ideal_lem_8 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (N : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ N.map (algebraMap R S)) : ∃ n : ℕ, f ^ n * x ∈ N := by
  obtain ⟨⟨a, t⟩, hmul⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers f) (S := S)).mp hx
  have hmul' : algebraMap R S (x * (t : R)) = algebraMap R S (a : R) := by
    rw [map_mul]
    exact hmul
  obtain ⟨c, h_step_hyp_13646⟩ :=
    (IsLocalization.eq_iff_exists (M := Submonoid.powers f) (S := S)).mp hmul'
  obtain ⟨i, hi⟩ := t.2
  obtain ⟨j, hj⟩ := c.2
  have hi' : f ^ i = (t : R) := hi
  have hj' : f ^ j = (c : R) := hj
  refine ⟨i + j, ?_⟩
  have key : f ^ (i + j) * x = f ^ j * (x * f ^ i) := by ring
  rw [key, hi', hj', h_step_hyp_13646]
  exact N.mul_mem_left _ a.2

private theorem schemes_curves_le_of_ideal_scheme_lem_138 {Y : Scheme.{u}} (J₁ J₂ : Y.IdealSheafData)
    {A B : Y.affineOpens} (hAB : A = B) (h : J₁.ideal B ≤ J₂.ideal B) :
    J₁.ideal A ≤ J₂.ideal A := by
  subst hAB
  exact h

private theorem schemes_curves_le_of_ideal_scheme_lem_140 {Y : Scheme.{u}} (J₁ J₂ : Y.IdealSheafData)
    (H : ∀ y : Y, ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧
      J₁.ideal ⟨V, hV⟩ ≤ J₂.ideal ⟨V, hV⟩) (U : Y.affineOpens) :
    J₁.ideal U ≤ J₂.ideal U := by
  intro x hx
  set s : Set Γ(Y, U.1) := {f : Γ(Y, U.1) | ∃ n : ℕ, f ^ n * x ∈ J₂.ideal U} with hs
  have hcover : U.1 ≤ ⨆ f : s, Y.basicOpen (f : Γ(Y, U.1)) := by
    intro z hz
    obtain ⟨V, hV, hzV, hle⟩ := H z
    obtain ⟨f, g, hfg, hzf⟩ := exists_basicOpen_le_affine_inter U.2 hV z ⟨hz, hzV⟩
    have hres : Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J₁.ideal U)
        ≤ Ideal.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom (J₂.ideal U) := by
      rw [J₁.map_ideal_basicOpen U f, J₂.map_ideal_basicOpen U f]
      have h_step_hyp_7430 : Y.affineBasicOpen f = Y.affineBasicOpen (U := ⟨V, hV⟩) g := Subtype.ext hfg
      refine schemes_curves_le_of_ideal_scheme_lem_138 J₁ J₂ h_step_hyp_7430 ?_
      rw [← J₁.map_ideal_basicOpen ⟨V, hV⟩ g, ← J₂.map_ideal_basicOpen ⟨V, hV⟩ g]
      exact Ideal.map_mono hle
    have matrix_eq_lem_1888 : f ∈ s := by
      have := U.2.isLocalization_basicOpen f
      rw [hs]
      refine artin_galois_exists_of_ideal_lem_8 (S := Γ(Y, Y.basicOpen f)) f (J₂.ideal U) x ?_
      have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f))
          = (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
      rw [halg]
      exact hres (Ideal.mem_map_of_mem _ hx)
    exact Opens.mem_iSup.mpr ⟨⟨f, matrix_eq_lem_1888⟩, hzf⟩
  have h_mem_hyp_2074 : Ideal.span s = ⊤ := (U.2.self_le_iSup_basicOpen_iff).mp hcover
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (J₂.ideal U) s h_mem_hyp_2074 x ?_
  rintro ⟨f, hf⟩
  rw [hs] at hf
  obtain ⟨n, hn⟩ := hf
  exact ⟨n, by rw [smul_eq_mul]; exact hn⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_520 {Y : Scheme.{u}} (J₁ J₂ : Y.IdealSheafData)
    (H : ∀ y : Y, ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧
      J₁.ideal ⟨V, hV⟩ = J₂.ideal ⟨V, hV⟩) : J₁ = J₂ := by
  have key : ∀ U : Y.affineOpens, J₁.ideal U = J₂.ideal U := by
    intro U
    refine le_antisymm (schemes_curves_le_of_ideal_scheme_lem_140 J₁ J₂ ?_ U)
      (schemes_curves_le_of_ideal_scheme_lem_140 J₂ J₁ ?_ U)
    · intro y
      obtain ⟨V, hV, h1, h2⟩ := H y
      exact ⟨V, hV, h1, h2.le⟩
    · intro y
      obtain ⟨V, hV, h1, h2⟩ := H y
      exact ⟨V, hV, h1, h2.ge⟩
  exact Scheme.IdealSheafData.ext (funext key)

attribute [local instance] SchemesCurvesNs228.mvpolyPolyDef_1168 in
private theorem schemes_curves_exists_of_ideal_scheme_lem_8 (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [Smooth h] [LocallyOfFiniteType (h ≫ p)] (I : X.IdealSheafData) (y : Y) :
    ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧
      (idealIdealSchemeDef_22 k (h ≫ p) (I.comap h)).ideal ⟨V, hV⟩
        = ((idealIdealSchemeDef_22 k p I).comap h).ideal ⟨V, hV⟩ := by
  classical
  obtain ⟨W₀, m, h_step_hyp_17334, -, ⟨c₀⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p (h.base y)
  obtain ⟨W, V, d, e, hW, hV, hyV, h_step_hyp_34484, -, g, h_le_hyp_1368, hg⟩ :=
    PolynomialRingsNs1664.scheme_eq_lem_154 h y W₀ h_step_hyp_17334 ⊤ (by trivial)
  refine ⟨V, hV, hyV, ?_⟩
  have : Etale g := h_le_hyp_1368
  let c : SchemesCurvesNs632 p W m := c₀.core_arithmetic_prop_of_inj_lem h_step_hyp_34484
  let h_step_hyp_51616 : Algebra k Γ(X, W) := schemesCurvesDef_540 k p W
  let h_step_hyp_51400 : Algebra k Γ(Y, V) := schemesCurvesDef_540 k (h ≫ p) V
  let h_step_hyp_29678 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := c.algebra
  let h_step_hyp_61936 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := c.mvpoly_poly_prop_lem
  have h_step_hyp_31386 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    c.mvpoly_poly_prop_lem_322 hW
  let h_step_hyp_44624 : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := mvpolyPolySchemeDef_4 hW g
  have h_step_hyp_46462 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    mvpoly_poly_prop_of_scheme_lem_4 hW hV g
  let h_step_hyp_21586 : Algebra Γ(X, W) Γ(Y, V) := (h.appLE W V e).hom.toAlgebra
  let h_step_hyp_16778 : IsScalarTower k Γ(X, W) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq fun a => (schemes_curves_eq_of_scheme_lem_148 k p h W V e a).symm
  let h_step_hyp_41632 : IsScalarTower Γ(X, W) (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    schemes_curves_prop_of_scheme_lem_430 hW h e g hg
  let h_step_hyp_18076 : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    ((algebraMap (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V)).comp
      (algebraMap (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
        (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)))).toAlgebra
  let h_step_hyp_4984 : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_hyp_49812 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := by
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
        (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) :=
      SchemesCurvesNs228.mvpoly_poly_prop_lem_88 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W)
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
        (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V)
        (algebraMap k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) a),
      ← IsScalarTower.algebraMap_apply k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
        (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) a,
      IsScalarTower.algebraMap_apply k Γ(X, W) (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) a,
      ← IsScalarTower.algebraMap_apply Γ(X, W) (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V),
      ← IsScalarTower.algebraMap_apply k Γ(X, W) Γ(Y, V)]
  have h_step_hyp_46794 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    SchemesCurvesNs228.mvpoly_poly_prop_lem_346 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W) Γ(Y, V)
  have h_step_hyp_46074 : ∀ i : ULift.{u} (Fin m),
      algebraMap Γ(X, W) Γ(Y, V) (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m)) Γ(X, W) i)
        = SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) Γ(Y, V)
            (Sum.inl i) := by
    intro i
    rw [SchemesCurvesNs228.schemes_curves_eq_lem_2450 k (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) Γ(Y, V) (Sum.inl i),
      IsScalarTower.algebraMap_apply (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
        (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V),
      SchemesCurvesNs228.mvpoly_poly_eq_lem_1332 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W),
      ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply Γ(X, W) (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V)]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealIdealSchemeDef_22 k p I) h ⟨W, hW⟩ ⟨V, hV⟩ e]
  simp only [schemes_curves_eq_of_ideal_scheme_lem_344]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I h ⟨W, hW⟩ ⟨V, hV⟩ e]
  exact (SchemesCurvesNs228.schemes_curves_prop_of_mvpoly_poly_lem_124 k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
    Γ(X, W) Γ(Y, V) h_step_hyp_46074 (I.ideal ⟨W, hW⟩)).symm

theorem schemes_curves_eq_of_ideal_scheme_lem_908 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [Smooth h] [LocallyOfFiniteType (h ≫ p)] (I : X.IdealSheafData) :
    idealIdealSchemeDef_22 k (h ≫ p) (I.comap h) = (idealIdealSchemeDef_22 k p I).comap h :=
  schemes_curves_eq_of_ideal_scheme_lem_520 _ _ fun y => schemes_curves_exists_of_ideal_scheme_lem_8 k p h I y

theorem schemes_curves_eq_of_ideal_scheme_lem_64 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [Smooth h] [LocallyOfFiniteType (h ≫ p)] (r : ℕ) (I : X.IdealSheafData) :
    idealAbsDef_28 k (h ≫ p) r (I.comap h) = (idealAbsDef_28 k p r I).comap h := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [schemes_curves_eq_of_ideal_scheme_lem_434, schemes_curves_eq_of_ideal_scheme_lem_434, ih,
      schemes_curves_eq_of_ideal_scheme_lem_908 k p h (idealAbsDef_28 k p r I)]

end SchemesCurvesNs936
