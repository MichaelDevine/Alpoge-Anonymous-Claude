import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936CoordScheme198
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.CombinatoricsGraph.WittSubspaceNs48LeibnizSumMem726
import Reductions.SchemesCurves.SchemesCurvesNs936StabilitySchemesCurvesMem
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart16

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem ideal_mem_lem_152 {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]
    (f : R →+* K) (hK : IsField K) [IsLocalHom f] {a b : R} (h : f a = f b) :
    a - b ∈ IsLocalRing.maximalIdeal R := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  have h0 : f (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (f (a - b)) := hu.map f
  rw [h0] at hu'
  exact zero_ne_one (isUnit_zero_iff.mp hu')

section WittSubspaceNs1084

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem schemes_curves_eq_lem_3100 (c : SchemesCurvesNs632 p U m) (j : Fin m) :
    U.topIso.hom.hom (c.schemeDef_210 j) = c.artinGaloisDef_50 j :=
  rfl

private theorem schemes_curves_eq_of_scheme_lem_296 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 ..

private theorem ideal_scheme_mem_lem {X₁ : Scheme.{u}} (V : X₁.Opens) (y : ↥X₁)
    (hy : y ∈ V) (htop : schemeSchemeDef_52 V y hy ∈ (⊤ : (V.toScheme).Opens)) (s : Γ(X₁, V))
    (hs : (X₁.presheaf.germ V y hy).hom s ∈ IsLocalRing.maximalIdeal ↑(X₁.presheaf.stalk y)) :
    (V.toScheme.presheaf.germ ⊤ (schemeSchemeDef_52 V y hy) htop).hom (V.topIso.inv.hom s) ∈
      IsLocalRing.maximalIdeal ↑(V.toScheme.presheaf.stalk (schemeSchemeDef_52 V y hy)) := by
  have e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V := fun z _ => z.2
  have hy' : schemeSchemeDef_52 V y hy ∈ V.ι ⁻¹ᵁ V := hy
  have h_eq_hyp_2426 : ¬ IsUnit ((X₁.presheaf.germ V y hy).hom s) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs
    exact hs
  have happ : V.topIso.inv = V.ι.app V ≫ V.toScheme.presheaf.map (homOfLE e).op :=
    (schemes_curves_eq_of_scheme_lem_296 V e).symm
  have h1 : V.topIso.inv ≫ V.toScheme.presheaf.germ ⊤ (schemeSchemeDef_52 V y hy) htop
      = V.ι.app V ≫ V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (schemeSchemeDef_52 V y hy) hy' := by
    rw [happ, Category.assoc, TopCat.Presheaf.germ_res]
  have h2 : (V.toScheme.presheaf.germ ⊤ (schemeSchemeDef_52 V y hy) htop).hom (V.topIso.inv.hom s)
      = (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ V) (schemeSchemeDef_52 V y hy) hy').hom
          ((V.ι.app V).hom s) := by
    have h := congrArg
      (fun f : Γ(X₁, V) ⟶ V.toScheme.presheaf.stalk (schemeSchemeDef_52 V y hy) =>
        CommRingCat.Hom.hom f s) h1
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, h2]
  intro hu
  apply h_eq_hyp_2426
  have hmem : schemeSchemeDef_52 V y hy ∈ V.ι ⁻¹ᵁ (X₁.basicOpen s) := by
    rw [Scheme.preimage_basicOpen]
    exact (V.toScheme.mem_basicOpen ((V.ι.app V).hom s) (schemeSchemeDef_52 V y hy) hy').2 hu
  exact (X₁.mem_basicOpen s y hy).1 hmem

theorem schemes_curves_prop_of_ideal_lem_286 {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U)
    (h_step_hyp_46074 : ∀ i : Fin n, i ≠ j → c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x)) :
    IsSchemeMemPred c₁ c₂ x hx := by
  refine schemes_curves_prop_of_ideal_scheme_lem_506 c₁ c₂ x hx ?_
  intro i
  by_cases hij : i = j
  · rw [hij]
    have e1 : U.topIso.inv.hom (c₁.artinGaloisDef_50 j) = c₁.schemeDef_210 j :=
      Iso.hom_inv_id_apply U.topIso (c₁.schemeDef_210 j)
    have e2 : U.topIso.inv.hom (c₂.artinGaloisDef_50 j) = c₂.schemeDef_210 j :=
      Iso.hom_inv_id_apply U.topIso (c₂.schemeDef_210 j)
    have h1 := ideal_scheme_mem_lem U x hx (by trivial) (c₁.artinGaloisDef_50 j) hg₁
    have h2 := ideal_scheme_mem_lem U x hx (by trivial) (c₂.artinGaloisDef_50 j) hg₂
    rw [e1] at h1
    rw [e2] at h2
    rw [map_sub]
    exact Submodule.sub_mem _ h1 h2
  · have hc := h_step_hyp_46074 i hij
    have h' : U.topIso.inv.hom (U.topIso.hom.hom (c₁.schemeDef_210 i))
        = U.topIso.inv.hom (U.topIso.hom.hom (c₂.schemeDef_210 i)) :=
      congrArg (fun z => U.topIso.inv.hom z) hc
    have h'' : c₁.schemeDef_210 i = c₂.schemeDef_210 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.schemeDef_210 i)).symm.trans
        (h'.trans (Iso.hom_inv_id_apply U.topIso (c₂.schemeDef_210 i)))
    rw [h'', sub_self, map_zero]
    exact Submodule.zero_mem _

theorem schemes_curves_eq_lem_286 {n : ℕ} (hU : IsAffineOpen U) (c₁ c₂ : SchemesCurvesNs632 p U n)
    (S : Finset (Fin n)) (h : ∀ i ∈ S, c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i) :
    c₁.mvpolyPolyIdealDef_54 S = c₂.mvpolyPolyIdealDef_54 S := by
  have h_step_hyp_37136 : IsAffine U.toScheme := hU
  have hcf : ∀ i ∈ S,
      (c₁.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n)))
        = (c₂.map.appTop).hom (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up i : ULift.{u} (Fin n))) := by
    intro i hi
    have h1 := congrArg (fun z : Γ(X, U) => U.topIso.inv.hom z) (h i hi)
    have key : c₁.schemeDef_210 i = c₂.schemeDef_210 i :=
      (Iso.hom_inv_id_apply U.topIso (c₁.schemeDef_210 i)).symm.trans
        (h1.trans (Iso.hom_inv_id_apply U.topIso (c₂.schemeDef_210 i)))
    exact key
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ideal_scheme_eq_lem_48,
    Scheme.IdealSheafData.ideal_eq_lem_30, Scheme.IdealSheafData.ideal_eq_lem_30,
    Ideal.map_span, Ideal.map_span]
  refine congrArg Scheme.IdealSheafData.ofIdealTop (congrArg Ideal.span ?_)
  refine Set.image_congr ?_
  rintro _ ⟨i, hi, rfl⟩
  exact hcf i (Finset.mem_coe.mp hi)

end WittSubspaceNs1084

private theorem ideal_mem_lem_240 {A C : Type*} [CommRing A] [CommRing C]
    [IsLocalRing A] [Nontrivial C] (σ : A →+* C) {a : A} (ha : σ a = 0) :
    a ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : IsUnit (σ a) := hu.map σ
  rw [ha] at h1
  exact zero_ne_one (isUnit_zero_iff.mp h1)

private theorem schemes_curves_eq_of_scheme_lem_1154 {X W : Scheme.{u}} (f g : W ⟶ X) (hfg : f = g)
    (z : ↥W) (x : ↥X) (hf : f.base z = x) (hg : g.base z = x) :
    eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap z := by
  subst hfg
  rfl

private theorem ideal_eq_of_scheme_lem_34 {X W : Scheme.{u}} (f : W ⟶ X) (I : X.IdealSheafData)
    (z : ↥W) (x : ↥X) (hfz : f.base z = x) :
    Ideal.map ((f.stalkMap z).hom) (IsIdealPrimeAbsExistsPred4 I (f.base z))
      = Ideal.map ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm)
          ≫ f.stalkMap z).hom) (IsIdealPrimeAbsExistsPred4 I x) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_250 {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W) (x : ↥X)
    (hfz : f.base z = x) (U : X.Opens) (hxU : x ∈ U) (V : W.Opens) (hzV : z ∈ V)
    (e : V ≤ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom
        ((X.presheaf.germ U x hxU).hom s)
      = (W.presheaf.germ V z hzV).hom ((f.appLE U V e).hom s) := by
  subst hfz
  have key : X.presheaf.germ U (f.base z) hxU ≫ f.stalkMap z
      = f.appLE U V e ≫ W.presheaf.germ V z hzV := by
    rw [Scheme.Hom.appLE, Category.assoc, W.presheaf.germ_res (homOfLE e) z hzV]
    simp
  have h2 := congrArg (fun t : Γ(X, U) ⟶ W.presheaf.stalk z => CommRingCat.Hom.hom t s) key
  rw [eqToHom_refl, Category.id_comp]
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using h2

private theorem ideal_mem_of_scheme_lem_6 {X W : Scheme.{u}} (f : W ⟶ X) (z : ↥W)
    (x : ↥X) (hfz : f.base z = x) {a : ↥(X.presheaf.stalk x)}
    (ha : a ∈ IsLocalRing.maximalIdeal ↥(X.presheaf.stalk x)) :
    (eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hfz.symm) ≫ f.stalkMap z).hom a
      ∈ IsLocalRing.maximalIdeal ↥(W.presheaf.stalk z) := by
  subst hfz
  rw [eqToHom_refl, Category.id_comp]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
  intro hu
  exact ha (isUnit_of_map_unit ((f.stalkMap z).hom) a hu)

private theorem schemes_curves_eq_of_scheme_lem_698 {X W : Scheme.{u}} (U : X.Opens) (f : W ⟶ X)
    (g : W ⟶ U.toScheme) (hfg : f = g ≫ U.ι) (e : (⊤ : W.Opens) ≤ f ⁻¹ᵁ U)
    (t : Γ(U.toScheme, ⊤)) :
    (f.appLE U ⊤ e).hom (U.topIso.hom.hom t) = (g.appTop).hom t := by
  subst hfg
  have e₀ : (⊤ : (U.toScheme).Opens) ≤ U.ι ⁻¹ᵁ U := fun z _ => z.2
  have e' : (⊤ : W.Opens) ≤ g ⁻¹ᵁ (⊤ : (U.toScheme).Opens) := fun z _ => trivial
  have hcomp : (g ≫ U.ι).appLE U ⊤ e = U.ι.appLE U ⊤ e₀ ≫ g.appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_comp_appLE ..).symm
  have coreArithmeticDef_1500 : W.presheaf.map (homOfLE e').op
      = W.presheaf.map (𝟙 (Opposite.op (⊤ : W.Opens))) :=
    AlgebraicGeometry.Scheme.schemes_curves_eq_of_scheme_lem_1036 ..
  have h_step_hyp_24296 : W.presheaf.map (homOfLE e').op = 𝟙 Γ(W, ⊤) := by
    rw [coreArithmeticDef_1500, CategoryTheory.Functor.map_id]
  have happ : g.appLE (⊤ : (U.toScheme).Opens) (⊤ : W.Opens) e' = g.appTop := by
    show g.app ⊤ ≫ W.presheaf.map (homOfLE e').op = g.appTop
    rw [h_step_hyp_24296]
    exact Category.comp_id _
  rw [hcomp, schemes_curves_eq_of_scheme_lem_296 U e₀, happ]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg ((g.appTop).hom) (Iso.hom_inv_id_apply U.topIso t)

private theorem schemes_curves_prop_of_mvpoly_poly_lem_96 (IsCoreArithmeticLePred110 : Type u) [Field IsCoreArithmeticLePred110] {ι : Type u} {R : Type u}
    [CommRing R] {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    [Algebra IsCoreArithmeticLePred110 R] [Algebra (MvPolynomial ι IsCoreArithmeticLePred110) R] [IsScalarTower IsCoreArithmeticLePred110 (MvPolynomial ι IsCoreArithmeticLePred110) R]
    [Algebra.FormallyEtale (MvPolynomial ι IsCoreArithmeticLePred110) R]
    (φ φ' : R →+* B) (j : ι) (b : R)
    (hcong : ∀ f : R, φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ c : IsCoreArithmeticLePred110, φ (algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.C c))
      = φ' (algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.C c)))
    (coeff_ne_zero_of_val_lem : ∀ i : ι, i ≠ j → φ (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i)
      = φ' (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i))
    (hj : φ (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R j) + φ b
      = φ' (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R j)) :
    (∀ M J : Ideal R, b ∈ M → M * idealIdealDef_28 IsCoreArithmeticLePred110 J ≤ J → Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ CoreArithmeticNs712 : Ideal B, φ b ∈ CoreArithmeticNs712 → ∀ f : R, φ f - φ' f ∈ CoreArithmeticNs712) := by
  classical
  have hD1 : (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R j) = 1 :=
    SchemesCurvesNs228.schemes_curves_eq_lem_2056 IsCoreArithmeticLePred110 ι R j
  have hD0 : ∀ i : ι, i ≠ j →
      (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i) = 0 :=
    fun i hi => SchemesCurvesNs228.schemes_curves_eq_zero_lem_90 IsCoreArithmeticLePred110 ι R j i (Ne.symm hi)
  have h_step_hyp_8570 : ∀ c : IsCoreArithmeticLePred110, (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j)
      (algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.C c)) = 0 := by
    intro c
    have mvpoly_poly_coeff_eq_lem_106 : algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.C c) = algebraMap IsCoreArithmeticLePred110 R c := by
      rw [IsScalarTower.algebraMap_apply IsCoreArithmeticLePred110 (MvPolynomial ι IsCoreArithmeticLePred110) R c]
      simp [MvPolynomial.algebraMap_eq]
    rw [mvpoly_poly_coeff_eq_lem_106]
    exact Derivation.map_algebraMap _ c
  have h_step_hyp_20834 : ∀ (i : ι) (N : ℕ), 1 ≤ N →
      WittSubspaceNs48.sumDef_550 φ (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (φ b) N
          (algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.X i)) -
        φ' (algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.X i))
          ∈ IsLocalRing.maximalIdeal B ^ N := by
    intro i N hN
    have matrix_linear_eq_lem_10524 : algebraMap (MvPolynomial ι IsCoreArithmeticLePred110) R (MvPolynomial.X i)
        = SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i := rfl
    rcases Nat.lt_or_ge N 2 with h2 | h2
    · have hN1 : N = 1 := by omega
      subst hN1
      rw [matrix_linear_eq_lem_10524, schemes_curves_eq_lem_1272,   pow_one]
      rcases eq_or_ne i j with hij | hij
      · subst hij
        have hsub : φ (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i)
            - φ' (SchemesCurvesNs228.artinGaloisDef_50 IsCoreArithmeticLePred110 ι R i) = -(φ b) := by
          rw [← hj]; ring
        rw [hsub]
        exact Submodule.neg_mem _ hβ
      · rw [coeff_ne_zero_of_val_lem i hij, sub_self]
        exact Submodule.zero_mem _
    · rcases eq_or_ne i j with hij | hij
      · subst hij
        rw [matrix_linear_eq_lem_10524, schemes_curves_eq_lem_682 φ _ (φ b) N h2 _
            (by rw [hD1]; simp), hD1, map_one, one_mul, hj, sub_self]
        exact Submodule.zero_mem _
      · rw [matrix_linear_eq_lem_10524, schemes_curves_eq_lem_682 φ _ (φ b) N h2 _
            (by rw [hD0 i hij]; simp), hD0 i hij, map_zero, zero_mul, add_zero,
          coeff_ne_zero_of_val_lem i hij, sub_self]
        exact Submodule.zero_mem _
  have hrep := schemes_curves_prop_of_mvpoly_poly_lem_106 (k := IsCoreArithmeticLePred110) (ι := ι) φ φ'
    (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (φ b) hβ hconst h_step_hyp_8570 h_step_hyp_20834
  have : Algebra.FormallyUnramified (MvPolynomial ι IsCoreArithmeticLePred110) R := inferInstance
  refine ⟨fun M J h_step_hyp_49306 h_matrix_hyp_10 => ?_, fun CoreArithmeticNs712 h_eq_hyp_5670 f => ?_⟩
  · exact schemes_curves_prop_of_ideal_lem_238 (MvPolynomial ι IsCoreArithmeticLePred110) φ φ'
      (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (φ b) b J hcong hβ hrep rfl
      (schemes_curves_mem_of_ideal_lem_92 IsCoreArithmeticLePred110 M J (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) b h_matrix_hyp_10 h_step_hyp_49306)
  · exact schemes_curves_mem_of_ideal_lem_68 (MvPolynomial ι IsCoreArithmeticLePred110) φ φ'
      (SchemesCurvesNs228.schemesCurvesDef_188 IsCoreArithmeticLePred110 ι R j) (φ b) hcong hβ hrep CoreArithmeticNs712 h_eq_hyp_5670 f

private theorem schemes_curves_prop_of_scheme_lem_256 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : SchemesCurvesNs632 p U n) (j : Fin n)
    (x : X) (hx : x ∈ U) [Algebra k ↥(X.presheaf.stalk x)]
    (halg : ∀ a : k, algebraMap k ↥(X.presheaf.stalk x) a = schemeDef_52 k p x a)
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra ℚ B]
    (φ φ' : ↥(X.presheaf.stalk x) →+* B) (b : ↥(X.presheaf.stalk x))
    (hcong : ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ IsLocalRing.maximalIdeal B)
    (hβ : φ b ∈ IsLocalRing.maximalIdeal B)
    (hconst : ∀ a : k, φ (schemeDef_52 k p x a) = φ' (schemeDef_52 k p x a))
    (coeff_ne_zero_of_val_lem : ∀ i : Fin n, i ≠ j → φ ((X.presheaf.germ U x hx).hom (c.artinGaloisDef_50 i))
      = φ' ((X.presheaf.germ U x hx).hom (c.artinGaloisDef_50 i)))
    (hj : φ ((X.presheaf.germ U x hx).hom (c.artinGaloisDef_50 j)) + φ b
      = φ' ((X.presheaf.germ U x hx).hom (c.artinGaloisDef_50 j))) :
    (∀ M J : Ideal ↥(X.presheaf.stalk x), b ∈ M → M * idealIdealDef_28 k J ≤ J →
        Ideal.map φ' J ≤ Ideal.map φ J)
      ∧ (∀ CoreArithmeticNs712 : Ideal B, φ b ∈ CoreArithmeticNs712 → ∀ f : ↥(X.presheaf.stalk x), φ f - φ' f ∈ CoreArithmeticNs712) := by
  classical
  let h_step_hyp_50792 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x) :=
    RingHom.toAlgebra ((X.presheaf.germ U x hx).hom.comp c.idealDef_158)
  have h_step_hyp_50676 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    rw [MvPolynomial.algebraMap_eq, halg a]
    show schemeDef_52 k p x a
      = (X.presheaf.germ U x hx).hom (c.idealDef_158 (MvPolynomial.C a))
    rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_2418, schemes_curves_eq_of_scheme_lem_152]
  have h_step_hyp_38820 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
      ↥(X.presheaf.stalk x) := by
    let h_step_hyp_38852 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
    let h_step_hyp_59120 : Algebra Γ(X, U) ↥(X.presheaf.stalk x) :=
      (X.presheaf.germ U x hx).hom.toAlgebra
    have : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
        ↥(X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
      c.mvpoly_poly_prop_lem_322 hU
    have : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        ↥(X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    have : Algebra.FormallyEtale Γ(X, U) ↥(X.presheaf.stalk x) :=
      Algebra.FormallyEtale.of_isLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    exact Algebra.FormallyEtale.comp (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U)
      ↥(X.presheaf.stalk x)
  have hcd : ∀ i : Fin n,
      SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) (ULift.up i)
        = (X.presheaf.germ U x hx).hom (c.artinGaloisDef_50 i) := by
    intro i
    show (X.presheaf.germ U x hx).hom (c.idealDef_158 (MvPolynomial.X (ULift.up i))) = _
    rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_468]
  have hconst' : ∀ a : k,
      φ (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a))
        = φ' (algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
            (MvPolynomial.C a)) := by
    intro a
    have hA : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) ↥(X.presheaf.stalk x)
        (MvPolynomial.C a) = schemeDef_52 k p x a := by
      show (X.presheaf.germ U x hx).hom (c.idealDef_158 (MvPolynomial.C a)) = _
      rw [SchemesCurvesNs632.mvpoly_poly_eq_lem_2418, schemes_curves_eq_of_scheme_lem_152]
    rw [hA, hconst a]
  have hne' : ∀ i : ULift.{u} (Fin n), i ≠ ULift.up j →
      φ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i)
        = φ' (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x) i) := by
    rintro ⟨i⟩ hi
    have hij : i ≠ j := fun hc => hi (by rw [hc])
    rw [hcd i]
    exact coeff_ne_zero_of_val_lem i hij
  have hj' : φ (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) + φ b
      = φ' (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) ↥(X.presheaf.stalk x)
        (ULift.up j)) := by
    rw [hcd j]
    exact hj
  exact schemes_curves_prop_of_mvpoly_poly_lem_96 k φ φ' (ULift.up j) b hcong hβ hconst' hne' hj'

private theorem schemes_curves_eq_of_scheme_lem_1070 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (x : X) (hx : x ∈ U)
    (h : IsSchemeMemPred c₁ c₂ x hx) :
    (∀ i : Fin n,
        (schemesCurvesDef_456 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i))
          = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i)))
      ∧ (∀ a : k, (schemesCurvesDef_456 c₁ c₂ x hx h).hom (schemeDef_52 k p x a)
          = (schemesCurvesDef_574 c₁ c₂ x hx h).hom (schemeDef_52 k p x a))
      ∧ (∀ a : ↥(X.presheaf.stalk x),
          (schemesCurvesDef_574 c₁ c₂ x hx h).hom a - (schemesCurvesDef_456 c₁ c₂ x hx h).hom a
            ∈ IsLocalRing.maximalIdeal
                ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h))) := by
  have hfb : (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) = x :=
    schemes_curves_eq_lem_1240 c₁ c₂ x hx h
  have finrank_le_lem_260 : (schemesCurvesDef_190 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) = x :=
    schemes_curves_eq_lem_4038 c₁ c₂ x hx h
  have e₁ : (⊤ : (schemeDef_146 c₁ c₂).Opens) ≤ (schemesCurvesDef_350 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.fst c₁.map c₂.map).base z).2
  have e₂ : (⊤ : (schemeDef_146 c₁ c₂).Opens) ≤ (schemesCurvesDef_190 c₁ c₂) ⁻¹ᵁ U :=
    fun z _ => ((pullback.snd c₁.map c₂.map).base z).2
  have PolynomialRingsNs1186 : ∀ i : Fin n,
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i))
        = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i)) := by
    intro i
    rw [schemes_curves_eq_lem_1620, schemes_curves_eq_lem_1874,
      schemes_curves_eq_of_scheme_lem_250 (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (c₁.artinGaloisDef_50 i),
      schemes_curves_eq_of_scheme_lem_250 (schemesCurvesDef_190 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x finrank_le_lem_260 U hx ⊤
        trivial e₂ (c₂.artinGaloisDef_50 i)]
    have hc₁ : c₁.artinGaloisDef_50 i = U.topIso.hom.hom (c₁.schemeDef_210 i) := rfl
    have hc₂ : c₂.artinGaloisDef_50 i = U.topIso.hom.hom (c₂.schemeDef_210 i) := rfl
    rw [hc₁, hc₂,
      schemes_curves_eq_of_scheme_lem_698 U (schemesCurvesDef_350 c₁ c₂) (pullback.fst c₁.map c₂.map) rfl e₁
        (c₁.schemeDef_210 i),
      schemes_curves_eq_of_scheme_lem_698 U (schemesCurvesDef_190 c₁ c₂) (pullback.snd c₁.map c₂.map) rfl e₂
        (c₂.schemeDef_210 i)]
    exact congrArg _ (schemes_curves_eq_lem_2830 c₁ c₂ i)
  have PolynomialRingsNs2176 : ∀ a : k,
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom (schemeDef_52 k p x a)
        = (schemesCurvesDef_574 c₁ c₂ x hx h).hom (schemeDef_52 k p x a) := by
    intro a
    rw [← schemes_curves_eq_of_scheme_lem_152 k p U x hx a, schemes_curves_eq_lem_1620,
      schemes_curves_eq_lem_1874,
      schemes_curves_eq_of_scheme_lem_250 (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x hfb U hx ⊤
        trivial e₁ (schemeDef_282 k p U a),
      schemes_curves_eq_of_scheme_lem_250 (schemesCurvesDef_190 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x finrank_le_lem_260 U hx ⊤
        trivial e₂ (schemeDef_282 k p U a),
      schemes_curves_eq_of_scheme_lem_148 k p (schemesCurvesDef_350 c₁ c₂) U ⊤ e₁ a,
      schemes_curves_eq_of_scheme_lem_148 k p (schemesCurvesDef_190 c₁ c₂) U ⊤ e₂ a,
      schemes_curves_eq_lem_3414 c₁ c₂]
  refine ⟨PolynomialRingsNs1186, PolynomialRingsNs2176, ?_⟩
  have h_eq_hyp_5218 : schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_350 c₁ c₂
      = schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_190 c₁ c₂ := by
    show schemeDef_76 c₁ c₂ x hx h ≫ (pullback.fst c₁.map c₂.map ≫ U.ι)
      = schemeDef_76 c₁ c₂ x hx h ≫ (pullback.snd c₁.map c₂.map ≫ U.ι)
    rw [scheme_eq_lem_262, scheme_eq_lem_118]
  have hbf : (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_350 c₁ c₂).base
      (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx)) = x := hfb
  have hbs : (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_190 c₁ c₂).base
      (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx)) = x := finrank_le_lem_260
  have h_eq_hyp_7644 := schemes_curves_eq_of_scheme_lem_1154 (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_350 c₁ c₂)
    (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_190 c₁ c₂) h_eq_hyp_5218
    (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx)) x hbf hbs
  obtain ⟨σ, hσ⟩ : ∃ σ : (schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h) ⟶
      (Spec (U.toScheme.residueField (schemeSchemeDef_52 U x hx))).presheaf.stalk
        (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx)),
      σ = (schemeDef_76 c₁ c₂ x hx h).stalkMap (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx)) :=
    ⟨_, rfl⟩
  have h_step_hyp_41446 : (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_350 c₁ c₂).stalkMap
        (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx))
      = (schemesCurvesDef_350 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_step_hyp_44318 : (schemeDef_76 c₁ c₂ x hx h ≫ schemesCurvesDef_190 c₁ c₂).stalkMap
        (idealPrimeSchemeDef (schemeSchemeDef_52 U x hx))
      = (schemesCurvesDef_190 c₁ c₂).stalkMap (schemesCurvesDef_252 c₁ c₂ x hx h) ≫ σ := by
    rw [hσ]
    exact Scheme.Hom.stalkMap_comp _ _ _
  have h_eq_hyp_322 : schemesCurvesDef_456 c₁ c₂ x hx h ≫ σ
      = schemesCurvesDef_574 c₁ c₂ x hx h ≫ σ := by
    rw [schemes_curves_eq_lem_1620, schemes_curves_eq_lem_1874, Category.assoc, Category.assoc,
      ← h_step_hyp_41446, ← h_step_hyp_44318]
    exact h_eq_hyp_7644
  intro a
  have hc := congrArg CommRingCat.Hom.hom h_eq_hyp_322
  have h0 : σ.hom ((schemesCurvesDef_456 c₁ c₂ x hx h).hom a)
      = σ.hom ((schemesCurvesDef_574 c₁ c₂ x hx h).hom a) := DFunLike.congr_fun hc a
  refine ideal_mem_lem_240 σ.hom ?_
  rw [map_sub, ← h0, sub_self]

theorem schemes_curves_prop_of_ideal_scheme_lem_486
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (hinv : SchemesCurvesNs822 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (j : Fin n)
    (h_step_hyp_46074 : ∀ i : Fin n, i ≠ j → c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i)
    (x : X) (hx : x ∈ U)
    (h_mem_hyp_4242 : c₁.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_mem_hyp_4182 : c₂.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (schemeDef_146 c₁ c₂)]
    (h : IsSchemeMemPred c₁ c₂ x hx) :
    IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_350 c₁ c₂)) (schemesCurvesDef_252 c₁ c₂ x hx h) =
      IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_190 c₁ c₂)) (schemesCurvesDef_252 c₁ c₂ x hx h) := by
  classical
  obtain ⟨PolynomialRingsNs1186, PolynomialRingsNs2176, h_step_hyp_4612⟩ := schemes_curves_eq_of_scheme_lem_1070 k p c₁ c₂ x hx h
  have h_step_hyp_30470 : ∀ a : ↥(X.presheaf.stalk x),
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom a - (schemesCurvesDef_574 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_step_hyp_4612 a)
    rwa [neg_sub] at hneg
  have hfb : (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) = x :=
    schemes_curves_eq_lem_1240 c₁ c₂ x hx h
  have finrank_le_lem_260 : (schemesCurvesDef_190 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) = x :=
    schemes_curves_eq_lem_4038 c₁ c₂ x hx h
  let h_step_hyp_9488 : Algebra k ↥(X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  have h_step_hyp_7270 : IsNoetherianRing
      ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) := inferInstance
  let h_step_hyp_9644 : Algebra ℚ ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((schemeDef_52 k (schemesCurvesDef_350 c₁ c₂ ≫ p) (schemesCurvesDef_252 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have hinv' : idealIdealDef_2 k p I m * idealIdealSchemeDef_22 k p I ≤ I := hinv
  have h_matrix_hyp_10 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x * idealIdealDef_28 k (IsIdealPrimeAbsExistsPred4 I x)
      ≤ IsIdealPrimeAbsExistsPred4 I x := by
    have h0 := schemes_curves_le_of_ideal_lem_36 hinv' x
    rw [schemes_curves_eq_of_ideal_lem_438, schemes_curves_eq_of_ideal_scheme_lem_70 k p I x] at h0
    exact h0
  have hM₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
      ∈ IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x :=
    schemes_curves_mem_of_ideal_lem_86 (idealIdealDef_2 k p I m) x ⟨U, hU⟩ hx h_mem_hyp_4242
  have hM₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)
      ∈ IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x :=
    schemes_curves_mem_of_ideal_lem_86 (idealIdealDef_2 k p I m) x ⟨U, hU⟩ hx h_mem_hyp_4182
  have val_fld_2760 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i) = (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i) :=
    fun i hi => congrArg _ (h_step_hyp_46074 i hi)
  have h12 : Ideal.map (schemesCurvesDef_456 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x)
      ≤ Ideal.map (schemesCurvesDef_574 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x) := by
    have coeff_ne_zero_of_val_lem : ∀ i : Fin n, i ≠ j →
        (schemesCurvesDef_574 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i))
          = (schemesCurvesDef_456 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i)) := by
      intro i hi
      rw [val_fld_2760 i hi, ← PolynomialRingsNs1186 i, val_fld_2760 i hi]
    have hj' : (schemesCurvesDef_574 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j))
        + (schemesCurvesDef_574 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)
              - (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j))
        = (schemesCurvesDef_456 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)) := by
      rw [map_sub, PolynomialRingsNs1186 j]
      ring
    have hβ : (schemesCurvesDef_574 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)
          - (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) :=
      ideal_mem_of_scheme_lem_6 (schemesCurvesDef_190 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x
        finrank_le_lem_260 (Submodule.sub_mem _ hg₂ hg₁)
    exact (schemes_curves_prop_of_scheme_lem_256 k p hU c₁ j x hx (fun _ => rfl)
      (schemesCurvesDef_574 c₁ c₂ x hx h).hom (schemesCurvesDef_456 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) - (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j))
      h_step_hyp_4612 hβ (fun a => (PolynomialRingsNs2176 a).symm) coeff_ne_zero_of_val_lem hj').1
      (IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x) (IsIdealPrimeAbsExistsPred4 I x)
      (Submodule.sub_mem _ hM₂ hM₁) h_matrix_hyp_10
  have h21 : Ideal.map (schemesCurvesDef_574 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x)
      ≤ Ideal.map (schemesCurvesDef_456 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x) := by
    have coeff_ne_zero_of_val_lem : ∀ i : Fin n, i ≠ j →
        (schemesCurvesDef_456 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i))
          = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
              ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i)) := by
      intro i hi
      rw [← val_fld_2760 i hi, PolynomialRingsNs1186 i, val_fld_2760 i hi]
    have hj' : (schemesCurvesDef_456 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
        + (schemesCurvesDef_456 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
              - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
        = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)) := by
      rw [map_sub, ← PolynomialRingsNs1186 j]
      ring
    have hβ : (schemesCurvesDef_456 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
          - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) :=
      ideal_mem_of_scheme_lem_6 (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x
        hfb (Submodule.sub_mem _ hg₁ hg₂)
    exact (schemes_curves_prop_of_scheme_lem_256 k p hU c₂ j x hx (fun _ => rfl)
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom (schemesCurvesDef_574 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
      h_step_hyp_30470 hβ PolynomialRingsNs2176 coeff_ne_zero_of_val_lem hj').1
      (IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x) (IsIdealPrimeAbsExistsPred4 I x)
      (Submodule.sub_mem _ hM₁ hM₂) h_matrix_hyp_10
  have key : Ideal.map (schemesCurvesDef_456 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x)
      = Ideal.map (schemesCurvesDef_574 c₁ c₂ x hx h).hom (IsIdealPrimeAbsExistsPred4 I x) :=
    le_antisymm h12 h21
  rw [schemes_curves_eq_of_ideal_scheme_lem_734, schemes_curves_eq_of_ideal_scheme_lem_734,
    ideal_eq_of_scheme_lem_34 (schemesCurvesDef_350 c₁ c₂) I (schemesCurvesDef_252 c₁ c₂ x hx h) x hfb,
    ideal_eq_of_scheme_lem_34 (schemesCurvesDef_190 c₁ c₂) I (schemesCurvesDef_252 c₁ c₂ x hx h) x finrank_le_lem_260]
  exact key

private theorem schemes_curves_eq_of_scheme_lem_914 {X Z : Scheme.{u}} (z : ↥Z) {x₁ x₂ : ↥X}
    (hx : x₁ = x₂) (α : X.presheaf.stalk x₁ ⟶ Z.presheaf.stalk z)
    (β : X.presheaf.stalk x₂ ⟶ Z.presheaf.stalk z)
    (hαβ : α = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hx) ≫ β) :
    Spec.map α ≫ X.fromSpecStalk x₁ = Spec.map β ≫ X.fromSpecStalk x₂ := by
  subst hx
  rw [hαβ, eqToHom_refl, Category.id_comp]

private theorem schemes_curves_prop_of_scheme_lem_44 {X Y Z : Scheme.{u}} (h_step_hyp_7902 : Z ⟶ Y) (f g : Y ⟶ X) (z : ↥Z)
    (w : ↥Y) (hw : h_step_hyp_7902.base z = w) (x : ↥X) (hf : f.base w = x) (hg : g.base w = x)
    (φ₁ φ₂ : X.presheaf.stalk x ⟶ Y.presheaf.stalk w)
    (hφ₁ : φ₁ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w)
    (hφ₂ : φ₂ = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm) ≫ g.stalkMap w)
    (ρ : Y.presheaf.stalk w ⟶ Z.presheaf.stalk z)
    (hρ : ρ = eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm) ≫ h_step_hyp_7902.stalkMap z)
    (det_exists_lem_30 : ∀ a : ↥(X.presheaf.stalk x), ρ.hom (φ₁.hom a) = ρ.hom (φ₂.hom a)) :
    Z.fromSpecStalk z ≫ h_step_hyp_7902 ≫ f = Z.fromSpecStalk z ≫ h_step_hyp_7902 ≫ g := by
  subst hφ₁
  subst hφ₂
  subst hρ
  subst hw
  subst hf
  have h_step_hyp_11550 : f.stalkMap (h_step_hyp_7902.base z) ≫ h_step_hyp_7902.stalkMap z
      = eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hg.symm)
          ≫ (g.stalkMap (h_step_hyp_7902.base z) ≫ h_step_hyp_7902.stalkMap z) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    have ha := det_exists_lem_30 a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, eqToHom_refl,
      CommRingCat.hom_id, RingHom.id_apply] at ha ⊢
    exact ha
  have key := schemes_curves_eq_of_scheme_lem_914 (X := X) z hg.symm
    (f.stalkMap (h_step_hyp_7902.base z) ≫ h_step_hyp_7902.stalkMap z) (g.stalkMap (h_step_hyp_7902.base z) ≫ h_step_hyp_7902.stalkMap z) h_step_hyp_11550
  have L : ∀ u : Y ⟶ X, Z.fromSpecStalk z ≫ h_step_hyp_7902 ≫ u
      = Spec.map (u.stalkMap (h_step_hyp_7902.base z) ≫ h_step_hyp_7902.stalkMap z)
        ≫ X.fromSpecStalk (u.base (h_step_hyp_7902.base z)) := by
    intro u
    rw [← Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk h_step_hyp_7902 (x := z), Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := h_step_hyp_7902.base z), ← Category.assoc,
      ← Spec.map_comp]
  rw [L f, L g]
  exact key

private theorem schemes_curves_eq_zero_of_ideal_scheme_lem_10 {Y : Scheme.{u}} (J : Y.IdealSheafData)
    (V : Y.affineOpens) {s : Γ(Y, V.1)} (hs : s ∈ J.ideal V) :
    (J.subschemeι.appLE V.1 (J.subschemeι ⁻¹ᵁ V.1) le_rfl).hom s = 0 := by
  have det_exists_lem_30 : J.subschemeι.ker = J := Scheme.IdealSheafData.ker_subschemeι ..
  have h2 : s ∈ (J.subschemeι.ker).ideal V := by rw [det_exists_lem_30]; exact hs
  have h3 : (J.subschemeι.app V.1).hom s = 0 :=
    RingHom.mem_ker.mp (J.subschemeι.ideal_ker_le V h2)
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, h3, map_zero]

private theorem schemes_curves_eq_of_ideal_scheme_lem_286 {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.IdealSheafData)
    (z : ↥((M.comap f).subscheme)) (w : ↥Y)
    (hw : (M.comap f).subschemeι.base z = w)
    (x : ↥X) (hf : f.base w = x) (U : X.Opens) (hU : IsAffineOpen U) (hxU : x ∈ U)
    (V : Y.Opens) (hV : IsAffineOpen V) (hwV : w ∈ V) (coreArithmeticDef_2818 : V ≤ f ⁻¹ᵁ U)
    (s : Γ(X, U)) (hs : s ∈ M.ideal ⟨U, hU⟩) :
    (eqToHom (congrArg (fun y : ↥Y => Y.presheaf.stalk y) hw.symm)
        ≫ (M.comap f).subschemeι.stalkMap z).hom
      ((eqToHom (congrArg (fun y : ↥X => X.presheaf.stalk y) hf.symm) ≫ f.stalkMap w).hom
        ((X.presheaf.germ U x hxU).hom s)) = 0 := by
  rw [schemes_curves_eq_of_scheme_lem_250 f w x hf U hxU V hwV coreArithmeticDef_2818 s]
  have hzV : z ∈ (M.comap f).subschemeι ⁻¹ᵁ V := by
    show (M.comap f).subschemeι.base z ∈ V
    rw [hw]
    exact hwV
  rw [schemes_curves_eq_of_scheme_lem_250 (M.comap f).subschemeι z w hw V hwV
      ((M.comap f).subschemeι ⁻¹ᵁ V) hzV le_rfl ((f.appLE U V coreArithmeticDef_2818).hom s)]
  have h3 : (f.appLE U V coreArithmeticDef_2818).hom s ∈ (M.comap f).ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.schemes_curves_mem_of_ideal_lem_44 M f ⟨U, hU⟩ ⟨V, hV⟩ coreArithmeticDef_2818 hs
  rw [schemes_curves_eq_zero_of_ideal_scheme_lem_10 (M.comap f) ⟨V, hV⟩ h3, map_zero]

private theorem schemes_curves_prop_of_ideal_scheme_lem_186
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (j : Fin n)
    (h_step_hyp_46074 : ∀ i : Fin n, i ≠ j → c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i)
    (x : X) (hx : x ∈ U)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    [IsLocallyNoetherian (schemeDef_146 c₁ c₂)]
    (h : IsSchemeMemPred c₁ c₂ x hx)
    (C : CommRingCat.{u})
    (ρ : (schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h) ⟶ C)
    (hv₁ : ρ.hom ((schemesCurvesDef_456 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j))) = 0)
    (hv₂ : ρ.hom ((schemesCurvesDef_456 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))) = 0) :
    ∀ a : ↥(X.presheaf.stalk x),
      ρ.hom ((schemesCurvesDef_456 c₁ c₂ x hx h).hom a)
        = ρ.hom ((schemesCurvesDef_574 c₁ c₂ x hx h).hom a) := by
  classical
  obtain ⟨PolynomialRingsNs1186, PolynomialRingsNs2176, h_step_hyp_4612⟩ := schemes_curves_eq_of_scheme_lem_1070 k p c₁ c₂ x hx h
  have h_step_hyp_30470 : ∀ a : ↥(X.presheaf.stalk x),
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom a - (schemesCurvesDef_574 c₁ c₂ x hx h).hom a
        ∈ IsLocalRing.maximalIdeal
            ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) := by
    intro a
    have hneg := Submodule.neg_mem _ (h_step_hyp_4612 a)
    rwa [neg_sub] at hneg
  have hfb : (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) = x :=
    schemes_curves_eq_lem_1240 c₁ c₂ x hx h
  have val_fld_2760 : ∀ i : Fin n, i ≠ j →
      (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 i) = (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i) :=
    fun i hi => congrArg _ (h_step_hyp_46074 i hi)
  let h_step_hyp_9488 : Algebra k ↥(X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  have h_step_hyp_7270 : IsNoetherianRing
      ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) := inferInstance
  let h_step_hyp_9644 : Algebra ℚ ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) :=
    RingHom.toAlgebra
      ((schemeDef_52 k (schemesCurvesDef_350 c₁ c₂ ≫ p) (schemesCurvesDef_252 c₁ c₂ x hx h)).comp
        (algebraMap ℚ k))
  have coeff_ne_zero_of_val_lem : ∀ i : Fin n, i ≠ j →
      (schemesCurvesDef_456 c₁ c₂ x hx h).hom ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i))
        = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
            ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 i)) := by
    intro i hi
    rw [← val_fld_2760 i hi, PolynomialRingsNs1186 i, val_fld_2760 i hi]
  have hj' : (schemesCurvesDef_456 c₁ c₂ x hx h).hom
        ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
      + (schemesCurvesDef_456 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
            - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
      = (schemesCurvesDef_574 c₁ c₂ x hx h).hom
          ((X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)) := by
    rw [map_sub, ← PolynomialRingsNs1186 j]
    ring
  have hβ : (schemesCurvesDef_456 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
        - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
      ∈ IsLocalRing.maximalIdeal
          ↥((schemeDef_146 c₁ c₂).presheaf.stalk (schemesCurvesDef_252 c₁ c₂ x hx h)) :=
    ideal_mem_of_scheme_lem_6 (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_252 c₁ c₂ x hx h) x
      hfb (Submodule.sub_mem _ hg₁ hg₂)
  have h_eq_hyp_5670 : (schemesCurvesDef_456 c₁ c₂ x hx h).hom
      ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j)
        - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j)) ∈ RingHom.ker ρ.hom := by
    rw [RingHom.mem_ker, map_sub, map_sub, hv₁, hv₂, sub_zero]
  have hsub := (schemes_curves_prop_of_scheme_lem_256 k p hU c₂ j x hx (fun _ => rfl)
    (schemesCurvesDef_456 c₁ c₂ x hx h).hom (schemesCurvesDef_574 c₁ c₂ x hx h).hom
    ((X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) - (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j))
    h_step_hyp_30470 hβ PolynomialRingsNs2176 coeff_ne_zero_of_val_lem hj').2 (RingHom.ker ρ.hom) h_eq_hyp_5670
  intro a
  have ha := hsub a
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at ha
  exact ha

theorem schemes_curves_prop_of_ideal_scheme_lem_62
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (_hm : 1 ≤ m)
    (h_step_hyp_28510 : SchemesCurvesNs822 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (j : Fin n)
    (h_step_hyp_46074 : ∀ i : Fin n, i ≠ j → c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i)
    (x : X) (hx : x ∈ U)
    (h_mem_hyp_4242 : c₁.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_mem_hyp_4182 : c₂.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (h_mem_hyp_3900 : x ∈ (idealIdealDef_2 k p I m).support)
    [IsLocallyNoetherian (schemeDef_146 c₁ c₂)]
    [IsLocallyNoetherian ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subscheme]
    (h : IsSchemeMemPred c₁ c₂ x hx)
    (z : ↥(((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subscheme))
    (hz : ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι.base z =
      schemesCurvesDef_252 c₁ c₂ x hx h) :
    (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
          schemesCurvesDef_350 c₁ c₂ =
      (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subscheme).fromSpecStalk z ≫
        ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
          schemesCurvesDef_190 c₁ c₂ := by
  classical
  obtain ⟨V₀, h_step_hyp_29214, h_step_hyp_53970⟩ :=
    AlgebraicGeometry.Scheme.schemes_curves_mem_of_scheme_lem_38 (schemesCurvesDef_252 c₁ c₂ x hx h)
  have h_mem_hyp_3604 : schemesCurvesDef_252 c₁ c₂ x hx h ∈ (schemesCurvesDef_350 c₁ c₂) ⁻¹ᵁ U := by
    show (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h) ∈ U
    rw [schemes_curves_eq_lem_1240 c₁ c₂ x hx h]
    exact hx
  obtain ⟨t, h_norm_le_hyp_118, hwt⟩ := h_step_hyp_53970.exists_basicOpen_le
    (V := (V₀ ⊓ ((schemesCurvesDef_350 c₁ c₂) ⁻¹ᵁ U) : (schemeDef_146 c₁ c₂).Opens))
    ⟨schemesCurvesDef_252 c₁ c₂ x hx h, ⟨h_step_hyp_29214, h_mem_hyp_3604⟩⟩ h_step_hyp_29214
  have h_step_hyp_28078 : IsAffineOpen ((schemeDef_146 c₁ c₂).basicOpen t) := h_step_hyp_53970.basicOpen t
  have h_step_hyp_33630 : ((schemeDef_146 c₁ c₂).basicOpen t) ≤ (schemesCurvesDef_350 c₁ c₂) ⁻¹ᵁ U :=
    fun y hy => (h_norm_le_hyp_118 hy).2
  refine schemes_curves_prop_of_scheme_lem_44
    ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι
    (schemesCurvesDef_350 c₁ c₂) (schemesCurvesDef_190 c₁ c₂) z (schemesCurvesDef_252 c₁ c₂ x hx h) hz x
    (schemes_curves_eq_lem_1240 c₁ c₂ x hx h) (schemes_curves_eq_lem_4038 c₁ c₂ x hx h)
    (schemesCurvesDef_456 c₁ c₂ x hx h) (schemesCurvesDef_574 c₁ c₂ x hx h)
    (schemes_curves_eq_lem_1620 c₁ c₂ x hx h) (schemes_curves_eq_lem_1874 c₁ c₂ x hx h) _ rfl ?_
  refine schemes_curves_prop_of_ideal_scheme_lem_186 k p hU c₁ c₂ j h_step_hyp_46074 x hx hg₁ hg₂ h _ _ ?_ ?_
  · exact schemes_curves_eq_of_ideal_scheme_lem_286 (schemesCurvesDef_350 c₁ c₂) (idealIdealDef_2 k p I m) z
      (schemesCurvesDef_252 c₁ c₂ x hx h) hz x (schemes_curves_eq_lem_1240 c₁ c₂ x hx h) U hU hx
      ((schemeDef_146 c₁ c₂).basicOpen t) h_step_hyp_28078 hwt h_step_hyp_33630 (c₁.artinGaloisDef_50 j) h_mem_hyp_4242
  · exact schemes_curves_eq_of_ideal_scheme_lem_286 (schemesCurvesDef_350 c₁ c₂) (idealIdealDef_2 k p I m) z
      (schemesCurvesDef_252 c₁ c₂ x hx h) hz x (schemes_curves_eq_lem_1240 c₁ c₂ x hx h) U hU hx
      ((schemeDef_146 c₁ c₂).basicOpen t) h_step_hyp_28078 hwt h_step_hyp_33630 (c₂.artinGaloisDef_50 j) h_mem_hyp_4182

private theorem schemes_curves_eq_of_closed_scheme_lem {Y Z : Scheme.{u}} (f : Z ⟶ Y) [IsClosedImmersion f]
    (W : Z.Opens) : ∃ V : Y.Opens, f ⁻¹ᵁ V = W := by
  have hind := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing
  obtain ⟨t, ht, h_step_hyp_8640⟩ := hind.isOpen_iff.mp W.2
  exact ⟨⟨t, ht⟩, TopologicalSpace.Opens.ext h_step_hyp_8640⟩

private theorem schemes_curves_eq_of_scheme_lem_166 {Z Y : Scheme.{u}} {W₀ W' : Z.Opens} (hle : W₀ ≤ W')
    {f g : Z ⟶ Y} (hfg : W'.ι ≫ f = W'.ι ≫ g) : W₀.ι ≫ f = W₀.ι ≫ g := by
  rw [← Scheme.homOfLE_ι _ hle, Category.assoc, hfg, Category.assoc]

theorem schemes_curves_prop_of_ideal_scheme_lem_42
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m)
    (hinv : SchemesCurvesNs822 k p I m)
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c₁ c₂ : SchemesCurvesNs632 p U n) (j : Fin n)
    (h_step_hyp_46074 : ∀ i : Fin n, i ≠ j → c₁.artinGaloisDef_50 i = c₂.artinGaloisDef_50 i)
    (x : X) (hx : x ∈ U)
    (h_mem_hyp_4242 : c₁.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (h_mem_hyp_4182 : c₂.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
    (hg₁ : (X.presheaf.germ U x hx).hom (c₁.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hg₂ : (X.presheaf.germ U x hx).hom (c₂.artinGaloisDef_50 j) ∈
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
    (hsupp : x ∈ (idealIdealDef_2 k p I m).support)
    [IsLocallyNoetherian (schemeDef_146 c₁ c₂)]
    [IsLocallyNoetherian ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subscheme] :
    ∃ h : IsSchemeMemPred c₁ c₂ x hx,
      ∃ W : (schemeDef_146 c₁ c₂).Opens, schemesCurvesDef_252 c₁ c₂ x hx h ∈ W ∧
        (∀ y : ↥(schemeDef_146 c₁ c₂), y ∈ W →
            IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_350 c₁ c₂)) y =
              IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_190 c₁ c₂)) y) ∧
        idealSchemeIdealDef_4 (I.comap (schemesCurvesDef_350 c₁ c₂)) W =
          idealSchemeIdealDef_4 (I.comap (schemesCurvesDef_190 c₁ c₂)) W ∧
        ((((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
                schemesCurvesDef_350 c₁ c₂ =
            (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ⁻¹ᵁ W).ι ≫
              ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫
                schemesCurvesDef_190 c₁ c₂) ∧
        ((c₁.mvpolyPolyIdealDef_54 {j}).comap (pullback.fst c₁.map c₂.map) =
          (c₂.mvpolyPolyIdealDef_54 {j}).comap (pullback.snd c₁.map c₂.map)) ∧
        ∀ S : Finset (Fin n), j ∉ S → c₁.mvpolyPolyIdealDef_54 S = c₂.mvpolyPolyIdealDef_54 S := by
  classical
  have h_step_hyp_48690 : IsSchemeMemPred c₁ c₂ x hx :=
    schemes_curves_prop_of_ideal_lem_286 c₁ c₂ j x hx h_step_hyp_46074 hg₁ hg₂
  have hst : IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_350 c₁ c₂)) (schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690) =
      IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_190 c₁ c₂)) (schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690) :=
    schemes_curves_prop_of_ideal_scheme_lem_486 k p I hm hinv hU c₁ c₂ j h_step_hyp_46074 x hx h_mem_hyp_4242 h_mem_hyp_4182 hg₁ hg₂
      h_step_hyp_48690
  obtain ⟨W₁, h_step_hyp_55368, hW₁⟩ :=
    schemes_curves_mem_of_ideal_scheme_lem_44 (I.comap (schemesCurvesDef_350 c₁ c₂)) (I.comap (schemesCurvesDef_190 c₁ c₂))
      (schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690) hst
  have h_log_supp_subset_hyp : schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690 ∈
      ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).support := by
    have hz : (schemesCurvesDef_350 c₁ c₂).base (schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690) ∈
        (idealIdealDef_2 k p I m).support := by
      rw [schemes_curves_eq_lem_1240 c₁ c₂ x hx h_step_hyp_48690]
      exact hsupp
    rw [Scheme.IdealSheafData.support_comap]
    exact hz
  have hrange : schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690 ∈
      Set.range (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι.base) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact h_log_supp_subset_hyp
  obtain ⟨z, hz⟩ := hrange
  have h_eq_hyp_5218 := schemes_curves_prop_of_ideal_scheme_lem_62 k p I hm hinv hU c₁ c₂ j h_step_hyp_46074 x hx
    h_mem_hyp_4242 h_mem_hyp_4182 hg₁ hg₂ hsupp h_step_hyp_48690 z hz
  obtain ⟨W', h_step_hyp_35540, hW'⟩ :=
    AlgebraicGeometry.spread_out_unique_of_isGermInjective'
      (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫ schemesCurvesDef_350 c₁ c₂)
      (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ≫ schemesCurvesDef_190 c₁ c₂)
      h_eq_hyp_5218
  obtain ⟨V, hV⟩ :=
    schemes_curves_eq_of_closed_scheme_lem ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι W'
  have h_mem_hyp_3818 : schemesCurvesDef_252 c₁ c₂ x hx h_step_hyp_48690 ∈ V := by
    have h1 : z ∈ ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ⁻¹ᵁ V := by
      rw [hV]
      exact h_step_hyp_35540
    have h2 : ((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι.base z ∈ V := h1
    rw [hz] at h2
    exact h2
  have h_step_hyp_11550 : ∀ y : ↥(schemeDef_146 c₁ c₂), y ∈ W₁ ⊓ V →
      IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_350 c₁ c₂)) y =
        IsIdealPrimeAbsExistsPred4 (I.comap (schemesCurvesDef_190 c₁ c₂)) y := fun y hy => hW₁ y hy.1
  have hle : (((idealIdealDef_2 k p I m).comap (schemesCurvesDef_350 c₁ c₂)).subschemeι ⁻¹ᵁ (W₁ ⊓ V))
      ≤ W' := by
    rw [← hV]
    intro w hw
    exact hw.2
  exact ⟨h_step_hyp_48690, W₁ ⊓ V, ⟨h_step_hyp_55368, h_mem_hyp_3818⟩, h_step_hyp_11550,
    schemes_curves_eq_of_ideal_scheme_lem_554 _ _ (W₁ ⊓ V) h_step_hyp_11550,
    schemes_curves_eq_of_scheme_lem_166 hle hW',
    schemes_curves_eq_lem_2858 c₁ c₂ {j},
    fun S hS => schemes_curves_eq_lem_286 hU c₁ c₂ S (by
      intro i hi
      refine h_step_hyp_46074 i ?_
      rintro rfl
      exact hS hi)⟩

end SchemesCurvesNs936
