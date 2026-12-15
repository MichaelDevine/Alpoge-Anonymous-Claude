import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_scheme_lem_1078 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem schemes_curves_eq_of_ideal_scheme_lem_804 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    idealSchemeIdealDef_14 f J = J.comap (inv f) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_714, schemes_curves_eq_of_ideal_scheme_lem_1078 (inv f) J, IsIso.inv_inv]

theorem schemes_curves_eq_of_ideal_scheme_lem_68 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    idealSchemeIdealDef_14 f (I.comap f) = I := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_804, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem schemes_curves_eq_of_ideal_closed_lem_12 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (idealSchemeIdealDef_14 f J).comap f = J := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_804, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem schemes_curves_eq_of_scheme_lem_132 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = idealSchemeIdealDef_14 w g.ker := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_714, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem schemes_curves_eq_of_ideal_scheme_lem_372 {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [schemes_curves_eq_of_scheme_lem_132, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      schemes_curves_eq_of_ideal_scheme_lem_68]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [schemes_curves_eq_of_scheme_lem_132, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      schemes_curves_eq_of_ideal_scheme_lem_804, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem schemes_curves_eq_of_ideal_scheme_lem_754 {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    idealSchemeIdealDef_14 (w ≫ g) (I.comap w) = idealSchemeIdealDef_14 g I := by
  obtain ⟨θ, hθ⟩ := schemes_curves_eq_of_ideal_scheme_lem_372 w I
  rw [schemes_curves_eq_of_ideal_scheme_lem_714 (w ≫ g) (I.comap w), schemes_curves_eq_of_ideal_scheme_lem_714 g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem supp_eq_of_ideal_scheme_lem_20 {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem schemes_curves_eq_of_scheme_lem_676 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem schemes_curves_eq_of_scheme_lem_1068 {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem scheme_eq_lem_130 {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (h_step_hyp_16600 : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [h_step_hyp_16600, schemes_curves_eq_of_scheme_lem_676]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, schemes_curves_eq_of_scheme_lem_1068])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq h_step_hyp_16600),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem schemes_curves_eq_of_scheme_lem_106 {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem schemes_curves_eq_of_ideal_scheme_lem_1060 {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    idealSchemeIdealDef_14 u₁ (idealIdealSchemeDef_4 φ Z D)
      = idealIdealSchemeDef_4 ψ (idealSchemeIdealDef_14 u Z) (idealSchemeIdealDef_14 u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have abs_eq_lem_1044 : ∀ I : X.IdealSheafData,
      (idealSchemeIdealDef_14 u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [schemes_curves_eq_of_ideal_scheme_lem_804,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := schemes_curves_eq_of_ideal_scheme_lem_372 (inv u₁) (D.comap φ)
  have h_step_hyp_16600 : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [supp_eq_of_ideal_scheme_lem_20, ← schemes_curves_eq_of_scheme_lem_676, ← schemes_curves_eq_of_scheme_lem_676, hθ]
  obtain ⟨c, hc⟩ := scheme_eq_lem_130 θ _ _ h_step_hyp_16600
  rw [schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_1100,
    schemes_curves_eq_of_ideal_scheme_lem_1100, supp_eq_of_ideal_scheme_lem_14, supp_eq_of_ideal_scheme_lem_14,
    abs_eq_lem_1044 Z, abs_eq_lem_1044 D, ← schemes_curves_eq_of_scheme_lem_132]
  refine schemes_curves_eq_of_scheme_lem_106 c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace SchemesCurvesNs960

theorem core_arithmetic_prop_lem_14 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) (he : B.SchemesCurvesNs26 B') :
    SchemesCurvesNs960 j IsAbsExistsPred92 B' := by
  obtain ⟨hlen, σ, hci, h0, core_arithmetic_exists_lem_630, h_step_hyp_60468, det_exists_lem_30⟩ := h
  obtain ⟨h_eq_hyp_3682, e, he0, h_step_hyp_7466, h_step_hyp_20098⟩ := he
  have h_step_hyp_46436 : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.schemesCurvesDef_78 i = B.schemesCurvesDef_78 i ≫ (e i hq).hom :=
    fun i hp _ => h_step_hyp_7466 i hp
  have h_step_hyp_27814 : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => h_step_hyp_20098 i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = IsAbsExistsPred92.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have h_step_hyp_18294 : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_step_hyp_18294).hom) ≫ B'.schemesCurvesDef_78 i
        = IsAbsExistsPred92.schemesCurvesDef_78 i ≫ (σ i hi.le ≫ (e i h_step_hyp_18294.le).hom) := by
      rw [Category.assoc, h_step_hyp_46436 i h_step_hyp_18294 h_step_hyp_18294.le, ← Category.assoc, core_arithmetic_exists_lem_630 i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have h_step_hyp_18294 : i < B.length := by omega
    have hgoal : idealSchemeIdealDef_14 (σ i hi.le ≫ (e i h_step_hyp_18294.le).hom) (IsAbsExistsPred92.center i) = B'.center i := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_812, ← h_step_hyp_60468 i hi, ← h_step_hyp_27814 i h_step_hyp_18294 h_step_hyp_18294.le,
        schemes_curves_eq_of_ideal_scheme_lem_68]
    exact hgoal.symm
  · intro i hi
    have h_step_hyp_18294 : i < B.length := by omega
    have prop_fld_860 : idealSchemeIdealDef_14 (e i h_step_hyp_18294.le).hom (B.center i) = B'.center i := by
      rw [← h_step_hyp_27814 i h_step_hyp_18294 h_step_hyp_18294.le, schemes_curves_eq_of_ideal_scheme_lem_68]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_step_hyp_18294).hom).ker
        = idealIdealSchemeDef_4 (B'.schemesCurvesDef_78 i) (B'.center i)
            ((σ i hi.le ≫ (e i h_step_hyp_18294.le).hom).ker) := by
      rw [schemes_curves_eq_of_scheme_lem_132, det_exists_lem_30 i hi,
        schemes_curves_eq_of_ideal_scheme_lem_1060 (B.schemesCurvesDef_78 i) (B'.schemesCurvesDef_78 i)
          (e i h_step_hyp_18294.le).hom (e (i + 1) h_step_hyp_18294).hom (h_step_hyp_46436 i h_step_hyp_18294 h_step_hyp_18294.le) (B.center i)
          ((σ i hi.le).ker),
        prop_fld_860, schemes_curves_eq_of_scheme_lem_132]
    exact hgoal

theorem schemes_curves_prop_of_scheme_lem_324 {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {h_step_hyp_46818 : SchemesCurvesNs174 S'} {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B : SchemesCurvesNs174 X}
    (hpb : SchemesCurvesNs138 e h_step_hyp_46818 IsAbsExistsPred92) (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) :
    SchemesCurvesNs960 j' h_step_hyp_46818 B := by
  obtain ⟨h_eq_hyp_3682, τ, h_le_hyp_8702, h_step_hyp_7536, h_step_hyp_6594⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, core_arithmetic_exists_lem_630, h_step_hyp_60468, det_exists_lem_30⟩ := h
  have h_le_hyp_8384 : ∀ hp : (0 : ℕ) ≤ h_step_hyp_46818.length,
      τ 0 hp ≫ IsAbsExistsPred92.isoZero.hom = h_step_hyp_46818.isoZero.hom ≫ e := fun _ => h_le_hyp_8702
  have hiso : ∀ (i : ℕ) (hi : i ≤ h_step_hyp_46818.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have h_eq_hyp_7932 : τ 0 hi = h_step_hyp_46818.isoZero.hom ≫ e ≫ IsAbsExistsPred92.isoZero.inv := by
          rw [← Category.assoc, ← h_le_hyp_8384 hi]
          simp
        rw [h_eq_hyp_7932]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < h_step_hyp_46818.length := by omega
        have := ih (by omega)
        exact (h_step_hyp_7536 n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = h_step_hyp_46818.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, h_le_hyp_8702, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < IsAbsExistsPred92.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.schemesCurvesDef_78 i
        = h_step_hyp_46818.schemesCurvesDef_78 i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, core_arithmetic_exists_lem_630 i hiS, ← Category.assoc, (h_step_hyp_7536 i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < IsAbsExistsPred92.length := by omega
    have := hiso i hi.le
    have hgoal : idealSchemeIdealDef_14 (τ i hi.le ≫ σ i hiS.le) (h_step_hyp_46818.center i) = B.center i := by
      rw [h_step_hyp_6594 i hi, h_step_hyp_60468 i hiS]
      exact schemes_curves_eq_of_ideal_scheme_lem_754 (τ i hi.le) (σ i hiS.le) (IsAbsExistsPred92.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < IsAbsExistsPred92.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = idealIdealSchemeDef_4 (B.schemesCurvesDef_78 i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact det_exists_lem_30 i hiS
    exact hgoal

theorem schemes_curves_prop_of_closed_scheme_lem_26 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (IsAbsExistsPred92 : SchemesCurvesNs174 S) (B : SchemesCurvesNs174 X)
    (hS : IsAbsExistsPred92.length = 0) (hX : B.length = 0) :
    SchemesCurvesNs960 j IsAbsExistsPred92 B := by
  have key : ∀ i : ℕ, i ≤ IsAbsExistsPred92.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg IsAbsExistsPred92.IsAbsEqPred4 (key i hi)) ≫ IsAbsExistsPred92.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.IsAbsEqPred4 (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem schemes_curves_prop_of_closed_scheme_lem_28 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {IsAbsExistsPred92 : SchemesCurvesNs174 S} {B B' : SchemesCurvesNs174 X}
    (he : B.SchemesCurvesNs26 B') (h : SchemesCurvesNs960 j IsAbsExistsPred92 B) :
    SchemesCurvesNs960 j IsAbsExistsPred92 B' :=
  core_arithmetic_prop_lem_14 j h he

end SchemesCurvesNs960

end SchemesCurvesNs936
