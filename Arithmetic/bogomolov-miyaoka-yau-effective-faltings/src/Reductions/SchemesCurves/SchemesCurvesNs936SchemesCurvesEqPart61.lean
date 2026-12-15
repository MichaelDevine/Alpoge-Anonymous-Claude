import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme258
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme38
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_304 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

namespace SchemesCurvesNs560

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]

def IsMvpolyPolyLogHeightExistsPred (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) : ∀ (i : ℕ), ↥(S.artinGaloisDef_40 i) → Prop
  | 0 => fun _ => True
  | (i + 1) => fun x =>
      (S.idealDef_10 i).base x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) ∧
        IsMvpolyPolyLogHeightExistsPred S i ((S.idealDef_10 i).base x)

@[simp] theorem supp_iff_lem_24 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (x : ↥(S.artinGaloisDef_40 0)) : S.IsMvpolyPolyLogHeightExistsPred 0 x := trivial

@[simp] theorem supp_iff_lem_76 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ) (x : ↥(S.artinGaloisDef_40 (i + 1))) :
    S.IsMvpolyPolyLogHeightExistsPred (i + 1) x ↔
      ((S.idealDef_10 i).base x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) ∧
        S.IsMvpolyPolyLogHeightExistsPred i ((S.idealDef_10 i).base x)) :=
  Iff.rfl

private theorem schemes_curves_prop_lem_564 [AlgebraicGeometry.IsReduced Y]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) :
    ∀ (i : ℕ), i ≤ S.mvpolyPolySuppDef → ∀ C : Set ↥(S.schemeDef_268 i),
      C ∈ irreducibleComponents ↥(S.schemeDef_268 i) →
      ∀ ξ : ↥(S.schemeDef_268 i), IsGenericPoint ξ C →
      S.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base ξ) := by
  intro i
  induction i with
  | zero =>
    intro _ _ _ _ _
    exact S.supp_iff_lem_24 _
  | succ i ih =>
    intro hi C hC ξ hξ
    have hi' : i < S.mvpolyPolySuppDef := Nat.lt_of_succ_le hi
    obtain ⟨C', hC', val_fld_128, hfr⟩ := S.schemes_curves_mem_lem_230 hN i hi' C hC ξ hξ
    have key : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base ξ)
        = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base ξ) := by
      have h : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base ξ
          = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base ξ := by
        rw [S.schemes_curves_eq_lem_3074 i]
      simpa using h
    refine (S.supp_iff_lem_76 i _).mpr ⟨?_, ?_⟩
    · rw [← key]
      exact S.supp_prop_lem_8 i C' hC' hfr _ val_fld_128
    · rw [← key]
      exact ih (Nat.le_of_succ_le hi) C' hC' _ val_fld_128

theorem schemes_curves_prop_lem_366 [AlgebraicGeometry.IsReduced Y] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i ≤ S.mvpolyPolySuppDef)
    (C : Set ↥(S.schemeDef_268 i)) (hC : C ∈ irreducibleComponents ↥(S.schemeDef_268 i))
    (ξ : ↥(S.schemeDef_268 i)) (hξ : IsGenericPoint ξ C) :
    S.IsMvpolyPolyLogHeightExistsPred i ((S.IsSchemesCurvesLePred14 i).base ξ) :=
  schemes_curves_prop_lem_564 S hN i hi C hC ξ hξ

theorem schemes_curves_prop_lem_106 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (U : (S.artinGaloisDef_40 (i + 1)).Opens)
    (hU : (U : Set ↥(S.artinGaloisDef_40 (i + 1))) ⊆
      ⇑(S.idealDef_10 i).base ⁻¹' ((S.IsSuppIffPred6 i : (S.artinGaloisDef_40 i).Opens) : Set ↥(S.artinGaloisDef_40 i))) :
    AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.idealDef_10 i) := by
  have : CategoryTheory.IsIso (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) :=
    S.schemes_curves_dvd_lem_2 i hi
  have : AlgebraicGeometry.IsOpenImmersion (S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) := inferInstance
  have hle : U ≤ (TopologicalSpace.Opens.map (S.idealDef_10 i).base).obj (S.IsSuppIffPred6 i) := by
    intro x hx
    exact hU hx
  have key : (S.artinGaloisDef_40 (i + 1)).homOfLE hle ≫
      ((S.idealDef_10 i ∣_ S.IsSuppIffPred6 i) ≫ (S.IsSuppIffPred6 i).ι) = U.ι ≫ S.idealDef_10 i := by
    rw [AlgebraicGeometry.morphismRestrict_ι, ← CategoryTheory.Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  rw [← key]
  infer_instance

theorem schemes_curves_mem_lem_68 (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ)
    (C : Set ↥(S.schemeDef_268 (i + 1))) (η : ↥(S.schemeDef_268 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_268 i)) (val_fld_128 : IsGenericPoint ((S.schemesCurvesDef_570 i).base η) C')
    (x : ↥(S.artinGaloisDef_40 (i + 1))) (hx : x ∈ ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base '' C) :
    (S.idealDef_10 i).base x ∈ ⇑(S.IsSchemesCurvesLePred14 i).base '' C' := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hcont : Continuous ⇑(S.schemesCurvesDef_570 i).base := (S.schemesCurvesDef_570 i).base.hom.continuous
  have h_mem_hyp_2474 : closure ({η} : Set ↥(S.schemeDef_268 (i + 1))) = C := hη
  have h_step_hyp_47496 : closure ({(S.schemesCurvesDef_570 i).base η} : Set ↥(S.schemeDef_268 i)) = C' := val_fld_128
  have hclosed : IsClosed (⇑(S.schemesCurvesDef_570 i).base ⁻¹' C') := by
    rw [← h_step_hyp_47496]
    exact isClosed_closure.preimage hcont
  have hsub : C ⊆ ⇑(S.schemesCurvesDef_570 i).base ⁻¹' C' := by
    rw [← h_mem_hyp_2474]
    refine closure_minimal ?_ hclosed
    intro z hz
    have hz' : z = η := hz
    subst hz'
    rw [Set.mem_preimage, ← h_step_hyp_47496]
    exact subset_closure rfl
  refine ⟨(S.schemesCurvesDef_570 i).base c, hsub hc, ?_⟩
  have key : ((S.schemesCurvesDef_570 i) ≫ (S.IsSchemesCurvesLePred14 i)).base c
      = ((S.IsSchemesCurvesLePred14 (i + 1)) ≫ (S.idealDef_10 i)).base c := by
    rw [S.schemes_curves_eq_lem_3074 i]
  simpa using key

private theorem schemes_curves_mem_of_scheme_lem_14 {X₀ X₁ : Scheme.{u}}
    (π : X₁ ⟶ X₀) (V : X₁.Opens)
    (h_step_hyp_26980 : Topology.IsOpenEmbedding ⇑(V.ι ≫ π).base)
    {x y : ↥X₁} (hx : x ∈ V) (hy : y ∈ V)
    (h : π.base x ∈ closure ({π.base y} : Set ↥X₀)) :
    x ∈ closure ({y} : Set ↥X₁) := by
  have hvx : V.ι.base (⟨x, hx⟩ : ↥V) = x := rfl
  have hvy : V.ι.base (⟨y, hy⟩ : ↥V) = y := rfl
  have h' : (V.ι ≫ π).base (⟨y, hy⟩ : ↥V) ⤳ (V.ι ≫ π).base (⟨x, hx⟩ : ↥V) := by
    rw [schemes_curves_eq_of_scheme_lem_304 V.ι π (⟨x, hx⟩ : ↥V), schemes_curves_eq_of_scheme_lem_304 V.ι π (⟨y, hy⟩ : ↥V), hvx, hvy]
    exact specializes_iff_mem_closure.mpr h
  have hspec : (⟨y, hy⟩ : ↥V) ⤳ (⟨x, hx⟩ : ↥V) := h_step_hyp_26980.isInducing.specializes_iff.mp h'
  have hfin := hspec.map V.ι.base.hom.continuous
  rw [hvx, hvy] at hfin
  exact specializes_iff_mem_closure.mp hfin

private theorem schemes_curves_mem_of_supp_lem [AlgebraicGeometry.IsReduced Y]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (C : Set ↥(S.schemeDef_268 (i + 1))) (η : ↥(S.schemeDef_268 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_268 i)) (val_fld_128 : IsGenericPoint ((S.schemesCurvesDef_570 i).base η) C')
    (x : ↥(S.artinGaloisDef_40 (i + 1)))
    (hx : (S.idealDef_10 i).base x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)))
    (hmem : (S.idealDef_10 i).base x ∈ ⇑(S.IsSchemesCurvesLePred14 i).base '' C') :
    x ∈ ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base '' C := by
  have h_eq_hyp_9062 : IsGenericPoint ((S.IsSchemesCurvesLePred14 (i + 1)).base η) (⇑(S.IsSchemesCurvesLePred14 (i + 1)).base '' C) :=
    SchemesCurvesNs936.schemes_curves_prop_of_closed_lem (S.closed_prop_lem_32 (i + 1)) hη
  have h_step_hyp_20808 : IsGenericPoint ((S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η))
      (⇑(S.IsSchemesCurvesLePred14 i).base '' C') :=
    SchemesCurvesNs936.schemes_curves_prop_of_closed_lem (S.closed_prop_lem_32 i) val_fld_128
  have h_step_hyp_63454 : closure ({(S.IsSchemesCurvesLePred14 (i + 1)).base η} : Set ↥(S.artinGaloisDef_40 (i + 1)))
      = ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base '' C := h_eq_hyp_9062
  have h_step_hyp_43646 : closure ({(S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η)} : Set ↥(S.artinGaloisDef_40 i))
      = ⇑(S.IsSchemesCurvesLePred14 i).base '' C' := h_step_hyp_20808
  have key : (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base η)
      = (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base η) := by
    have h : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base η
        = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base η := by
      rw [S.schemes_curves_eq_lem_3074 i]
    simpa using h
  have h_step_hyp_1094 : (S.idealDef_10 i).base x ∈
      closure ({(S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base η)} : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [← key, h_step_hyp_43646]
    exact hmem
  have hy₀ : (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base η) ∉
      ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
    intro h_le_hyp_14668
    exact hx (closure_minimal (Set.singleton_subset_iff.mpr h_le_hyp_14668)
      ((S.idealDef_184 i).support).2 h_step_hyp_1094)
  obtain ⟨V, h_step_hyp_56340⟩ : ∃ V : (S.artinGaloisDef_40 (i + 1)).Opens,
      V = (TopologicalSpace.Opens.map (S.idealDef_10 i).base).obj (S.IsSuppIffPred6 i) := ⟨_, rfl⟩
  have h_scheme_hyp_2 : (V : Set ↥(S.artinGaloisDef_40 (i + 1))) ⊆
      ⇑(S.idealDef_10 i).base ⁻¹'
        ((S.IsSuppIffPred6 i : (S.artinGaloisDef_40 i).Opens) : Set ↥(S.artinGaloisDef_40 i)) := by
    rw [h_step_hyp_56340]
    intro y hy
    exact hy
  have h_step_hyp_40996 : AlgebraicGeometry.IsOpenImmersion (V.ι ≫ S.idealDef_10 i) :=
    S.schemes_curves_prop_lem_106 i hi V h_scheme_hyp_2
  have hxV : x ∈ V := by
    rw [h_step_hyp_56340]
    exact hx
  have hyV : (S.IsSchemesCurvesLePred14 (i + 1)).base η ∈ V := by
    rw [h_step_hyp_56340]
    exact hy₀
  have h_eq_hyp_1326 := schemes_curves_mem_of_scheme_lem_14 (S.idealDef_10 i) V
    (V.ι ≫ S.idealDef_10 i).isOpenEmbedding hxV hyV h_step_hyp_1094
  rw [← h_step_hyp_63454]
  exact h_eq_hyp_1326

theorem schemes_curves_prop_of_supp_lem [AlgebraicGeometry.IsReduced Y]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (h_le_hyp_13532 : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j)) (i : ℕ) (hi : i < S.mvpolyPolySuppDef)
    (C : Set ↥(S.schemeDef_268 (i + 1))) (η : ↥(S.schemeDef_268 (i + 1))) (hη : IsGenericPoint η C)
    (C' : Set ↥(S.schemeDef_268 i)) (val_fld_128 : IsGenericPoint ((S.schemesCurvesDef_570 i).base η) C')
    (x : ↥(S.artinGaloisDef_40 (i + 1)))
    (hx : (S.idealDef_10 i).base x ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) :
    ((S.idealDef_10 i).base x ∈ ⇑(S.IsSchemesCurvesLePred14 i).base '' C') ↔ (x ∈ ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base '' C) := by
  constructor
  · intro hmem
    exact schemes_curves_mem_of_supp_lem S i hi C η hη C' val_fld_128 x hx hmem
  · intro hxC
    exact schemes_curves_mem_lem_68 S i C η hη C' val_fld_128 x hxC

end SchemesCurvesNs560

namespace SchemesCurvesNs368

theorem supp_mem_of_ideal_lem_8 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData)
    (x : ↥X) (hx : x ∈ ((I.comap f).support : Set ↥X)) :
    f.base x ∈ (I.support : Set ↥Z) := by
  rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_34] at hx
  exact hx

def IsIdealSchemeMemPred : idealSchemeDef_52.{u} :=
  fun _ T => Scheme.IdealSheafData.vanishingIdeal T

private theorem schemes_curves_eq_of_scheme_lem_1020 {W : Scheme.{u}} {Z₁ Z₂ : TopologicalSpace.Closeds ↥W}
    {U : W.Opens} (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    {A : Type u} (g : A → ↥W) (hg : ∀ a, g a ∈ (U : Set ↥W)) :
    g ⁻¹' (Z₁ : Set ↥W) = g ⁻¹' (Z₂ : Set ↥W) := by
  ext a
  constructor
  · intro ha
    have h2 : g a ∈ (Z₁ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [h] at h2
    exact h2.1
  · intro ha
    have h2 : g a ∈ (Z₂ : Set ↥W) ∩ (U : Set ↥W) := ⟨ha, hg a⟩
    rw [← h] at h2
    exact h2.1

private theorem ideal_scheme_eq_lem_8 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens)
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W))
    (V : W.affineOpens) (hV : (V.1 : Set ↥W) ⊆ (U : Set ↥W)) :
    (Scheme.IdealSheafData.vanishingIdeal Z₁).ideal V
      = (Scheme.IdealSheafData.vanishingIdeal Z₂).ideal V := by
  have hg : ∀ a, (V.2.fromSpec).base a ∈ (U : Set ↥W) := by
    intro a
    have ha : (V.2.fromSpec).base a ∈ (V.1 : Set ↥W) := by
      rw [← IsAffineOpen.range_fromSpec V.2]
      exact Set.mem_range_self a
    exact hV ha
  exact congrArg PrimeSpectrum.vanishingIdeal
    (schemes_curves_eq_of_scheme_lem_1020 h (fun a => (V.2.fromSpec).base a) hg)

theorem ideal_scheme_prop_lem_6 {W : Scheme.{u}}
    (Z₁ Z₂ : TopologicalSpace.Closeds ↥W) (U : W.Opens) (x : ↥W) (hx : x ∈ (U : Set ↥W))
    (h : (Z₁ : Set ↥W) ∩ (U : Set ↥W) = (Z₂ : Set ↥W) ∩ (U : Set ↥W)) :
    IsIdealSchemeIdealIffPred2 (Scheme.IdealSheafData.vanishingIdeal Z₁)
      (Scheme.IdealSheafData.vanishingIdeal Z₂) x := by
  refine (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mpr ⟨U, hx, ?_⟩
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  refine congrArg _ ?_
  refine ideal_scheme_eq_lem_8 Z₁ Z₂ U h _ ?_
  intro y hy
  obtain ⟨z, -, rfl⟩ := hy
  exact z.2

private theorem ideal_eq_lem_176 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (P Q : Ideal B) (hP : Ideal.comap φ P = ⊤) :
    Ideal.comap φ Q = Ideal.comap φ (P * Q) := by
  have h1 : (1 : A) ∈ Ideal.comap φ P := by
    rw [hP]
    exact Submodule.mem_top
  have h2 : φ (1 : A) ∈ P := Ideal.mem_comap.mp h1
  rw [map_one] at h2
  have h_ne_hyp_344 : P = ⊤ := Submodule.eq_top_iff'.mpr fun x => by
    simpa using Ideal.mul_mem_left P x h2
  rw [h_ne_hyp_344, ← Ideal.one_eq_top, one_mul]

theorem schemes_curves_eq_of_ideal_scheme_lem_484 {X Z : Scheme.{u}} (f : X ⟶ Z) (U : X.Opens)
    (I J : X.IdealSheafData) (K : Z.IdealSheafData)
    (hmul : I * J = K.comap f) (hI : I.comap U.ι = ⊤) :
    J.comap U.ι = K.comap (U.ι ≫ f) := by
  have hcomp : K.comap (U.ι ≫ f) = (K.comap f).comap U.ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hcomp, ← hmul]
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion J U.ι V,
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (I * J) U.ι V]
  simp only [AlgebraicGeometry.Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine ideal_eq_lem_176 _ _ _ ?_
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I U.ι V, hI]
  simp

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
  [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]

omit [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] in
theorem schemes_curves_le_lem_346 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    ∀ i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef,
      AlgebraicGeometry.IsNoetherian ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i) :=
  fun i hi => (D.schemesCurvesDef_384 A).schemes_curves_prop_lem_1424 i hi

private theorem supp_mem_of_ideal_lem_14 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (A : IdealSchemeStruct58.{u}) :
    ∀ (i : ℕ), i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ E : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i).IdealSheafData,
        E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary i →
        ∀ x : ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i),
          x ∈ (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i)) →
          ¬ (D.schemesCurvesDef_384 A).IsMvpolyPolyLogHeightExistsPred i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x hx polynomial_rings_eq_lem_148
      rw [(schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx polynomial_rings_eq_lem_148
      have hilt : i < (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).length := hi
      rw [(schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemes_curves_eq_lem_3014 i hilt, List.mem_append] at hE
      have h_step_hyp_48136 := ((D.schemesCurvesDef_384 A).supp_iff_lem_76 i x).mp polynomial_rings_eq_lem_148
      rcases hE with hE | hE
      · obtain ⟨E', h_exp_le_hyp_114, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i)).support :
            Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemesCurvesNs936.schemes_curves_le_of_ideal_scheme_lem_156
              ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i)
              ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).center i) E') hx
        have h_mem_hyp_668 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i).base x ∈
            (E'.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i)) :=
          supp_mem_of_ideal_lem_8 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' h_exp_le_hyp_114 _ h_mem_hyp_668 h_step_hyp_48136.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [(schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal_eq_lem_180 i] at hx
        have h_mem_hyp_668 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i).base x ∈
            (((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).center i).support :
              Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i)) :=
          supp_mem_of_ideal_lem_8 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i)
            ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).center i) x hx
        exact h_step_hyp_48136.1 h_mem_hyp_668

theorem schemes_curves_not_of_ideal_supp_lem_2 (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (i : ℕ) (hi : i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef)
    (E : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i).IdealSheafData)
    (hE : E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary i)
    (x : ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))
    (hx : x ∈ (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i))) :
    ¬ (D.schemesCurvesDef_384 A).IsMvpolyPolyLogHeightExistsPred i x :=
  supp_mem_of_ideal_lem_14 D A i hi E hE x hx

private theorem matrix_eq_lem_1124 {A B : Scheme.{u}} {f g : A ⟶ B}
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiCompact g] (h : f = g) :
    AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g := by
  subst h
  rfl

private theorem scheme_eq_lem_24 {W B X : Scheme.{u}} (j : W ⟶ B) (e : X ≅ B)
    [AlgebraicGeometry.QuasiCompact j] [AlgebraicGeometry.QuasiCompact (j ≫ e.inv)] :
    (AlgebraicGeometry.Scheme.Hom.ker j).comap e.hom
      = AlgebraicGeometry.Scheme.Hom.ker (j ≫ e.inv) := by
  have h2 : (j ≫ e.inv) ≫ e.hom = j := by simp
  have : AlgebraicGeometry.QuasiCompact ((j ≫ e.inv) ≫ e.hom) := by
    rw [h2]
    infer_instance
  have h3 : AlgebraicGeometry.Scheme.Hom.ker j
      = AlgebraicGeometry.Scheme.Hom.ker ((j ≫ e.inv) ≫ e.hom) := matrix_eq_lem_1124 h2.symm
  rw [h3]
  exact SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_478 (j ≫ e.inv) e.hom

private theorem scheme_eq_lem_298 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    have h_integral_hyp_2 : (RingHom.ker
        (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1))).IsRadical := by
      rw [RingHom.ker_eq_comap_bot]
      exact Ideal.isRadical_bot.comap _
    exact le_trans (Ideal.radical_mono h1) h_integral_hyp_2
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

private theorem schemes_curves_eq_of_ideal_scheme_lem_664 {Z W : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (I : Z.IdealSheafData) (f : W ⟶ Z)
    (h : I = AlgebraicGeometry.Scheme.Hom.ker f) : I.radical = I := by
  subst h
  exact scheme_eq_lem_298 f

theorem ideal_scheme_eq_of_closed_lem_6 [AlgebraicGeometry.IsReduced Y]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (polynomial_rings_eq_lem_148 : IsClosed (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base)) :
    (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal 0 =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base, polynomial_rings_eq_lem_148⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0)) := by
  have hB : (D.schemesCurvesDef_384 A).idealDef_222 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.inv) :=
    SchemesCurvesNs560.scheme_eq_lem_268 (D.schemesCurvesDef_384 A)
  have hA : (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.inv) := by
    rw [SchemesCurvesNs226.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_120]
    exact scheme_eq_lem_24 D.emb (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero
  have hsupp : (⟨Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base, polynomial_rings_eq_lem_148⟩ :
      TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0))
      = ((D.schemesCurvesDef_384 A).idealDef_222 0).support :=
    TopologicalSpace.Closeds.ext
      (Scheme.IdealSheafData.range_subschemeι ((D.schemesCurvesDef_384 A).idealDef_222 0))
  have h_integral_hyp_2 : ((D.schemesCurvesDef_384 A).idealDef_222 0).radical = (D.schemesCurvesDef_384 A).idealDef_222 0 :=
    schemes_curves_eq_of_ideal_scheme_lem_664 ((D.schemesCurvesDef_384 A).idealDef_222 0)
      (D.emb ≫ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.inv) hB
  have key : Scheme.IdealSheafData.vanishingIdeal
      (⟨Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base, polynomial_rings_eq_lem_148⟩ :
        TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0))
      = (D.schemesCurvesDef_384 A).idealDef_222 0 := by
    rw [hsupp, Scheme.IdealSheafData.vanishingIdeal_support]
    exact h_integral_hyp_2
  exact hA.trans (hB.symm.trans key.symm)

def IsIdealClosedSchemeMemPred (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) (i : ℕ) : Prop :=
  ∀ C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i),
  ∀ ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 i), IsGenericPoint ξ C →
  ∀ hC : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C),
    IsIdealSchemeIdealIffPred2 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C, hC⟩ :
            TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)))
        (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) ∧
      idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
        (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) = 1

private theorem schemes_curves_eq_of_scheme_lem_950 {X : Scheme.{u}} (x : ↥X)
    (h_step_hyp_18522 : IsField ↑(X.presheaf.stalk x)) (y : ↥X) (hy : y ⤳ x) : y = x := by
  have hrange : Set.range ⇑(X.fromSpecStalk x).base = {z : ↥X | z ⤳ x} := by
    rw [AlgebraicGeometry.Scheme.range_fromSpecStalk]
  have hy' : y ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact hy
  have hx' : x ∈ Set.range ⇑(X.fromSpecStalk x).base := by
    rw [hrange]; exact specializes_refl x
  obtain ⟨a, ha⟩ := hy'
  obtain ⟨b, hb⟩ := hx'
  have hab : a = b := by
    let : Field ↑(X.presheaf.stalk x) := h_step_hyp_18522.toField
    have key : ∀ p q : PrimeSpectrum ↑(X.presheaf.stalk x), p = q := fun p q =>
      Subsingleton.elim p q
    exact key a b
  exact ha.symm.trans ((congrArg (fun t => (X.fromSpecStalk x).base t) hab).trans hb)

private theorem schemes_curves_mem_of_scheme_lem_26 {X : Scheme.{u}} (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) :
    closure ({x} : Set ↥X) ∈ irreducibleComponents ↥X := by
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro S hS hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hS.closure isClosed_closure
  have hy2 : closure ({y} : Set ↥X) = closure S := hy
  have hxS : x ∈ closure S := subset_closure (hsub (subset_closure rfl))
  have hyx : y = x := by
    refine h y (specializes_iff_mem_closure.mpr ?_)
    rw [hy2]
    exact hxS
  rw [hyx] at hy2
  rw [hy2]
  exact subset_closure

private theorem schemes_curves_eq_of_scheme_lem_762 {X B : Scheme.{u}} (e : X ≅ B) (x : ↥X)
    (h : ∀ y : ↥X, y ⤳ x → y = x) (w : ↥B) (hw : w ⤳ e.hom.base x) :
    w = e.hom.base x := by
  have hcont : Continuous ⇑e.inv.base := e.inv.base.hom.continuous
  have h1 : e.inv.base w ⤳ e.inv.base (e.hom.base x) := hw.map hcont
  have h2 : e.inv.base (e.hom.base x) = x := by
    rw [← schemes_curves_eq_of_scheme_lem_304 e.hom e.inv x, e.hom_inv_id]
    simp
  rw [h2] at h1
  have h3 := h _ h1
  have h4 : e.hom.base (e.inv.base w) = w := by
    rw [← schemes_curves_eq_of_scheme_lem_304 e.inv e.hom w, e.inv_hom_id]
    simp
  rw [← h4, h3]

private theorem schemes_curves_not_of_scheme_lem {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 0)) :
    ¬ IsField ↑(((D.schemesCurvesDef_384 A).artinGaloisDef_40 0).presheaf.stalk
      (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ)) := by
  intro h_step_hyp_18522
  have hB : (D.schemesCurvesDef_384 A).idealDef_222 0
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.inv) :=
    SchemesCurvesNs560.scheme_eq_lem_268 (D.schemesCurvesDef_384 A)
  have hcomap : (AlgebraicGeometry.Scheme.Hom.ker D.emb).comap
        (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker
          (D.emb ≫ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.inv) :=
    scheme_eq_lem_24 D.emb (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero
  have h_mem_hyp_1918 : ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ ∈
      ((((D.schemesCurvesDef_384 A).idealDef_222 0).support) : Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι ((D.schemesCurvesDef_384 A).idealDef_222 0)]
    exact ⟨ξ, rfl⟩
  have hz : (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.hom.base
        (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ)
      ∈ ((AlgebraicGeometry.Scheme.Hom.ker D.emb).support : Set ↥D.schemeDef_56) := by
    refine supp_mem_of_ideal_lem_8 (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.hom
      (AlgebraicGeometry.Scheme.Hom.ker D.emb) _ ?_
    rw [hcomap, ← hB]
    exact h_mem_hyp_1918
  have h_step_hyp_168 : ∀ y, y ⤳ ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ
      → y = ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ :=
    fun y hy => schemes_curves_eq_of_scheme_lem_950 _ h_step_hyp_18522 y hy
  have hcomp := schemes_curves_mem_of_scheme_lem_26
    ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero.hom.base (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ))
    (schemes_curves_eq_of_scheme_lem_762 (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).isoZero
      (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ) h_step_hyp_168)
  exact D.val_fld_4150 _ hcomp
    (closure_minimal (Set.singleton_subset_iff.mpr hz)
      (AlgebraicGeometry.Scheme.Hom.ker D.emb).support.2)

private theorem schemes_curves_prop_of_scheme_lem_652 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    IsIdealClosedSchemeMemPred D A 0 := by
  classical
  intro C hC ξ hξ h_subset_hyp_198
  have : AlgebraicGeometry.IsLocallyNoetherian ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 0) :=
    ((D.schemesCurvesDef_384 A).schemes_curves_prop_lem_1424 0 (Nat.zero_le _)).toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) :=
    (D.schemesCurvesDef_384 A).schemes_curves_prop_lem_696 (schemes_curves_le_lem_346 D A) 0
      (Nat.zero_le _)
  have h_eq_hyp_2418 := (D.schemesCurvesDef_384 A).closed_prop_lem_32 0
  have h_closed_hyp_114 : IsClosed (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base) := h_eq_hyp_2418.isClosed_range
  have h_eq_hyp_4574 := ideal_scheme_eq_of_closed_lem_6 D A h_closed_hyp_114
  set ArtinGaloisNs2700 : Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0) :=
    ⋃ C'' ∈ (irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) \ {C}),
      ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C'' with h_step_hyp_26782
  have hfin : (irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) \ {C}).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
  have h_closed_hyp_124 : IsClosed ArtinGaloisNs2700 := by
    rw [h_step_hyp_26782]
    exact hfin.isClosed_biUnion (fun C'' hC'' =>
      h_eq_hyp_2418.isClosedMap _ (isClosed_of_mem_irreducibleComponents C'' hC''.1))
  have hxU : ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ ∈ ArtinGaloisNs2700ᶜ := by
    intro hmem
    rw [h_step_hyp_26782] at hmem
    obtain ⟨C'', h_step_hyp_10924, hxim⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨z, h_step_hyp_44258, hz⟩ := hxim
    have h_step_hyp_38032 : z = ξ := h_eq_hyp_2418.injective hz
    subst h_step_hyp_38032
    have hsub : C ⊆ C'' := by
      rw [← hξ.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr h_step_hyp_44258)
        (isClosed_of_mem_irreducibleComponents C'' h_step_hyp_10924.1)
    exact h_step_hyp_10924.2 (subset_antisymm (hC.2 h_step_hyp_10924.1.1 hsub) hsub)
  have h_exists_hyp_82 : (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base) ∩ ArtinGaloisNs2700ᶜ
      = (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C) ∩ ArtinGaloisNs2700ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      refine ⟨?_, hy⟩
      by_cases hz : z ∈ C
      · exact ⟨z, hz, rfl⟩
      · refine absurd ?_ hy
        rw [h_step_hyp_26782]
        refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents z, ?_⟩
          ⟨z, mem_irreducibleComponent, rfl⟩
        intro h
        exact hz (h ▸ mem_irreducibleComponent)
    · rintro ⟨⟨z, hzC, rfl⟩, hy⟩
      exact ⟨⟨z, rfl⟩, hy⟩
  have hgen : IsGenericPoint (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ξ)
      (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C) :=
    SchemesCurvesNs936.schemes_curves_prop_of_closed_lem h_eq_hyp_2418 hξ
  have hmax : Maximal (fun s => IsIrreducible s ∧
      s ⊆ (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base))
      (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C) := by
    constructor
    · exact ⟨hC.1.image _ h_eq_hyp_2418.continuous.continuousOn, Set.image_subset_range _ _⟩
    · rintro b ⟨h_step_hyp_4466, h_step_hyp_47926⟩ hsub y hy
      have hpre : IsIrreducible (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ⁻¹' b) :=
        SchemesCurvesNs936.irred_prop_lem_18 h_eq_hyp_2418.isEmbedding h_step_hyp_4466 h_step_hyp_47926
      have h_subset_hyp_152 : C ⊆ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base ⁻¹' b :=
        fun z hz => hsub ⟨z, hz, rfl⟩
      have hle := hC.2 hpre h_subset_hyp_152
      obtain ⟨z, rfl⟩ := h_step_hyp_47926 hy
      exact ⟨z, hle hy, rfl⟩
  have h_step_hyp_18522 := schemes_curves_not_of_scheme_lem D A ξ
  refine ⟨?_, ?_⟩
  · rw [h_eq_hyp_4574]
    exact ideal_scheme_prop_lem_6 _ _ ⟨ArtinGaloisNs2700ᶜ, h_closed_hyp_124.isOpen_compl⟩ _ hxU h_exists_hyp_82
  · rw [h_eq_hyp_4574]
    exact SchemesCurvesNs936.ideal_scheme_eq_of_irred_lem_4 _ _ _ hmax hgen h_step_hyp_18522

private theorem schemes_curves_prop_of_scheme_lem_650 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (i : ℕ) (hi : i + 1 ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef) (ih : IsIdealClosedSchemeMemPred D A i) :
    IsIdealClosedSchemeMemPred D A (i + 1) := by
  classical
  intro C hC η h_step_hyp_41352 h_subset_hyp_198
  have hN := schemes_curves_le_lem_346 D A
  have hi' : i < (D.schemesCurvesDef_384 A).mvpolyPolySuppDef := Nat.lt_of_succ_le hi
  have hilt : i < (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).length := hi'
  obtain ⟨C', h_step_hyp_60758, val_fld_128, hfr⟩ :=
    (D.schemesCurvesDef_384 A).schemes_curves_mem_lem_230 hN i hi' C hC η h_step_hyp_41352
  have h_closed_hyp_108 : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C') :=
    ((D.schemesCurvesDef_384 A).closed_prop_lem_32 i).isClosedMap _
      (isClosed_of_mem_irreducibleComponents C' h_step_hyp_60758)
  obtain ⟨h_le_hyp_8424, h_step_hyp_30152⟩ := ih C' h_step_hyp_60758 _ val_fld_128 h_closed_hyp_108
  obtain ⟨V, hxV, h_step_hyp_53082⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mp h_le_hyp_8424
  obtain ⟨V', hV'⟩ : ∃ V' : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i).Opens, V' = V := ⟨V, rfl⟩
  have h_eq_hyp_322 : ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base (((D.schemesCurvesDef_384 A).schemesCurvesDef_570 i).base η)
      = ((D.schemesCurvesDef_384 A).idealDef_10 i).base (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η) := by
    have h : ((D.schemesCurvesDef_384 A).schemesCurvesDef_570 i ≫ (D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base η
        = ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1) ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base η := by
      rw [(D.schemesCurvesDef_384 A).schemes_curves_eq_lem_3074 i]
    simpa using h
  have hnot :=
    (D.schemesCurvesDef_384 A).supp_prop_lem_8 i C' h_step_hyp_60758 hfr _ val_fld_128
  have h_mem_hyp_364 : ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base (((D.schemesCurvesDef_384 A).schemesCurvesDef_570 i).base η)
      ∈ V' := by
    rw [hV']; exact hxV
  have h_step_hyp_35184 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap V'.ι
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
            TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap V'.ι := by
    rw [hV']; exact h_step_hyp_53082
  obtain ⟨U, h_step_hyp_7584⟩ : ∃ U : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)).Opens,
      U = (TopologicalSpace.Opens.map ((D.schemesCurvesDef_384 A).idealDef_10 i).base).obj
        (V' ⊓ (D.schemesCurvesDef_384 A).IsSuppIffPred6 i) := ⟨_, rfl⟩
  have h_step_hyp_29072 : (U : Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1))) ⊆
      ⇑((D.schemesCurvesDef_384 A).idealDef_10 i).base ⁻¹'
        (((D.schemesCurvesDef_384 A).IsSuppIffPred6 i : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i).Opens) :
          Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)) := by
    rw [h_step_hyp_7584]
    intro y hy
    exact hy.2
  have h_mem_hyp_3358 : ∀ y : ↥U, ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base y) ∉
      (((D.schemesCurvesDef_384 A).idealDef_184 i).support :
        Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)) := by
    intro y
    exact h_step_hyp_29072 y.2
  have hxU : ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η ∈ U := by
    rw [h_step_hyp_7584]
    have h1 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base
        (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η) ∈ V' := by
      rw [← h_eq_hyp_322]; exact h_mem_hyp_364
    have h2 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base
        (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η)
        ∈ (D.schemesCurvesDef_384 A).IsSuppIffPred6 i := by
      rw [← h_eq_hyp_322]; exact hnot
    exact ⟨h1, h2⟩
  have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_106 (D.schemesCurvesDef_384 A) i hi' U h_step_hyp_29072
  have h_step_hyp_41356 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).mvpoly_poly_tot_deg_ne_zero_lem_28 i).comap U.ι = ⊤ := by
    refine SchemesCurvesNs936.schemes_curves_eq_of_ideal_disjoint_lem_2 _ _ ?_
    rw [Set.disjoint_left]
    intro y hy hmem
    rw [(schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal_eq_lem_180 i] at hmem
    exact absurd (supp_mem_of_ideal_lem_8
      ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i) _ y hmem) (h_step_hyp_29072 hy)
  have matrix_eq_zero_lem_168 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal (i + 1)).comap U.ι
      = ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap
          (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
    schemes_curves_eq_of_ideal_scheme_lem_484 _ U _ _ _
      ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).prop_fld_1732 i hilt) h_step_hyp_41356
  have hle : U ≤ (TopologicalSpace.Opens.map ((D.schemesCurvesDef_384 A).idealDef_10 i).base).obj V' := by
    rw [h_step_hyp_7584]
    intro y hy
    exact hy.1
  have h_step_hyp_23964 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap
        (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i)
      = (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
            TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap
          (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
    AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_456
      ((D.schemesCurvesDef_384 A).idealDef_10 i) V' U hle _ _ h_step_hyp_35184
  have hLHS : (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap
        (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (SchemesCurvesNs936.schemeDef_258 U.ι
            (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C, h_subset_hyp_198⟩ :
              TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)))) := by
    refine SchemesCurvesNs936.ideal_scheme_eq_lem_32
      (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) _ _ ?_
    ext y
    have hcb := schemes_curves_eq_of_scheme_lem_304 U.ι ((D.schemesCurvesDef_384 A).idealDef_10 i) y
    have hiff := SchemesCurvesNs560.schemes_curves_prop_of_supp_lem
      (D.schemesCurvesDef_384 A) hN i hi' C η h_step_hyp_41352 C' val_fld_128 (U.ι.base y) (h_mem_hyp_3358 y)
    constructor
    · intro hy
      have hy1 : U.ι.base y ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C := hy
      have hy2 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base y)
          ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := hiff.mpr hy1
      have h_eq_hyp_7082 : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base y
          ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := by
        rw [hcb]; exact hy2
      exact h_eq_hyp_7082
    · intro hy
      have hy1 : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base y
          ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := hy
      have hy2 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base y)
          ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := by
        rw [← hcb]; exact hy1
      exact hiff.mp hy2
  refine ⟨(schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mpr ⟨U, hxU, ?_⟩, ?_⟩
  · exact matrix_eq_zero_lem_168.trans (h_step_hyp_23964.trans (hLHS.trans
      (SchemesCurvesNs936.ideal_scheme_eq_lem_38 U.ι
        (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C, h_subset_hyp_198⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)))).symm))
  · have e1 := SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_672 U.ι
      ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal (i + 1))
      (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U)
    have e2 := SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_672
      (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
      (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U)
    have h_step_hyp_8690 : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base
        (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U)
        = ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base (((D.schemesCurvesDef_384 A).schemesCurvesDef_570 i).base η) := by
      rw [schemes_curves_eq_of_scheme_lem_304 U.ι ((D.schemesCurvesDef_384 A).idealDef_10 i)
        (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U)]
      exact h_eq_hyp_322.symm
    calc SchemesCurvesNs936.idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal (i + 1))
          (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η)
        = SchemesCurvesNs936.idealIdealDef_62 (((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal (i + 1)).comap U.ι)
            (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U) := e1.symm
      _ = SchemesCurvesNs936.idealIdealDef_62 (((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap
            (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i))
            (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U) := by rw [matrix_eq_zero_lem_168]
      _ = SchemesCurvesNs936.idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            ((U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base
              (⟨((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base η, hxU⟩ : ↥U)) := e2
      _ = SchemesCurvesNs936.idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base
              (((D.schemesCurvesDef_384 A).schemesCurvesDef_570 i).base η)) := by rw [h_step_hyp_8690]
      _ = 1 := h_step_hyp_30152

private theorem schemes_curves_le_of_scheme_lem_18 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    ∀ i : ℕ, i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef → IsIdealClosedSchemeMemPred D A i := by
  intro i
  induction i with
  | zero => intro _; exact schemes_curves_prop_of_scheme_lem_652 D A
  | succ i ih => intro hi; exact schemes_curves_prop_of_scheme_lem_650 D A i hi (ih (Nat.le_of_succ_le hi))

theorem schemes_curves_prop_lem_864 [AlgebraicGeometry.IsReduced Y] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (A : IdealSchemeStruct58.{u}) (i : ℕ) (hi : i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef) :
    IsIdealClosedSchemeMemPred D A i :=
  schemes_curves_le_of_scheme_lem_18 D A i hi

theorem SchemeStruct46 (A : IdealSchemeStruct58.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
        TopologicalSpace.NoetherianSpace ↥((D.schemesCurvesDef_384 A).schemeDef_268 i) := by
  intro k _ _ Y _ _ polynomial_rings_eq_lem_6492 _ _ D i hi
  exact (D.schemesCurvesDef_384 A).schemes_curves_prop_lem_696 (schemes_curves_le_lem_346 D A) i hi

theorem ClosedSchemeStruct2 (A : IdealSchemeStruct58.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
        Topology.IsClosedEmbedding ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base := by
  intro k _ _ Y _ _ polynomial_rings_eq_lem_6492 _ _ D i _
  exact (D.schemesCurvesDef_384 A).closed_prop_lem_32 i

theorem schemes_curves_prop_of_scheme_lem_870 (A : IdealSchemeStruct58.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i),
      ∀ ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 i), IsGenericPoint ξ C →
      ∀ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary i,
        ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ ∉
          (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i)) := by
  intro k _ _ Y _ _ polynomial_rings_eq_lem_6492 _ _ D i hi C hC ξ hξ E hE hx
  exact schemes_curves_not_of_ideal_supp_lem_2 D A i hi E hE _ hx
    (SchemesCurvesNs560.schemes_curves_prop_lem_366 (D.schemesCurvesDef_384 A)
      (schemes_curves_le_lem_346 D A) i hi C hC ξ hξ)

theorem schemes_curves_prop_of_scheme_lem_716 (A : IdealSchemeStruct58.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i),
      ∀ ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C),
        IsIdealSchemeIdealIffPred2 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            (IsIdealSchemeMemPred ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)
              ⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C, hC⟩)
            (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) ∧
          idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) = 1 := by
  intro k _ _ Y _ _ polynomial_rings_eq_lem_6492 _ _ D i hi C hC ξ hξ h_subset_hyp_198
  exact schemes_curves_prop_lem_864 D A i hi C hC ξ hξ h_subset_hyp_198

theorem schemes_curves_prop_lem_1564 (A : IdealSchemeStruct58.{u}) :
    SchemeStruct52 IsIdealSchemeMemPred A :=
  { schemes_curves_prop_lem_696 := SchemeStruct46 A
    closed_prop_lem_32 := ClosedSchemeStruct2 A
    scheme_fld_10 := schemes_curves_prop_of_scheme_lem_870 A
    scheme_fld_36 := schemes_curves_prop_of_scheme_lem_716 A }

theorem supp_subset_of_ideal_lem_6 [AlgebraicGeometry.IsReduced Y]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) (i : ℕ) (hi : i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef)
    (C : Set ↥((D.schemesCurvesDef_384 A).schemeDef_268 i))
    (hC : C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i))
    (E : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i).IdealSheafData)
    (hE : E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary i) :
    ¬ (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C ⊆
        (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i))) := by
  intro hsub
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
  exact schemes_curves_prop_of_scheme_lem_870 A k Y polynomial_rings_eq_lem_6492 D i hi C hC ξ hξ E hE
    (hsub ⟨ξ, hξ.mem, rfl⟩)

end SchemesCurvesNs368

end SchemesCurvesNs936

end
