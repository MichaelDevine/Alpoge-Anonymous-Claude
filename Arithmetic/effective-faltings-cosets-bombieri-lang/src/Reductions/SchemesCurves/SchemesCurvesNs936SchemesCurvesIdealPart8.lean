import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppExists
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs634
import Reductions.SchemesCurves.SchemesCurvesNs936SuppAbsIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesPred78
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_ideal_scheme_lem_262 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (IsConvexMeasureExistsPred82 : Z = Z')
    (h : SchemesCurvesNs130 W p N μ Mem Z) : SchemesCurvesNs130 W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst IsConvexMeasureExistsPred82
  exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_216 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W p I m' Mem Z := by
  subst hm
  exact h

private theorem schemes_curves_mem_of_ideal_supp_lem_14 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (matrix_eq_zero_lem_168 : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.log_exp_le_of_norm_lem_12 i).IsSuppAbsIffPred := by
  refine (SchemesCurvesNs634.supp_iff_lem_68 (s.log_exp_le_of_norm_lem_12 i) x).2 ⟨J, ?_, hx⟩
  rw [SchemesCurvesDataNs.schemes_curves_eq_lem_194]
  exact matrix_eq_zero_lem_168

private theorem schemes_curves_eq_lem_3442 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem schemes_curves_mem_lem_364 {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_836 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs590 p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (SchemesCurvesNs430.schemesCurvesDef_538 s.toSchemesCurvesNs174).idealAbsDef_8 I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_86 s i hi

private theorem schemes_curves_prop_of_ideal_scheme_lem_132 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (h_finite_hyp_176 : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @SchemesCurvesNs646 k _ X p hfp A μ H) :
    @SchemesCurvesNs646 k _ X p' h_finite_hyp_176 A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem schemes_curves_eq_of_ideal_scheme_lem_720 {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @SchemesCurvesNs936.idealIdealSchemeDef_16 k _ _ X p hfp I m = I := by
  subst hm
  exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_630 k p I

private theorem schemes_curves_prop_of_ideal_lem_156 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u})
    (core_arithmetic_eq_lem_15176 : S.CoreArithmeticModelNs) [LocallyOfFiniteType S.schemesCurvesDef_52]
    (h_step_hyp_30152 : ∀ x : ↥S.scheme, idealIdealDef_62 S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : SchemesCurvesNs646 S.base S.schemesCurvesDef_52 S.ideal S.mult H)
    (u : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (h_finite_hyp_82 : LocallyOfFiniteType (u.proj t ≫ S.schemesCurvesDef_52))
    (h_step_hyp_26932 : Smooth (u.proj t ≫ S.schemesCurvesDef_52))
    (h_step_hyp_38846 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toSchemesCurvesNs430.convex_measure_le_lem_14 t H).support : Set ↥(u.obj t)) := by
  have := h_finite_hyp_82
  have := h_step_hyp_26932
  have := h_step_hyp_38846
  have hadm := schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502 S core_arithmetic_eq_lem_15176 h_step_hyp_30152 H hH u t ht
  have hsub := hadm.supp_subset_of_ideal_lem (le_of_eq hm1.symm)
  rw [SchemesCurvesNs246.schemes_curves_eq_of_ideal_scheme_lem_936 u H t] at hsub
  intro x hx
  apply hsub
  rw [SchemesCurvesNs936.schemes_curves_iff_of_ideal_lem_38]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (SchemesCurvesNs936.supp_iff_of_ideal_lem_12 (u.ideal t) x).2 hx

private theorem schemes_curves_prop_of_ideal_supp_lem_12 {k : Type u} [Field k] {W : Scheme.{u}}
    (core_arithmetic_prop_lem_2620 : IdealSchemeIdealStruct k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (CoreArithmeticNs1746 : W.IdealSheafData)
    (h_step_hyp_14184 : IsIdealSchemePropPred2 p CoreArithmeticNs1746)
    (h_abs_hyp_8 : (↑N.support : Set ↥W) ⊆ (↑CoreArithmeticNs1746.support : Set ↥W))
    (h_step_hyp_13196 : (↑Z.support : Set ↥W) ⊆ (↑CoreArithmeticNs1746.support : Set ↥W))
    (h_mem_hyp_3830 : IsOpen (⇑CoreArithmeticNs1746.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : CoreArithmeticNs1746.subscheme.IdealSheafData, SchemesCurvesNs420 J ∧
        (∀ x : ↥CoreArithmeticNs1746.subscheme, CoreArithmeticNs1746.subschemeι x ∉ Mem →
          ∃ V : CoreArithmeticNs1746.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap CoreArithmeticNs1746.subschemeι).comap V.ι) ∧
        SchemesCurvesNs542 CoreArithmeticNs1746.subscheme (CoreArithmeticNs1746.subschemeι ≫ p) J 1 (⇑CoreArithmeticNs1746.subschemeι ⁻¹' Mem)
          (Z.comap CoreArithmeticNs1746.subschemeι)) :
    SchemesCurvesNs130 W p N 1 Mem Z := by
  have h_step_hyp_40996 : IsOpenImmersion (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) :=
    core_arithmetic_prop_lem_2620.val_fld_1386 _ _
  have h_eq_hyp_322 : ∀ x : ↥(CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι x)
        = CoreArithmeticNs1746.subschemeι ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) x) := by
    intro x
    have hc := schemes_curves_eq_of_ideal_scheme_lem_258 (⊤ : W.Opens).ι CoreArithmeticNs1746
    have h2 := congrArg
      (fun f : (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have h_mem_hyp_3926 : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemesCurvesNs936.supp_iff_of_ideal_scheme_lem_14] at hy ⊢
    exact h_abs_hyp_8 hy
  have h_mem_hyp_2772 : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemesCurvesNs936.supp_iff_of_ideal_scheme_lem_14] at hy ⊢
    exact h_step_hyp_13196 hy
  rcases h_mem_hyp_3830 with complex_analytic_eq_lem_858 | ⟨J, h_step_hyp_29040, h_step_hyp_13894, h_step_hyp_25228⟩
  · refine SchemesCurvesNs130.core_arithmetic_prop_lem_28 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => CoreArithmeticNs1746.comap (⊤ : W.Opens).ι)
      (fun _ _ => core_arithmetic_prop_lem_2620.val_fld_502 _ p CoreArithmeticNs1746 h_step_hyp_14184)
      (fun _ _ => h_mem_hyp_3926) (fun _ _ => h_mem_hyp_2772)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹'
          (⇑CoreArithmeticNs1746.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ
          (⟨_, complex_analytic_eq_lem_858⟩ : CoreArithmeticNs1746.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← h_eq_hyp_322 x]
      exact SchemesCurvesNs936.supp_iff_of_ideal_scheme_lem_14 (⊤ : W.Opens).ι Z _
    · intro _ _ _ h_card_hyp_38; exact absurd h_card_hyp_38 (by simp)
    · intro _ _ _ h_card_hyp_38; exact absurd h_card_hyp_38 (by simp)
    · intro _ _ _ h_card_hyp_38; exact absurd h_card_hyp_38 (by simp)
  · refine SchemesCurvesNs130.core_arithmetic_prop_lem_28 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => CoreArithmeticNs1746.comap (⊤ : W.Opens).ι)
      (fun _ _ => core_arithmetic_prop_lem_2620.val_fld_502 _ p CoreArithmeticNs1746 h_step_hyp_14184)
      (fun _ _ => h_mem_hyp_3926) (fun _ _ => h_mem_hyp_2772)
      (fun _ _ => some (J.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ CoreArithmeticNs598 h_card_hyp_38
      obtain rfl : CoreArithmeticNs598 = J.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) := by simpa using h_card_hyp_38.symm
      exact core_arithmetic_prop_lem_2620.val_fld_1000 _ J h_step_hyp_29040
    · intro _ _ CoreArithmeticNs598 h_card_hyp_38 x hx
      obtain rfl : CoreArithmeticNs598 = J.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) := by simpa using h_card_hyp_38.symm
      have hx' : CoreArithmeticNs1746.subschemeι ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := h_eq_hyp_322 x
        simpa [hkx] using hc
      obtain ⟨V, hV, h_step_hyp_53082⟩ := h_step_hyp_13894 _ hx'
      refine ⟨(idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι
            ≫ idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746
          = Scheme.Hom.resLE (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) V
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746)).comap
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι
          = J.comap (((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι
              ≫ idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) V
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) V
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap CoreArithmeticNs1746.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) V
                ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V) le_rfl) := by rw [h_step_hyp_53082]
        _ = (N.comap CoreArithmeticNs1746.subschemeι).comap
              (Scheme.Hom.resLE (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) V
                ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap CoreArithmeticNs1746.subschemeι).comap
              (((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι
                ≫ idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) := by rw [e1]
        _ = ((N.comap CoreArithmeticNs1746.subschemeι).comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746)).comap
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746 ≫ CoreArithmeticNs1746.subschemeι)).comap
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι := by
              rw [schemes_curves_eq_of_ideal_scheme_lem_258]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ CoreArithmeticNs598 h_card_hyp_38
      obtain rfl : CoreArithmeticNs598 = J.comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) := by simpa using h_card_hyp_38.symm
      have hpc := SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_424 core_arithmetic_prop_lem_2620 h_step_hyp_25228
        (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746)
      have e2 : idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746 ≫ (CoreArithmeticNs1746.subschemeι ≫ p)
          = (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        schemes_curves_eq_of_ideal_scheme_lem_360 _ _ _
      have matrix_linear_eq_lem_9940 : (⇑(idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746) ⁻¹' (⇑CoreArithmeticNs1746.subschemeι ⁻¹' Mem))
          = ⇑((CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← h_eq_hyp_322 x]
        simp
      have matrix_linear_eq_lem_662 : (Z.comap CoreArithmeticNs1746.subschemeι).comap (idealSchemeDef_10 (⊤ : W.Opens).ι CoreArithmeticNs1746)
          = (Z.comap (⊤ : W.Opens).ι).comap (CoreArithmeticNs1746.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          schemes_curves_eq_of_ideal_scheme_lem_258]
      rw [e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662] at hpc
      exact hpc

namespace SchemesCurvesNs246

theorem schemes_curves_prop_lem_1608 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hopen : ∀ (k : Type u) [Field k], IdealSchemeIdealStruct k)
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) (h_step_hyp_6248 : T.mult = 1) :
    IsSchemesCurvesPropPred104 hinv A P T h := by
  intro hft artin_galois_eq_lem_782 i hi
  have h_finite_hyp_50 : LocallyOfFiniteType ((schemesCurvesDef_316 T h.valid hinv A).proj
      (schemesCurvesDef_316 T h.valid hinv A).length ≫
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) := hft
  have h_mem_hyp_4116 : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs := schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h
  have h_mem_hyp_3486 : ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).ideal x
        ≤ (((SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult : ℕ) : ℕ∞) :=
    schemes_curves_le_lem_210 h_eq_hyp_2502 P T h
  have hS1 : (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult = 1 := by
    simp [SchemesCurvesNs504.schemes_curves_eq_lem_1834, SchemesCurvesNs504.schemesCurvesDef_746, h_step_hyp_6248, SchemesCurvesNs936.ideal_scheme_eq_lem_50]
  have h_step_hyp_57186 : 1 ≤ (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base := h_mem_hyp_4116.charZero
  have h_le_hyp_5208 : Smooth ((schemesCurvesDef_316 T h.valid hinv A).proj
      (schemesCurvesDef_316 T h.valid hinv A).length ≫
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52) :=
    schemes_curves_prop_lem_1256 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116
      (schemesCurvesDef_316 T h.valid hinv A) (schemesCurvesDef_316 T h.valid hinv A).length le_rfl
  have h_eq_hyp_5270 := schemes_curves_prop_lem_1280 h_eq_hyp_2502 P T h
  have h_eq_hyp_1304 := schemes_curves_prop_of_ideal_lem_138 h_eq_hyp_2502
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116 h_mem_hyp_3486 (SchemesCurvesNs504.idealDef_108 T h.valid)
    h_eq_hyp_5270 (schemesCurvesDef_316 T h.valid hinv A) (schemesCurvesDef_316 T h.valid hinv A).length le_rfl
  have h_step_hyp_25746 : SchemesCurvesNs346.idealAbsDef_30 (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.idealDef_108 T h.valid) (schemesCurvesDef_316 T h.valid hinv A).length
      = SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid) :=
    (SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_104 _ _).symm
  have h_step_hyp_33966 : SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
      (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)) :=
    schemes_curves_prop_of_ideal_scheme_lem_132
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      h_finite_hyp_50 h_finite_hyp_50 rfl rfl h_step_hyp_25746 rfl h_eq_hyp_1304
  obtain ⟨_, hV2, hP2, _, _, _⟩ := schemes_curves_prop_lem_784 h_eq_hyp_2502 hinv P hmono A B hspec T h
  have hV' : (schemesCurvesDef_804 T h.valid hinv A hft).CoreArithmeticModelNs := hV2
  have hP' : P (schemesCurvesDef_804 T h.valid hinv A hft).dim := hP2
  have h_finite_hyp_58 : LocallyOfFiniteType (schemesCurvesDef_804 T h.valid hinv A hft).schemesCurvesDef_52 := by
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142]; exact hft
  have h_step_hyp_22638 : CharZero (schemesCurvesDef_804 T h.valid hinv A hft).base := hV'.charZero
  have h_mem_hyp_3058 : (schemesCurvesDef_804 T h.valid hinv A hft).IsSchemesCurvesIffPred20 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_58 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116 h_step_hyp_57186 h_mem_hyp_3486
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hV'
  have h_step_hyp_40508 : (schemesCurvesDef_804 T h.valid hinv A hft).IsSchemesCurvesPropPred64 h_finite_hyp_58 :=
    SchemesCurvesNs182.schemes_curves_prop_of_ideal_lem_244 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116 h_step_hyp_57186 h_mem_hyp_3486
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hV'
  have supp_coeff_le_of_mvpoly_poly_lem_80 : (schemesCurvesDef_804 T h.valid hinv A hft).boundary
      = SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)
        :: List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
            ((schemesCurvesDef_316 T h.valid hinv A).boundary
              (schemesCurvesDef_316 T h.valid hinv A).length) :=
    SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4 _ _ _ _ _
  have h_lt_hyp_2288 : 0 < (schemesCurvesDef_804 T h.valid hinv A hft).boundary.length := by
    rw [supp_coeff_le_of_mvpoly_poly_lem_80]; simp
  obtain ⟨D, b, h_step_hyp_14184, hD0, h_step_hyp_3686, h_step_hyp_51748, h_step_hyp_42920, h_step_hyp_31374, h_step_hyp_39156⟩ :=
    (hspec 0).shape (schemesCurvesDef_804 T h.valid hinv A hft) hV' hP' h_mem_hyp_3058 h_step_hyp_40508 h_lt_hyp_2288
  have h_eq_hyp_9392 : SchemesCurvesNs936.IsSchemesCurvesLePred40 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
      = (schemesCurvesDef_804 T h.valid hinv A hft).mult :=
    (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106 _ _ _ _ _).symm
  have h_eq_hyp_1596 : ((schemesCurvesDef_316 T h.valid hinv A).proj
      (schemesCurvesDef_316 T h.valid hinv A).length ≫
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      = (schemesCurvesDef_804 T h.valid hinv A hft).schemesCurvesDef_52 :=
    (SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142 _ _ _ _ _).symm
  have htm : SchemesCurvesNs936.IsSchemesCurvesLePred40 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult = 1 := by
    rw [hS1]; exact SchemesCurvesNs936.ideal_scheme_eq_lem_50
  have h_eq_hyp_2328 : (schemesCurvesDef_804 T h.valid hinv A hft).mult = 1 := h_eq_hyp_9392.symm.trans htm
  have h_step_hyp_8200 : (schemesCurvesDef_804 T h.valid hinv A hft).ideal
      = SchemesCurvesNs182.idealDef_224 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft :=
    SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396 _ _ hft _ _
  have h_step_hyp_23896 : SchemesCurvesNs182.idealDef_224 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
      = SchemesCurvesNs936.idealIdealSchemeDef_16 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base
        ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult :=
    SchemesCurvesNs182.schemes_curves_eq_lem_3034 _ _ hft
  have h_step_hyp_20596 : (schemesCurvesDef_804 T h.valid hinv A hft).ideal
      = (schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length :=
    (h_step_hyp_8200.trans h_step_hyp_23896).trans
      (schemes_curves_eq_of_ideal_scheme_lem_720
        ((schemesCurvesDef_316 T h.valid hinv A).proj
          (schemesCurvesDef_316 T h.valid hinv A).length ≫
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
        h_finite_hyp_50
        ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult hS1)
  have h_step_hyp_11360 : ∀ x : ↥(schemesCurvesDef_804 T h.valid hinv A hft).scheme,
      idealIdealDef_62 (schemesCurvesDef_804 T h.valid hinv A hft).ideal x
        ≤ (((schemesCurvesDef_804 T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 _).1 h_mem_hyp_3058
  have h_step_hyp_30152 : ∀ x : ↥((schemesCurvesDef_316 T h.valid hinv A).obj
      (schemesCurvesDef_316 T h.valid hinv A).length),
      idealIdealDef_62 ((schemesCurvesDef_316 T h.valid hinv A).ideal
        (schemesCurvesDef_316 T h.valid hinv A).length) x
        ≤ (((SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult : ℕ) : ℕ∞) :=
    SchemesCurvesNs182.schemes_curves_le_lem_168 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116 h_mem_hyp_3486
      (schemesCurvesDef_316 T h.valid hinv A)
  have key := schemes_curves_prop_of_ideal_scheme_lem_130 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base
    ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
    ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult h_step_hyp_57186 h_step_hyp_30152
    (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.idealDef_108 T h.valid)) h_step_hyp_33966
  have h_step_hyp_61124 : SchemesCurvesNs646 (schemesCurvesDef_804 T h.valid hinv A hft).base
      (schemesCurvesDef_804 T h.valid hinv A hft).schemesCurvesDef_52
      (schemesCurvesDef_804 T h.valid hinv A hft).ideal
      (schemesCurvesDef_804 T h.valid hinv A hft).mult
      (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)) :=
    schemes_curves_prop_of_ideal_scheme_lem_132
      ((schemesCurvesDef_316 T h.valid hinv A).proj (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      (schemesCurvesDef_804 T h.valid hinv A hft).schemesCurvesDef_52 h_finite_hyp_50 h_finite_hyp_58 h_eq_hyp_1596
      (h_step_hyp_8200.trans h_step_hyp_23896).symm rfl h_eq_hyp_9392 key
  have h_step_hyp_50522 : ∀ t, t ≤ (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((SchemesCurvesNs430.schemesCurvesDef_538
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).obj t) := fun t ht =>
    schemes_curves_prop_of_ideal_lem_208 h_eq_hyp_2502 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid) h_mem_hyp_4116
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length hV'
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) t ht
  have polynomial_rings_eq_lem_496 : (schemesCurvesDef_804 T h.valid hinv A hft).boundary.get ⟨0, h_lt_hyp_2288⟩
      = SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid) :=
    schemes_curves_eq_lem_3442 _ _ _ supp_coeff_le_of_mvpoly_poly_lem_80 h_lt_hyp_2288
  have hi' : i ≤ (SchemesCurvesDataNs.schemes_curves_prop_lem_1118
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))).length := by
    rw [SchemesCurvesDataNs.schemes_curves_eq_lem_2732]
    exact le_of_lt hi
  have hK0 : D 0 = (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
      (SchemesCurvesNs504.idealDef_108 T h.valid)).comap
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).isoZero.hom) polynomial_rings_eq_lem_496)
  have h_lt_hyp_90 : ∀ t < (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).length,
      D (t + 1) = idealIdealSchemeDef_4 ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).schemesCurvesDef_78 t)
          ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).schemesCurvesDef_78 t) := by
    intro t h_le_hyp_1820
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, matrix_linear_exists_lem_1318⟩ := hbc
      subst matrix_linear_exists_lem_1318
      exact Or.inr (h_step_hyp_51748 hbt).2.2
    · exact Or.inl (h_step_hyp_42920 t h_le_hyp_1820 hbc)
  have h_step_hyp_54662 : (↑((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).IsAbsEqPred4 i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := schemes_curves_prop_of_ideal_lem_156 h_eq_hyp_2502 (schemesCurvesDef_804 T h.valid hinv A hft) hV'
      h_step_hyp_11360 h_eq_hyp_2328
      (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)) h_step_hyp_61124
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))) i hi'
      (schemes_curves_finite_lem_52 h_eq_hyp_2502 (schemesCurvesDef_804 T h.valid hinv A hft) hV'
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))) i hi')
      (schemes_curves_prop_lem_1256 h_eq_hyp_2502 (schemesCurvesDef_804 T h.valid hinv A hft) hV'
        (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))) i hi')
      h_step_hyp_22638 hx
    exact SchemesCurvesNs430.supp_subset_of_ideal_scheme_lem_22
      (SchemesCurvesDataNs.schemes_curves_prop_lem_1118 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))).toSchemesCurvesNs430
      h_step_hyp_50522
      (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)) D hK0 h_lt_hyp_90 i hi' h1
  have h_eq_hyp_5294 : (SchemesCurvesNs430.schemesCurvesDef_538
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_8
      ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult i
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i :=
    schemes_curves_eq_of_ideal_scheme_lem_836 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft))
      ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult h_step_hyp_20596.symm (hS1.trans h_eq_hyp_2328.symm) i (le_of_lt hi)
  have h_step_hyp_2896 : (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).idealAbsDef_8
      ((schemesCurvesDef_316 T h.valid hinv A).ideal (schemesCurvesDef_316 T h.valid hinv A).length)
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult i
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i := h_eq_hyp_5294
  have h_step_hyp_33818 : (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).ideal i
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i :=
    (SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_564
      (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) i (le_of_lt hi)).symm.trans h_step_hyp_2896
  have coreArithmeticDef_2274 : ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i).ideal
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i :=
    (SchemesCurvesDataNs.schemes_curves_eq_lem_1936
      (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) i).trans h_step_hyp_33818
  have h_step_hyp_6360 : (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).center i
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).center i :=
    SchemesCurvesNs430.schemes_curves_eq_lem_3862 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174 i
  have hce : ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i).center
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).center i :=
    (SchemesCurvesDataNs.schemes_curves_eq_lem_4070
      (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) i).trans h_step_hyp_6360
  have h_step_hyp_32142 : (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).proj i
      = (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).schemesCurvesDef_52 i :=
    SchemesCurvesNs430.abs_eq_lem_490 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174 i
  have h_step_hyp_21394 : ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i).schemesCurvesDef_52
      = SchemesCurvesNs590.schemesCurvesDef_454 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) i :=
    ((SchemesCurvesDataNs.schemes_curves_eq_lem_3980
      (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) i).trans
      (congrArg (fun f => f ≫ ((schemesCurvesDef_316 T h.valid hinv A).proj
        (schemesCurvesDef_316 T h.valid hinv A).length ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)) h_step_hyp_32142)).trans
      ((congrArg (fun g => (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).schemesCurvesDef_52 i ≫ g)
            h_eq_hyp_1596).trans
        (SchemesCurvesNs590.schemes_curves_eq_lem_2644 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) i).symm)
  have h_log_hyp_526 : (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).boundary i
      = (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
          (schemesCurvesDef_804 T h.valid hinv A hft).boundary i :=
    (SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_818 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have h_step_hyp_33904 : (SchemesCurvesNs430.schemesCurvesDef_538
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
        (schemesCurvesDef_804 T h.valid hinv A hft).boundary i
      = (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
          (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
            (SchemesCurvesNs504.idealDef_108 T h.valid)
            :: List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
              ((schemesCurvesDef_316 T h.valid hinv A).boundary
                (schemesCurvesDef_316 T h.valid hinv A).length)) i :=
    congrArg (fun E => (SchemesCurvesNs430.schemesCurvesDef_538
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24 E i) supp_coeff_le_of_mvpoly_poly_lem_80
  have h_step_hyp_16700 : (SchemesCurvesNs430.schemesCurvesDef_538
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
        (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)
          :: List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
            ((schemesCurvesDef_316 T h.valid hinv A).boundary
              (schemesCurvesDef_316 T h.valid hinv A).length)) i
      = (SchemesCurvesNs430.schemesCurvesDef_538
          (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i
          (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
            (SchemesCurvesNs504.idealDef_108 T h.valid))
        :: (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
            (List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
              ((schemesCurvesDef_316 T h.valid hinv A).boundary
                (schemesCurvesDef_316 T h.valid hinv A).length)) i :=
    SchemesCurvesNs430.schemes_curves_prop_of_ideal_scheme_lem_432 _ _ _ i
  have h_step_hyp_60760 : (SchemesCurvesNs430.schemesCurvesDef_538
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24
        (List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
          ((schemesCurvesDef_316 T h.valid hinv A).boundary
            (schemesCurvesDef_316 T h.valid hinv A).length)) i
      = List.map ((SchemesCurvesNs430.schemesCurvesDef_538
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i)
          (List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
            ((schemesCurvesDef_316 T h.valid hinv A).boundary
              (schemesCurvesDef_316 T h.valid hinv A).length))
        ++ (SchemesCurvesNs430.schemesCurvesDef_538
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24 [] i :=
    SchemesCurvesNs430.ideal_eq_of_scheme_lem_108 _ _ i
  have h_step_hyp_53368 : (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).boundary i
      = (SchemesCurvesNs430.schemesCurvesDef_538
          (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i
          (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
            (SchemesCurvesNs504.idealDef_108 T h.valid))
        :: (List.map ((SchemesCurvesNs430.schemesCurvesDef_538
              (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i)
            (List.drop (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
              ((schemesCurvesDef_316 T h.valid hinv A).boundary
                (schemesCurvesDef_316 T h.valid hinv A).length))
          ++ (SchemesCurvesNs430.schemesCurvesDef_538
              (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24 [] i) :=
    (h_log_hyp_526.trans h_step_hyp_33904).trans (h_step_hyp_16700.trans (congrArg (fun l =>
      (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i
        (SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)) :: l) h_step_hyp_60760))
  have hRb : (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
      (schemesCurvesDef_316 T h.valid hinv A) hft
      [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
        (SchemesCurvesNs504.idealDef_108 T h.valid)]
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).boundary i
      = List.map ((SchemesCurvesNs430.schemesCurvesDef_538
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).convex_measure_le_lem_14 i)
          ((schemesCurvesDef_316 T h.valid hinv A).boundary
            (schemesCurvesDef_316 T h.valid hinv A).length)
        ++ (SchemesCurvesNs430.schemesCurvesDef_538
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174).idealAbsDef_24 [] i :=
    (SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_738
      (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
        (schemesCurvesDef_316 T h.valid hinv A) hft
        [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
          (SchemesCurvesNs504.idealDef_108 T h.valid)]
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782) i (le_of_lt hi)).symm.trans
      (SchemesCurvesNs430.ideal_eq_of_scheme_lem_108
        (SchemesCurvesNs430.schemesCurvesDef_538 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).toSchemesCurvesNs174)
        ((schemesCurvesDef_316 T h.valid hinv A).boundary
          (schemesCurvesDef_316 T h.valid hinv A).length) i)
  have h_step_hyp_60400 : SchemesCurvesNs590.schemesCurvesDef_342
      (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) 0 i
      ⊆ ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
          (schemesCurvesDef_316 T h.valid hinv A) hft
          [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
            (SchemesCurvesNs504.idealDef_108 T h.valid)]
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
          (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i).IsSuppAbsIffPred := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (SchemesCurvesNs590.supp_ne_lem
        (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := schemes_curves_mem_lem_364 _ _ _ h_step_hyp_53368 idx hidx
    have h_mem_hyp_668 : ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).boundary i).get idx
        ∈ (idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
            (schemesCurvesDef_316 T h.valid hinv A) hft
            [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
              (SchemesCurvesNs504.idealDef_108 T h.valid)]
            (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
            (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact schemes_curves_mem_of_ideal_supp_lem_14 _ i _ h_mem_hyp_668 x hxs
  have h_eq_hyp_1326 : SchemesCurvesNs130 ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).IsAbsEqPred4 i)
      (SchemesCurvesNs590.schemesCurvesDef_454 (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) i)
      ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).ideal i) 1
      ((idealDef_96 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid)
          (schemesCurvesDef_316 T h.valid hinv A) hft
          [SchemesCurvesNs346.idealIdealDef_58 (schemesCurvesDef_316 T h.valid hinv A)
            (SchemesCurvesNs504.idealDef_108 T h.valid)]
          (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).boundary.length
          (A 0 (schemesCurvesDef_804 T h.valid hinv A hft)) artin_galois_eq_lem_782).log_exp_le_of_norm_lem_12 i).IsSuppAbsIffPred
      ((A 0 (schemesCurvesDef_804 T h.valid hinv A hft)).center i) := by
    refine schemes_curves_prop_of_ideal_supp_lem_12 (hopen (schemesCurvesDef_804 T h.valid hinv A hft).base) _ _ _ _ (D i)
      (h_step_hyp_14184 i (le_of_lt hi)) h_step_hyp_54662 (h_step_hyp_3686 i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, matrix_linear_eq_zero_lem_1390⟩ := hbc
      subst matrix_linear_eq_zero_lem_1390
      exact (h_step_hyp_51748 hbt).2.1
    · right
      obtain ⟨J, h_step_hyp_29040, h_eq_hyp_502, h_mem_hyp_1720⟩ := h_step_hyp_39156 i hi hbc
      refine ⟨J, h_step_hyp_29040, ?_, ?_⟩
      · intro x hxm
        exact h_eq_hyp_502 x (fun hc => hxm (h_step_hyp_60400 hc))
      · exact schemes_curves_prop_of_ideal_scheme_lem_288 (Set.preimage_mono h_step_hyp_60400)
          (schemes_curves_prop_of_ideal_scheme_lem_216 h_eq_hyp_2328 h_mem_hyp_1720)
  exact schemes_curves_prop_of_ideal_scheme_lem_262 h_step_hyp_21394.symm coreArithmeticDef_2274.symm hce.symm h_eq_hyp_1326

theorem schemes_curves_prop_lem_504 (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hopen : ∀ (k : Type u) [Field k], IdealSchemeIdealStruct k)
    (hinv : IdealSchemeStruct56.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → SchemesCurvesNs54.{u})
    (B : SchemesCurvesNs54.{u}) (hspec : ∀ j : ℕ, SchemesCurvesNs880 P j (A j) B)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) (h_step_hyp_6248 : T.mult = 1) (t : ℕ)
    (ht : t <
      (SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).length) :
    SchemesCurvesNs130
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.IsAbsEqPred4 t)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
          (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.schemesCurvesDef_52 t ≫
        (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.ideal t) 1
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.IsSuppIffPred t)
      ((SchemesCurvesNs504.schemesCurvesDef_376 T h.valid hinv
        (SchemesCurvesNs308.IsSchemesCurvesLePred2 A T)).schemesCurvesDef_138.center t) :=
  schemes_curves_prop_lem_290 h_eq_hyp_2502 hinv P hmono A B hspec T h
    (schemes_curves_prop_lem_1608 h_eq_hyp_2502 hopen hinv P hmono A B hspec T h h_step_hyp_6248) h_step_hyp_6248 t ht

end SchemesCurvesNs246

end SchemesCurvesNs936

end
