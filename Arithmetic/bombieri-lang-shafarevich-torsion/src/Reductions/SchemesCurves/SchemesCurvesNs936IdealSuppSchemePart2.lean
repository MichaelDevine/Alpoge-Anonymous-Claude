import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ClosedSchemeStruct14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart40
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart8
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

private theorem ideal_supp_prop_of_scheme_lem {A C : Scheme.{u}} (h : A ⟶ C) (x : ↥A) :
    x ∉ ((⊤ : C.IdealSheafData).comap h).support := by
  rw [Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.support_top]
  intro hx
  have hx' : x ∈ ((⊥ : TopologicalSpace.Closeds ↥A) : Set ↥A) := hx
  simp at hx'

theorem schemes_curves_ne_of_scheme_lem_8 {X : Scheme.{u}} (s : SchemesCurvesNs174 X)
    (h : SchemesCurvesNs566 (𝟙 X) s s) :
    ∀ i : ℕ, i < s.length → s.center i ≠ ⊤ := by
  obtain ⟨r, _e, _hlt, hmono, htop, hsupp, -⟩ := h
  have h_step_hyp_24726 : ∀ i : ℕ, i ≤ s.length → i ≤ r i := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 : r n < r (n + 1) := hmono n (n + 1) hn (Nat.lt_succ_self n)
      have h2 : n ≤ r n := ih (Nat.le_of_succ_le hn)
      omega
  have h_step_hyp_21942 : ∀ d i : ℕ, i + d = s.length → r i + d ≤ s.length := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hii : i = s.length := by omega
      subst hii
      rw [htop]
      omega
    | succ m ih =>
      intro i hi
      have hi1 : (i + 1) + m = s.length := by omega
      have h2 := ih (i + 1) hi1
      have h3 : r i < r (i + 1) := hmono i (i + 1) (by omega) (Nat.lt_succ_self i)
      omega
  have h_step_hyp_51030 : ∀ i : ℕ, i ≤ s.length → r i = i := by
    intro i hi
    have h1 := h_step_hyp_24726 i hi
    have h2 := h_step_hyp_21942 (s.length - i) i (by omega)
    omega
  intro i hi hc
  obtain ⟨x, hx⟩ := (hsupp i hi).mpr ⟨i, hi, h_step_hyp_51030 i hi.le⟩
  rw [hc] at hx
  exact ideal_supp_prop_of_scheme_lem _ x hx

theorem SchemesCurvesNs402.schemes_curves_ne_of_scheme_lem_2 (B : SchemesCurvesNs402.{u}) (hB : SchemeStruct90 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    ∀ i : ℕ, i < (B k Y p).length → (B k Y p).center i ≠ ⊤ :=
  schemes_curves_ne_of_scheme_lem_8 (B k Y p) (hB k Y Y p p (𝟙 Y) (Category.id_comp p))

theorem schemes_curves_eq_lem_2850 (B : SchemesCurvesNs402.{u}) : IsSchemeEqPred2 B := by
  intro h_step_hyp_40996 hfe F hF k _ _ X f _ _ _ K _ _ _ _
  obtain ⟨W, c, g, h_step_hyp_50912, h_step_hyp_22992, h_step_hyp_16708, h_step_hyp_10340, h_step_hyp_32082, h_step_hyp_49214, h_step_hyp_51510, h_step_hyp_5068, h_step_hyp_48612, h_step_hyp_61242, h_eq_hyp_5016,
    h_step_hyp_18060, h_step_hyp_22322, h_step_hyp_61970⟩ := surj_scheme_exists_lem X f K
  have := h_step_hyp_50912
  have := h_step_hyp_22992
  have := h_step_hyp_16708
  have := h_step_hyp_10340
  have := h_step_hyp_32082
  have := h_step_hyp_49214
  have := h_step_hyp_51510
  have := h_step_hyp_5068
  have := h_step_hyp_48612
  have := h_step_hyp_61242
  have := h_eq_hyp_5016
  have := h_step_hyp_18060
  have h0 : SchemesCurvesNs138 (schemeDef_130 f K)
      ((F k X f).schemeDef_66 (schemeDef_130 f K)) (F k X f) :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have hw : SchemesCurvesNs138 g
      (((F k X f).schemeDef_66 (schemeDef_130 f K)).schemeDef_66 g)
      ((F k X f).schemeDef_66 (schemeDef_130 f K)) :=
    schemes_curves_prop_of_scheme_lem_712 _ _
  have hcomp := hw.comp h0
  rw [h_step_hyp_61970] at hcomp
  have h_step_hyp_30354 : SchemesCurvesNs138 c (B k W (c ≫ f)) (F k X f) :=
    hF k X f W (c ≫ f) c rfl AlgebraicGeometry.Surjective.surj
  have cardSumDef_10 : SchemesCurvesNs138 (schemeDef_130 (c ≫ f) K)
      (B K (injDef (c ≫ f) K) (schemeDef_236 (c ≫ f) K)) (B k W (c ≫ f)) :=
    hfe k W (c ≫ f) K
  have h_eq_hyp_6350 := hcomp.convex_measure_mem_lem_14 (cardSumDef_10.comp h_step_hyp_30354)
  have h_eq_hyp_8340 := SchemesCurvesNs402.schemes_curves_ne_of_scheme_lem_2 B h_step_hyp_40996 K (injDef (c ≫ f) K)
      (schemeDef_236 (c ≫ f) K)
  have h_zmod_eq_hyp_14 := (SchemesCurvesNs174.SchemesCurvesNs26.schemesCurvesDef_272 h_eq_hyp_6350).trans (SchemesCurvesNs174.schemes_curves_prop_of_scheme_lem_20 _ h_eq_hyp_8340)
  have h₂ : SchemesCurvesNs138 g (B K (injDef (c ≫ f) K) (schemeDef_236 (c ≫ f) K))
      (F K (injDef f K) (schemeDef_236 f K)) :=
    hF K (injDef f K) (schemeDef_236 f K) (injDef (c ≫ f) K)
      (schemeDef_236 (c ≫ f) K) g h_step_hyp_22322 AlgebraicGeometry.Surjective.surj
  have hdesc := SchemesCurvesNs138.core_arithmetic_prop_lem_28 hw.schemesCurvesDef_272 h₂ h_zmod_eq_hyp_14
  exact h0.schemes_curves_prop_of_scheme_lem_422.core_arithmetic_prop_lem_14 hdesc

end SchemesCurvesNs936

end
