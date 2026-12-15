import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem supp_mem_of_ideal_lem_30 {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData)
    (x : ↥A) : x ∈ (I.comap f).support ↔ f.base x ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

private theorem supp_iff_of_ideal_surj_lem {W V Y T : Scheme.{u}} (u : V ⟶ Y) (c : W ⟶ V)
    [AlgebraicGeometry.Surjective c] (g : T ⟶ Y) (I : T.IdealSheafData) :
    (∃ x, x ∈ (I.comap (Limits.pullback.snd (c ≫ u) g)).support) ↔
      (∃ x, x ∈ (I.comap (Limits.pullback.snd u g)).support) := by
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ :
      ∃ q : Limits.pullback (c ≫ u) g ⟶ Limits.pullback u g,
        q ≫ Limits.pullback.fst u g = Limits.pullback.fst (c ≫ u) g ≫ c ∧
          q ≫ Limits.pullback.snd u g = Limits.pullback.snd (c ≫ u) g :=
    ⟨Limits.pullback.lift (Limits.pullback.fst (c ≫ u) g ≫ c)
        (Limits.pullback.snd (c ≫ u) g)
        (by rw [Category.assoc]; exact Limits.pullback.condition),
      Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _⟩
  have hA : IsPullback (Limits.pullback.fst (c ≫ u) g) q c (Limits.pullback.fst u g) := by
    refine IsPullback.of_bot ?_ polynomial_rings_eq_lem_774.symm (IsPullback.of_hasPullback u g)
    rw [norm_le_lem_540]
    exact IsPullback.of_hasPullback (c ≫ u) g
  have hqs : AlgebraicGeometry.Surjective q := by
    rw [← hA.isoPullback_hom_snd]
    infer_instance
  have hbase : ∀ x : ↥(Limits.pullback (c ≫ u) g),
      (Limits.pullback.snd (c ≫ u) g).base x =
        (Limits.pullback.snd u g).base (q.base x) := by
    intro x
    rw [← norm_le_lem_540]
    simp
  constructor
  · rintro ⟨x, hx⟩
    rw [supp_mem_of_ideal_lem_30] at hx
    refine ⟨q.base x, ?_⟩
    rw [supp_mem_of_ideal_lem_30, ← hbase x]
    exact hx
  · rintro ⟨y, hy⟩
    rw [supp_mem_of_ideal_lem_30] at hy
    obtain ⟨x, hx⟩ := hqs.surj y
    refine ⟨x, ?_⟩
    rw [supp_mem_of_ideal_lem_30, hbase x, hx]
    exact hy

namespace SchemesCurvesNs566

theorem schemes_curves_prop_of_surj_scheme_lem_6 {W V Y : Scheme.{u}} {u : V ⟶ Y} {c : W ⟶ V}
    [AlgebraicGeometry.Surjective c]
    {s : SchemesCurvesNs174 Y} {s' : SchemesCurvesNs174 V} {t : SchemesCurvesNs174 W}
    (h : SchemesCurvesNs566 u s' s) (hc : SchemesCurvesNs138 c t s') :
    SchemesCurvesNs566 (c ≫ u) t s := by
  unfold SchemesCurvesNs936.SchemesCurvesNs566 at h ⊢
  unfold SchemesCurvesNs936.SchemesCurvesNs138 at hc
  obtain ⟨r, e, hr1, norm_le_lem_480, h_le_hyp_5428, h_step_hyp_51420, h_eq_hyp_8572, h_step_hyp_7466, h_step_hyp_2526⟩ := h
  obtain ⟨hlen, σ, witt_subspace_eq_zero_lem_174, core_arithmetic_exists_lem_630, h_exists_hyp_110⟩ := hc
  have hle : ∀ i : ℕ, i ≤ t.length → i ≤ s'.length := by
    intro i hi
    omega
  have hsq : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.schemesCurvesDef_52 i) (s'.schemesCurvesDef_52 i) c :=
    schemes_curves_le_of_scheme_lem_22 c t s' t.length σ witt_subspace_eq_zero_lem_174 core_arithmetic_exists_lem_630
  have h_step_hyp_48722 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (t.schemesCurvesDef_52 i)
        (σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.schemesCurvesDef_52 (r i)))
        (c ≫ u) (s.schemesCurvesDef_52 (r i)) := by
    intro i hi
    have hcomm : s'.schemesCurvesDef_52 i ≫ u =
        ((e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.schemesCurvesDef_52 (r i))) ≫
          s.schemesCurvesDef_52 (r i) := by
      rw [← h_eq_hyp_8572 i (hle i hi), Category.assoc, Category.assoc, Limits.pullback.condition]
    exact (hsq i hi).flip.paste_vert
      (IsPullback.of_iso_pullback ⟨hcomm⟩ (e i (hle i hi)) (h_eq_hyp_8572 i (hle i hi)) rfl)
  have h_step_hyp_25502 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_step_hyp_48722 i hi).isoPullback).hom ≫
          Limits.pullback.fst (c ≫ u) (s.schemesCurvesDef_52 (r i)) = t.schemesCurvesDef_52 i :=
    fun i hi => (h_step_hyp_48722 i hi).isoPullback_hom_fst
  have h_step_hyp_42564 : ∀ (i : ℕ) (hi : i ≤ t.length),
      ((h_step_hyp_48722 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.schemesCurvesDef_52 (r i)) =
        σ i hi ≫ (e i (hle i hi)).hom ≫ Limits.pullback.snd u (s.schemesCurvesDef_52 (r i)) :=
    fun i hi => (h_step_hyp_48722 i hi).isoPullback_hom_snd
  have h_step_hyp_54498 : ∀ (i : ℕ) (hi : i ≤ t.length) {Z : Scheme.{u}} (k : s.IsAbsEqPred4 (r i) ⟶ Z),
      ((h_step_hyp_48722 i hi).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.schemesCurvesDef_52 (r i)) ≫ k =
        σ i hi ≫ (e i (hle i hi)).hom ≫
          Limits.pullback.snd u (s.schemesCurvesDef_52 (r i)) ≫ k := by
    intro i hi Z k
    rw [← Category.assoc, h_step_hyp_42564, Category.assoc, Category.assoc]
  have hc1 : ∀ i < t.length, r i < s.length := by
    intro i hi
    exact hr1 i (by omega)
  have norm_le_lem_26 : ∀ (i j : ℕ), j ≤ t.length → i < j → r i < r j := by
    intro i j hj hij
    exact norm_le_lem_480 i j (by omega) hij
  have hc3 : r t.length = s.length := by
    rw [hlen]
    exact h_le_hyp_5428
  have h_eq_hyp_1426 : ∀ i < s.length,
      (∃ x, x ∈ ((s.center i).comap
        (Limits.pullback.snd (c ≫ u) (s.schemesCurvesDef_52 i))).support) ↔
        ∃ j < t.length, r j = i := by
    intro i hi
    refine (supp_iff_of_ideal_surj_lem u c (s.schemesCurvesDef_52 i) (s.center i)).trans ?_
    refine (h_step_hyp_51420 i hi).trans ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
    · rintro ⟨j, hj, hji⟩
      exact ⟨j, by omega, hji⟩
  have h_step_hyp_53056 : ∀ (i : ℕ) (hi : i < t.length) (h_eq_hyp_2206 : r i ≤ r (i + 1)),
      t.schemesCurvesDef_78 i ≫ ((h_step_hyp_48722 i (Nat.le_of_lt hi)).isoPullback).hom =
        ((h_step_hyp_48722 (i + 1) hi).isoPullback).hom ≫ s.schemeDef_2 (c ≫ u) h_eq_hyp_2206 := by
    intro i hi h_eq_hyp_2206
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_6, h_step_hyp_25502]
      rw [t.schemes_curves_eq_lem_2434]
      exact t.schemes_curves_eq_lem_1100 _
    · simp only [Category.assoc, SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_4, h_step_hyp_42564, h_step_hyp_54498]
      rw [← Category.assoc, ← (core_arithmetic_exists_lem_630 i hi).w, Category.assoc,
        ← Category.assoc (s'.schemesCurvesDef_78 i), h_step_hyp_7466 i (by omega) h_eq_hyp_2206, Category.assoc,
        SchemesCurvesNs174.schemes_curves_eq_of_scheme_lem_4]
  have h_le_hyp_11080 : ∀ (i : ℕ) (hi : i < t.length),
      t.center i = (s.center (r i)).comap
        (((h_step_hyp_48722 i (Nat.le_of_lt hi)).isoPullback).hom ≫
          Limits.pullback.snd (c ≫ u) (s.schemesCurvesDef_52 (r i))) := by
    intro i hi
    rw [h_exists_hyp_110 i hi, h_step_hyp_2526 i (by omega), h_step_hyp_42564,
      ← Scheme.IdealSheafData.comap_comp]
  exact ⟨r, fun i hi => (h_step_hyp_48722 i hi).isoPullback, hc1, norm_le_lem_26, hc3, h_eq_hyp_1426, h_step_hyp_25502, h_step_hyp_53056, h_le_hyp_11080⟩

end SchemesCurvesNs566

end SchemesCurvesNs936
