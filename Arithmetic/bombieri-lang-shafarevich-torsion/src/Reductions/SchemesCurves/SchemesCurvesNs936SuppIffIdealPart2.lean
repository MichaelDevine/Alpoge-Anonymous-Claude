import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem supp_iff_of_ideal_scheme_lem_28 {A : Scheme.{u}} (I : A.IdealSheafData) :
    (∃ x, x ∈ I.support) ↔ I ≠ ⊤ := by
  constructor
  · rintro ⟨x, hx⟩ rfl
    rw [Scheme.IdealSheafData.support_top] at hx
    exact hx
  · intro coeff_ne_zero_of_val_lem
    by_contra hc
    push Not at hc
    exact coeff_ne_zero_of_val_lem ((Scheme.IdealSheafData.support_eq_bot_iff I).mp
      (SetLike.ext fun x => iff_of_false (hc x) (fun hmem => hmem)))

private theorem schemes_curves_iff_of_ideal_scheme_lem_20 {A B : Scheme.{u}} (e : A ≅ B) (J : B.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro matrix_eq_zero_lem_168
    have h1 : (J.comap e.hom).comap e.inv = J := by
      rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← h1, matrix_eq_zero_lem_168]
    simp
  · rintro rfl
    simp

namespace SchemesCurvesNs174

variable {X : Scheme.{u}}

theorem schemes_curves_eq_lem_1998 (s : SchemesCurvesNs174 X) (j : ℕ) :
    s.schemesCurvesDef_272.schemesCurvesDef_52 j = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 j) := by
  have h0 : s.schemesCurvesDef_272.isoZero.hom = s.schemesCurvesDef_52 (s.schemesCurvesDef_652 0) := s.schemes_curves_eq_lem_644
  rw [schemes_curves_eq_lem_2214, schemes_curves_eq_lem_2172, h0]
  exact s.schemes_curves_eq_lem_1100 (s.mono_le_lem_74 (Nat.zero_le j))

theorem schemes_curves_exists_lem_96 (s : SchemesCurvesNs174 X) {i : ℕ} (hi : i < s.length)
    (h : s.center i ≠ ⊤) :
    ∃ j, j < s.IsSchemesCurvesLePred46 ∧ s.schemesCurvesDef_652 j = i := by
  have hex : ∃ n, i < s.schemesCurvesDef_652 n :=
    ⟨s.IsSchemesCurvesLePred46, by rw [s.schemes_curves_eq_lem_1168]; exact hi⟩
  obtain ⟨n, hn1, hn2, hn3⟩ :
      ∃ n, i < s.schemesCurvesDef_652 n ∧ (∀ m, m < n → ¬ (i < s.schemesCurvesDef_652 m)) ∧ n ≤ s.IsSchemesCurvesLePred46 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_le (by rw [s.schemes_curves_eq_lem_1168]; exact hi)⟩
  cases n with
  | zero => exact absurd (s.schemes_curves_eq_lem_1376 hn1) h
  | succ m =>
      have hmi : s.schemesCurvesDef_652 m ≤ i := not_lt.mp (hn2 m (Nat.lt_succ_self m))
      refine ⟨m, by omega, ?_⟩
      rcases eq_or_lt_of_le hmi with heq | hlt
      · exact heq
      · exact absurd (s.schemes_curves_eq_lem_1884 hlt hn1) h

end SchemesCurvesNs174

namespace SchemesCurvesNs138

theorem schemes_curves_prop_of_scheme_lem_422 {X' X : Scheme.{u}} {φ : X' ⟶ X}
    {t : SchemesCurvesNs174 X'} {s : SchemesCurvesNs174 X}
    (h : SchemesCurvesNs138 φ t s) :
    SchemesCurvesNs566 φ t.schemesCurvesDef_272 s := by
  obtain ⟨hlen, σ, witt_subspace_eq_zero_lem_174, core_arithmetic_exists_lem_630, prop_fld_860⟩ := h
  have h_step_hyp_54338 : ∀ (i : ℕ) (hi : i ≤ t.length),
      IsPullback (σ i hi) (t.schemesCurvesDef_52 i) (s.schemesCurvesDef_52 i) φ :=
    schemes_curves_le_of_scheme_lem_22 φ t s t.length σ witt_subspace_eq_zero_lem_174 core_arithmetic_exists_lem_630
  have h_step_hyp_13290 : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ t.length),
      IsPullback (σ b hb) (t.ideal_prime_eq_zero_lem hab) (s.ideal_prime_eq_zero_lem hab) (σ a (hab.trans hb)) :=
    schemes_curves_le_of_scheme_lem_84 t s t.length σ core_arithmetic_exists_lem_630
  obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ :
      ∃ e : ∀ i : ℕ, i ≤ t.schemesCurvesDef_272.length →
          (t.schemesCurvesDef_272.IsAbsEqPred4 i ≅ Limits.pullback φ (s.schemesCurvesDef_52 (t.schemesCurvesDef_652 i))),
        (∀ (i : ℕ) (hi : i ≤ t.schemesCurvesDef_272.length),
            (e i hi).hom ≫ Limits.pullback.fst φ (s.schemesCurvesDef_52 (t.schemesCurvesDef_652 i))
              = t.schemesCurvesDef_52 (t.schemesCurvesDef_652 i)) ∧
        (∀ (i : ℕ) (hi : i ≤ t.schemesCurvesDef_272.length),
            (e i hi).hom ≫ Limits.pullback.snd φ (s.schemesCurvesDef_52 (t.schemesCurvesDef_652 i))
              = σ (t.schemesCurvesDef_652 i)
                  (t.schemes_curves_le_lem_28 (show i ≤ t.IsSchemesCurvesLePred46 from hi))) := by
    refine ⟨fun i hi => ((h_step_hyp_54338 (t.schemesCurvesDef_652 i)
        (t.schemes_curves_le_lem_28 (show i ≤ t.IsSchemesCurvesLePred46 from hi))).flip).isoPullback, ?_, ?_⟩
    · intro i hi
      exact ((h_step_hyp_54338 (t.schemesCurvesDef_652 i)
        (t.schemes_curves_le_lem_28 (show i ≤ t.IsSchemesCurvesLePred46 from hi))).flip).isoPullback_hom_fst
    · intro i hi
      exact ((h_step_hyp_54338 (t.schemesCurvesDef_652 i)
        (t.schemes_curves_le_lem_28 (show i ≤ t.IsSchemesCurvesLePred46 from hi))).flip).isoPullback_hom_snd
  refine ⟨t.schemesCurvesDef_652, e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := t.schemes_curves_lt_lem_88 hi
    omega
  · intro i j _ hij
    exact t.mono_eq_lem_38 hij
  · exact t.schemes_curves_eq_lem_1168.trans hlen
  · intro i hi
    have hi' : i < t.length := by omega
    have hcomap : ((s.center i).comap (Limits.pullback.snd φ (s.schemesCurvesDef_52 i))).comap
        (((h_step_hyp_54338 i hi'.le).flip).isoPullback.hom) = t.center i := by
      rw [← Scheme.IdealSheafData.comap_comp,
        ((h_step_hyp_54338 i hi'.le).flip).isoPullback_hom_snd]
      exact (prop_fld_860 i hi').symm
    rw [supp_iff_of_ideal_scheme_lem_28]
    constructor
    · intro coeff_ne_zero_of_val_lem
      refine t.schemes_curves_exists_lem_96 hi' ?_
      intro htop
      exact coeff_ne_zero_of_val_lem ((schemes_curves_iff_of_ideal_scheme_lem_20 _ _).mp (hcomap.trans htop))
    · rintro ⟨j, hj, rfl⟩
      intro htop
      refine t.schemes_curves_ne_lem hj ?_
      rw [← hcomap, htop]
      simp
  · intro i hi
    rw [he1 i hi, t.schemes_curves_eq_lem_1998]
  · intro i hi hr
    have matrix_linear_eq_lem_7622 : t.schemesCurvesDef_652 (i + 1) ≤ t.length :=
      t.schemes_curves_le_lem_28 (show i + 1 ≤ t.IsSchemesCurvesLePred46 from hi)
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, he1, s.schemes_curves_eq_of_scheme_lem_6, he1, t.schemes_curves_eq_lem_1712 i]
      exact t.schemes_curves_eq_lem_1100 (t.mono_le_lem_74 (Nat.le_succ i))
    · rw [Category.assoc, Category.assoc, matrix_linear_eq_lem_6442, s.schemes_curves_eq_of_scheme_lem_4, ← Category.assoc, matrix_linear_eq_lem_6442,
        t.schemes_curves_eq_lem_1712 i]
      exact (h_step_hyp_13290 (t.schemesCurvesDef_652 i) (t.schemesCurvesDef_652 (i + 1))
        (t.mono_le_lem_74 (Nat.le_succ i)) matrix_linear_eq_lem_7622).w.symm
  · intro i hi
    rw [matrix_linear_eq_lem_6442 i hi.le]
    exact prop_fld_860 (t.schemesCurvesDef_652 i) (t.schemes_curves_lt_lem_88 hi)

end SchemesCurvesNs138

end SchemesCurvesNs936
