import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_276 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : AlgebraicGeometry.Flat d) :
    AlgebraicGeometry.Flat a := by
  have := hd
  have : AlgebraicGeometry.Flat (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

private theorem closed_prop_of_scheme_lem_10 {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {c : B ⟶ D} {d : C ⟶ D}
    (sq : IsPullback a b c d) (hd : IsClosedImmersion d) : IsClosedImmersion a := by
  have := hd
  have : IsClosedImmersion (pullback.snd d c) := inferInstance
  rw [← sq.flip.isoPullback_hom_snd]
  infer_instance

theorem schemes_curves_le_of_scheme_lem_68 {S X : Scheme.{u}} (s : SchemesCurvesNs174 S) (t : SchemesCurvesNs174 X)
    (L : ℕ) (j : S ⟶ X) (σ : ∀ i : ℕ, i ≤ L → (s.IsAbsEqPred4 i ⟶ t.IsAbsEqPred4 i))
    (witt_subspace_eq_zero_lem_174 : σ 0 (Nat.zero_le _) ≫ t.isoZero.hom = s.isoZero.hom ≫ j)
    (core_arithmetic_exists_lem_630 : ∀ i : ℕ, ∀ hi : i < L,
      σ (i + 1) hi ≫ t.schemesCurvesDef_78 i = s.schemesCurvesDef_78 i ≫ σ i hi.le) :
    ∀ b : ℕ, ∀ hb : b ≤ L, σ b hb ≫ t.schemesCurvesDef_52 b = s.schemesCurvesDef_52 b ≫ j := by
  intro b
  induction b with
  | zero =>
    intro hb
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_120, SchemesCurvesNs174.schemes_curves_eq_lem_120]
    exact witt_subspace_eq_zero_lem_174
  | succ n ih =>
    intro hb
    have hn : n < L := hb
    have h1 := core_arithmetic_exists_lem_630 n hn
    rw [SchemesCurvesNs174.schemes_curves_eq_lem_3602, SchemesCurvesNs174.schemes_curves_eq_lem_3602, ← Category.assoc, h1,
      Category.assoc, ih hn.le, Category.assoc]

namespace SchemesCurvesNs960

theorem schemes_curves_prop_of_closed_scheme_lem_70 {S X S' X' : Scheme.{u}}
    (j : S ⟶ X) (j' : S' ⟶ X') (g : X' ⟶ X) (p : S' ⟶ S)
    [IsClosedImmersion j] [IsClosedImmersion j'] [AlgebraicGeometry.Flat g]
    (hsq : IsPullback j' p g j)
    (s : SchemesCurvesNs174 S) (t : SchemesCurvesNs174 X) (s' : SchemesCurvesNs174 S') (t' : SchemesCurvesNs174 X')
    (h_step_hyp_18930 : ∀ i : ℕ, i ≤ t.length → IsLocallyNoetherian (t.IsAbsEqPred4 i))
    (h_step_hyp_27148 : ∀ i : ℕ, i ≤ t'.length → IsLocallyNoetherian (t'.IsAbsEqPred4 i))
    (h_step_hyp_31246 : SchemesCurvesNs960 j s t)
    (hs' : SchemesCurvesNs138 p s' s)
    (ht' : SchemesCurvesNs138 g t' t) :
    SchemesCurvesNs960 j' s' t' := by
  obtain ⟨h_eq_hyp_296, σ, h_step_hyp_61682, h_le_hyp_11494, h_step_hyp_4236, h_step_hyp_53492, h_step_hyp_23000⟩ := h_step_hyp_31246
  obtain ⟨h_eq_hyp_3682, τ, h_le_hyp_8702, h_step_hyp_26058, h_step_hyp_43786⟩ := hs'
  obtain ⟨h_step_hyp_36124, ρ, h_lt_hyp_894, h_step_hyp_13786, h_step_hyp_6004⟩ := ht'
  have hA : ∀ i : ℕ, i ≤ s'.length → i ≤ s.length := fun i hi => by omega
  have hB : ∀ i : ℕ, i ≤ s'.length → i ≤ t'.length := fun i hi => by omega
  have ArtinGaloisNs1088 := schemes_curves_le_of_scheme_lem_22 g t' t t'.length ρ h_lt_hyp_894 h_step_hyp_13786
  have Ps := schemes_curves_le_of_scheme_lem_22 p s' s s'.length τ h_le_hyp_8702 h_step_hyp_26058
  have h_log_height_hyp_40 := schemes_curves_le_of_scheme_lem_68 s t s.length j σ h_le_hyp_11494 h_step_hyp_4236
  have h_step_hyp_40462 : ∀ i : ℕ, ∀ hi : i ≤ t'.length, AlgebraicGeometry.Flat (ρ i hi) := fun i hi =>
    schemes_curves_prop_of_scheme_lem_276 (ArtinGaloisNs1088 i hi) inferInstance
  have hw : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      (τ i hi ≫ σ i (hA i hi)) ≫ t.schemesCurvesDef_52 i = (s'.schemesCurvesDef_52 i ≫ j') ≫ g := by
    intro i hi
    rw [Category.assoc, h_log_height_hyp_40 i (hA i hi), ← Category.assoc, (Ps i hi).w, Category.assoc,
      ← hsq.w, Category.assoc]
  obtain ⟨σ', h_le_hyp_6834, h_step_hyp_35264⟩ :
      ∃ σ' : ∀ i : ℕ, i ≤ s'.length → (s'.IsAbsEqPred4 i ⟶ t'.IsAbsEqPred4 i),
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ ρ i (hB i hi) = τ i hi ≫ σ i (hA i hi)) ∧
        (∀ i : ℕ, ∀ hi : i ≤ s'.length,
          σ' i hi ≫ t'.schemesCurvesDef_52 i = s'.schemesCurvesDef_52 i ≫ j') :=
    ⟨fun i hi => (ArtinGaloisNs1088 i (hB i hi)).lift (τ i hi ≫ σ i (hA i hi)) (s'.schemesCurvesDef_52 i ≫ j') (hw i hi),
      fun i hi => (ArtinGaloisNs1088 i (hB i hi)).lift_fst _ _ (hw i hi),
      fun i hi => (ArtinGaloisNs1088 i (hB i hi)).lift_snd _ _ (hw i hi)⟩
  have prop_fld_1534 : ∀ i : ℕ, ∀ hi : i ≤ s'.length,
      IsPullback (σ' i hi) (τ i hi) (ρ i (hB i hi)) (σ i (hA i hi)) := by
    intro i hi
    refine IsPullback.of_right ?_ (h_le_hyp_6834 i hi) (ArtinGaloisNs1088 i (hB i hi)).flip
    rw [h_step_hyp_35264 i hi, h_log_height_hyp_40 i (hA i hi)]
    exact ((Ps i hi).flip).paste_horiz hsq
  have h_abs_hyp_122 : ∀ i : ℕ, ∀ hi : i ≤ s'.length, IsClosedImmersion (σ' i hi) := fun i hi =>
    closed_prop_of_scheme_lem_10 (prop_fld_1534 i hi) (h_step_hyp_61682 i (hA i hi))
  have hzero' : σ' 0 (Nat.zero_le _) ≫ t'.isoZero.hom = s'.isoZero.hom ≫ j' := by
    have h := h_step_hyp_35264 0 (Nat.zero_le _)
    rwa [SchemesCurvesNs174.schemes_curves_eq_lem_120, SchemesCurvesNs174.schemes_curves_eq_lem_120] at h
  have h_eq_hyp_1420 : ∀ i : ℕ, ∀ hi : i < s'.length,
      σ' (i + 1) hi ≫ t'.schemesCurvesDef_78 i = s'.schemesCurvesDef_78 i ≫ σ' i hi.le := by
    intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t'.length := by omega
    have his : i < s.length := by omega
    refine (ArtinGaloisNs1088 i (hB i hi.le)).hom_ext ?_ ?_
    · simp only [Category.assoc]
      rw [← (h_step_hyp_13786 i core_arithmetic_le_of_exp_norm_lem).w, h_le_hyp_6834 i hi.le, ← Category.assoc, h_le_hyp_6834 (i + 1) hi,
        Category.assoc, h_step_hyp_4236 i his, ← Category.assoc, (h_step_hyp_26058 i hi).w, Category.assoc]
    · simp only [Category.assoc]
      rw [← SchemesCurvesNs174.schemes_curves_eq_lem_3602, h_step_hyp_35264 (i + 1) hi, h_step_hyp_35264 i hi.le,
        SchemesCurvesNs174.schemes_curves_eq_lem_3602, Category.assoc]
  have h_step_hyp_59086 : ∀ i : ℕ, ∀ hi : i < s'.length,
      t'.center i = idealSchemeIdealDef_14 (σ' i hi.le) (s'.center i) := by
    intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t'.length := by omega
    have his : i < s.length := by omega
    have := h_step_hyp_61682 i (hA i hi.le)
    have : QuasiCompact (σ i (hA i hi.le)) := inferInstance
    have := h_step_hyp_40462 i (hB i hi.le)
    rw [h_step_hyp_6004 i core_arithmetic_le_of_exp_norm_lem, h_step_hyp_43786 i hi, h_step_hyp_53492 i his, ← schemes_curves_eq_of_ideal_scheme_lem_308, ← schemes_curves_eq_of_ideal_scheme_lem_308]
    exact schemes_curves_eq_of_ideal_scheme_lem_1066 (prop_fld_1534 i hi.le).flip (s.center i)
  have h_step_hyp_48420 : ∀ i : ℕ, ∀ hi : i < s'.length,
      (σ' (i + 1) hi).ker =
        idealIdealSchemeDef_4 (t'.schemesCurvesDef_78 i) (t'.center i) (σ' i hi.le).ker := by
    intro i hi
    have core_arithmetic_le_of_exp_norm_lem : i < t'.length := by omega
    have his : i < s.length := by omega
    have h_lt_hyp_1646 : i < t.length := by omega
    have := h_step_hyp_61682 i (hA i hi.le)
    have := h_step_hyp_61682 (i + 1) (hA (i + 1) hi)
    have := h_abs_hyp_122 i hi.le
    have := h_abs_hyp_122 (i + 1) hi
    have := h_step_hyp_40462 i (hB i hi.le)
    have := h_step_hyp_40462 (i + 1) (hB (i + 1) hi)
    have : IsLocallyNoetherian (t.IsAbsEqPred4 (i + 1)) := h_step_hyp_18930 (i + 1) (by omega)
    have : IsLocallyNoetherian (t'.IsAbsEqPred4 (i + 1)) := h_step_hyp_27148 (i + 1) (by omega)
    rw [schemes_curves_eq_of_scheme_lem_1090 (prop_fld_1534 (i + 1) hi).flip,
      schemes_curves_eq_of_scheme_lem_1090 (prop_fld_1534 i hi.le).flip, h_step_hyp_23000 i his, h_step_hyp_6004 i core_arithmetic_le_of_exp_norm_lem]
    exact schemes_curves_eq_of_ideal_scheme_lem_794 (t.schemesCurvesDef_78 i)
      (ρ i (hB i hi.le)) (t'.schemesCurvesDef_78 i) (ρ (i + 1) (hB (i + 1) hi)) (h_step_hyp_13786 i core_arithmetic_le_of_exp_norm_lem)
      (t.center i) (σ i (hA i hi.le)).ker (t.schemes_curves_prop_lem_1402 i h_lt_hyp_1646)
  have hlen : s'.length = t'.length := by omega
  exact And.intro hlen (Exists.intro σ' ⟨h_abs_hyp_122, hzero', h_eq_hyp_1420, h_step_hyp_59086, h_step_hyp_48420⟩)

end SchemesCurvesNs960

end SchemesCurvesNs936
