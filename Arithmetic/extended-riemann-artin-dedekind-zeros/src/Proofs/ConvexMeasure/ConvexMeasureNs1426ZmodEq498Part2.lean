module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426TensorRestrictsPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem zmod_eq_lem_498 {X Y Y' Z : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (h' : ConvexMeasureNs1172 X Y' Z) : Eqv Y Y' :=
  ⟨h.convex_measure_eq_lem_10.1.trans h'.convex_measure_eq_lem_10.1.symm, h.convex_measure_eq_lem_10.2.trans h'.convex_measure_eq_lem_10.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
  (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_6208 {P R R' V V' : ConvexMeasureNs34 a} (hP : P.ConvexMeasureNs1760) (hR : R.ConvexMeasureNs1760) (hV : ConvexMeasureNs1172 P V R)
    (hV' : ConvexMeasureNs1172 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : convex_measure_eq_lem_828 V V' = convex_measure_eq_lem_828 V V := by
  obtain ⟨⟨W, hW⟩, ⟨U, hU⟩⟩ := And.intro h h'
  have hVW := convex_measure_prop_lem_282 hV hV' hW
  have det_exists_lem_38 := (convex_measure_eq_lem_2404 hV).symm
  have h_eq_hyp_4268 := hVW.1.symm
  have h_step_hyp_52894 := hW.convex_measure_eq_lem_100 (convex_measure_eq_lem_5288 hV) h_eq_hyp_4268
  have h_eq_hyp_7016 := hU.convex_measure_eq_lem_5748 h_step_hyp_52894 (convex_measure_eq_lem_7078 hV.1 _)
  have e := convex_measure_eq_lem_2292 (p : ℝ≥0) P V
  have r := convex_measure_le_lem_2474 hM hP hR det_exists_lem_38
  rw [convex_measure_eq_lem_6982 P R, hV.convex_measure_eq_lem_828 (matrix_linear_eq_lem_12230 P) hV.1.symm, convex_measure_eq_lem_6982 V P] at r
  push_cast at e
  linarith [hW.convex_measure_eq_lem_828 (convex_measure_eq_lem_5288 hV) h_eq_hyp_4268, hU.convex_measure_eq_lem_828 h_step_hyp_52894 h_eq_hyp_7016, hV.convex_measure_eq_lem_828 hV.1 (matrix_linear_eq_lem_12230 V),
    hV.convex_measure_eq_lem_828 det_exists_lem_38 (convex_measure_eq_lem_5288 hV).symm, hV.convex_measure_eq_lem_828 (matrix_linear_eq_lem_12230 P) hV.1.symm,
    hVW.convex_measure_eq_lem_828 (matrix_linear_eq_lem_12230 V) h_eq_hyp_4268, h_eq_hyp_4268.convex_measure_le_lem_910, h_eq_hyp_7016.convex_measure_le_lem_910,
    convex_measure_eq_lem_6982 P R, convex_measure_eq_lem_6982 V P, convex_measure_eq_lem_6982 V R, convex_measure_eq_lem_6982 V V']

theorem abs_le_lem_580 {X P₀ : ConvexMeasureNs34 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → ConvexMeasureNs34 a) (hP : P₀.ConvexMeasureNs1760)
    (val_fld_2848 : ConvexMeasureNs92 P₀ X) (base : ∀ t ∈ D, ConvexMeasureNs92 (Q t) X)
    (compat : ∀ s ∈ D, ∀ t ∈ D, ConvexMeasureNs92 (Q s) (Q t)) (injDef_56 : ∀ t ∈ D, (Q t).ConvexMeasureNs1760)
    (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (TensorRestricts X P₀ lo D) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  set c : ℝ≥0 := (p : ℝ≥0) - 1 with hc
  have hc₀ : c ≠ 0 := (tsub_pos_of_lt hp).ne'
  have cc : ∀ Y : ConvexMeasureNs34 a, c • c⁻¹ • Y = Y := fun Y => by
    rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_inv_cancel₀ hc₀, ConvexMeasureNs34.convex_measure_eq_lem_98]
  have hex : ∀ t, ∃ Y, t ∈ D → ConvexMeasureNs1172 P₀ Y (Q t) := fun t => by
    by_cases ht : t ∈ D
    · exact (ge t ht).imp fun _ h _ => h
    · exact ⟨P₀, fun h => (ht h).elim⟩
  choose Y hY using hex
  have abelianHeightsDef_244 : ∀ t ∈ D, ∀ W, ConvexMeasureNs92 P₀ W → ConvexMeasureNs92 (Q t) W → ConvexMeasureNs92 (Y t) W :=
    fun t ht _ h₀ h => (hY t ht).convex_measure_eq_lem_5748 h₀ h
  refine ⟨⟨fun t => c⁻¹ • Y t, Q, val_fld_2848,
    fun t ht => convex_measure_eq_lem_7078 (abelianHeightsDef_244 t ht X val_fld_2848 (base t ht)) _,
    fun t ht => convex_measure_eq_lem_7078 (abelianHeightsDef_244 t ht P₀ (matrix_linear_eq_lem_12230 P₀) (ge t ht).convex_measure_eq_lem_100.symm) _,
    fun s hs t ht =>
      (abelianHeightsDef_244 s hs _ (hY t ht).1 (abelianHeightsDef_244 t ht _ (ge s hs).convex_measure_eq_lem_100 (compat t ht s hs)).symm).smul _ _,
    fun s hs t ht hst => ?_, fun s hs t ht hst => ?_, fun t ht hlt => ?_, fun t ht hle => ?_,
    fun t ht => (cc (Y t)).symm ▸ hY t ht, lower, upper⟩⟩
  · obtain ⟨W, hW⟩ := mono s hs t ht hst
    exact Le.smul ⟨W, convex_measure_prop_lem_282 (hY s hs) (hY t ht) hW⟩ _
  · simp only [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060,
      convex_measure_eq_lem_6208 hM hP (injDef_56 s hs) (hY s hs) (hY t ht) (mono s hs t ht hst) (le t ht)]
  · have e := zmod_eq_lem_498 (bot t ht hlt ▸ hY t ht) (convex_measure_le_lem_2764 (matrix_linear_eq_lem_12230 P₀))
    simp [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060, convex_measure_eq_lem_6846 e e]
  · have h₂ : ConvexMeasureNs1172 P₀ (c • P₀) ((p : ℝ≥0) • P₀) := by
      simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98, hc, add_tsub_cancel_of_le hp.le] using convex_measure_eq_lem_674 P₀ 1 c
    have e := convex_measure_eq_lem_2526 (zmod_eq_lem_498 (top t ht hle ▸ hY t ht) h₂) c⁻¹
    rwa [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ hc₀, ConvexMeasureNs34.convex_measure_eq_lem_98] at e

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
