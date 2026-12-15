module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426TensorRestricts

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

theorem zmod_eq_lem_498 {X Y Y' Z : ConvexMeasureNs34 a} (h : ConvexMeasureNs1172 X Y Z) (h' : ConvexMeasureNs1172 X Y' Z) : Eqv Y Y' :=
  ⟨h.convex_measure_eq_lem_10.1.trans h'.convex_measure_eq_lem_10.1.symm, h.convex_measure_eq_lem_10.2.trans h'.convex_measure_eq_lem_10.2.symm⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] (hM : M.mass_2 = 1)
include hM
theorem convex_measure_eq_lem_6208 {P R R' V V' : ConvexMeasureNs34 a} (hP : P.ConvexMeasureNs1760) (hR : R.ConvexMeasureNs1760) (hV : ConvexMeasureNs1172 P V R)
    (hV' : ConvexMeasureNs1172 P V' R') (h : Le R R') (h' : Le R' ((p : ℝ≥0) • P)) : convex_measure_eq_lem_828 V V' = convex_measure_eq_lem_828 V V := by
  have det_exists_lem_38 := (convex_measure_eq_lem_2404 hV).symm
  have h_eq_hyp_4948 := convex_measure_eq_lem_5288 hV
  have h_step_hyp_52894 : ConvexMeasureNs92 R' V := (hV.convex_measure_eq_lem_5748 (convex_measure_eq_lem_2404 hV').symm h.convex_measure_eq_lem_100).symm
  have h₁ := h.convex_measure_le_lem_352 h_eq_hyp_4948 h_step_hyp_52894
  have h₂ := h'.convex_measure_le_lem_352 h_step_hyp_52894 (convex_measure_eq_lem_7078 hV.1 _)
  have h₃ := convex_measure_le_lem_2474 hM hP hR det_exists_lem_38
  have h₄ := convex_measure_eq_lem_1900 hV (matrix_linear_eq_lem_12230 P) hV.1.symm
  have h₅ := hV.convex_measure_eq_lem_828 det_exists_lem_38 h_eq_hyp_4948.symm
  have h₆ := hV.convex_measure_eq_lem_828 hV.1 (matrix_linear_eq_lem_12230 V)
  have h₇ := hV'.convex_measure_eq_lem_828 hV.1 (hV'.convex_measure_eq_lem_5748 hV.1 h_step_hyp_52894)
  rw [convex_measure_eq_lem_2292, NNReal.coe_natCast] at h₂
  rw [convex_measure_eq_lem_6982 V R] at h₅
  rw [convex_measure_eq_lem_6982 V V']
  rw [h₅, h₄] at h₃
  linarith

theorem abs_le_lem_580 {X P₀ : ConvexMeasureNs34 a} {lo : ℝ} {D : Set ℝ} (Q : ℝ → ConvexMeasureNs34 a) (hP : P₀.ConvexMeasureNs1760)
    (val_fld_2848 : ConvexMeasureNs92 P₀ X) (base : ∀ t ∈ D, ConvexMeasureNs92 (Q t) X) (compat : ∀ s ∈ D, ∀ t ∈ D, ConvexMeasureNs92 (Q s) (Q t))
    (injDef_56 : ∀ t ∈ D, (Q t).ConvexMeasureNs1760) (ge : ∀ t ∈ D, Le P₀ (Q t)) (le : ∀ t ∈ D, Le (Q t) ((p : ℝ≥0) • P₀))
    (mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (Q s) (Q t)) (bot : ∀ t ∈ D, t < lo → Q t = P₀)
    (top : ∀ t ∈ D, p * lo ≤ t → Q t = (p : ℝ≥0) • P₀)
    (lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t))
    (upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)) : Nonempty (TensorRestricts X P₀ lo D) := by
  have hex : ∀ t, ∃ V, t ∈ D → ConvexMeasureNs1172 P₀ V (Q t) := fun t => by
    by_cases h : t ∈ D
    · exact (ge t h).imp fun V hV _ => hV
    · exact ⟨P₀, fun h' => absurd h' h⟩
  choose V hV using hex
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : (p : ℝ≥0) - 1 ≠ 0 := (tsub_pos_of_lt hp).ne'
  have h_mem_hyp_3530 : ∀ s ∈ D, ∀ t ∈ D, ConvexMeasureNs92 (V s) (Q t) := fun s hs t ht =>
    (hV s hs).convex_measure_eq_lem_5748 (ge t ht).convex_measure_eq_lem_100 (compat s hs t ht)
  exact ⟨{
    E := fun t => ((p : ℝ≥0) - 1)⁻¹ • V t
    Q := Q
    val_fld_2848 := val_fld_2848
    base := fun t ht => convex_measure_eq_lem_7078 ((hV t ht).convex_measure_eq_lem_5748 val_fld_2848 (base t ht)) _
    prop_fld_1556 := fun t ht => convex_measure_eq_lem_7078 (hV t ht).1.symm _
    compat := fun s hs t ht => ((hV t ht).convex_measure_eq_lem_5748 (hV s hs).1 (h_mem_hyp_3530 s hs t ht).symm).symm.smul _ _
    mono := fun s hs t ht h => by
      obtain ⟨W, hW⟩ := mono s hs t ht h
      exact Le.smul ⟨W, convex_measure_prop_lem_282 (hV s hs) (hV t ht) hW⟩ _
    matrix_linear_eq_zero_lem_1342 := fun s hs t ht h => by
      simp only [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060]
      rw [convex_measure_eq_lem_6208 hM hP (injDef_56 s hs) (hV s hs) (hV t ht) (mono s hs t ht h) (le t ht)]
    bot := fun t ht h => by
      have h₁ := zmod_eq_lem_498 (bot t ht h ▸ hV t ht) (convex_measure_le_lem_2764 (matrix_linear_eq_lem_12230 P₀))
      simp [convex_measure_eq_lem_2292, convex_measure_eq_lem_5060, convex_measure_eq_lem_6846 h₁ h₁]
    top := fun t ht h => by
      have h₀ := convex_measure_eq_lem_674 P₀ 1 ((p : ℝ≥0) - 1)
      rw [ConvexMeasureNs34.convex_measure_eq_lem_98, add_tsub_cancel_of_le hp.le] at h₀
      have h₁ := convex_measure_eq_lem_2526 (zmod_eq_lem_498 (top t ht h ▸ hV t ht) h₀) ((p : ℝ≥0) - 1)⁻¹
      rwa [ConvexMeasureNs34.convex_measure_eq_lem_70, inv_mul_cancel₀ hc, ConvexMeasureNs34.convex_measure_eq_lem_98] at h₁
    sum := fun t ht => by
      rw [ConvexMeasureNs34.convex_measure_eq_lem_70, mul_inv_cancel₀ hc, ConvexMeasureNs34.convex_measure_eq_lem_98]
      exact hV t ht
    lower := lower
    upper := upper }⟩

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
