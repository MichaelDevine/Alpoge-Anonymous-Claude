module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs34
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M}

structure TensorRestricts (X P₀ : ConvexMeasureNs34 a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → ConvexMeasureNs34 a
  Q : ℝ → ConvexMeasureNs34 a
  val_fld_2848 : ConvexMeasureNs92 P₀ X
  base : ∀ t ∈ D, ConvexMeasureNs92 (E t) X
  prop_fld_1556 : ∀ t ∈ D, ConvexMeasureNs92 (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, ConvexMeasureNs92 (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  matrix_linear_eq_zero_lem_1342 : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → convex_measure_eq_lem_828 (E s) (E t) = convex_measure_eq_lem_828 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → convex_measure_eq_lem_828 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, ConvexMeasureNs1172 P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace TensorRestricts
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : ConvexMeasureNs34 a} {lo : ℝ} {D : Set ℝ} (R : TensorRestricts X P₀ lo D)

theorem convex_measure_le_lem_2894 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    convex_measure_eq_lem_828 (R.E s) (R.E s) ≤ convex_measure_eq_lem_828 (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have h_prod_eq_hyp_8 : ConvexMeasureNs92 W (R.E t) := hW.convex_measure_eq_lem_5748 hc (matrix_linear_eq_lem_12230 _)
  linarith [hW.convex_measure_eq_lem_828 hc h_prod_eq_hyp_8, h_prod_eq_hyp_8.convex_measure_le_lem_910, R.matrix_linear_eq_zero_lem_1342 s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_exists_lem_510 {t} (ht : t ∈ D) {W} (h₀ : ConvexMeasureNs92 P₀ W) (h : ConvexMeasureNs92 (R.E t) W) :
    ConvexMeasureNs92 (R.Q t) W :=
  (R.sum t ht).convex_measure_eq_lem_100 h₀ (convex_measure_eq_lem_7078 h _)
theorem diff_eventually_of_finrank_inj_lem {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, MatrixLinearNs2860 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, ConvexMeasureNs92 (R.E (u k)) W) → ConvexMeasureNs92 Y W := by
  have hu : CauchySeq fun k => convex_measure_eq_lem_828 (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.convex_measure_le_lem_2894 (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact convex_measure_le_lem_1754 _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (convex_measure_eq_lem_828 (R.E (u m)) (R.E (u m))) (convex_measure_eq_lem_828 (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [convex_measure_eq_lem_7076, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.matrix_linear_eq_zero_lem_1342 _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [convex_measure_eq_lem_6982 (R.E (u m)) (R.E (u n)), R.matrix_linear_eq_zero_lem_1342 _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := tendsto_eq_lem_416 _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem cont_eq_lem_310 (hD : Dense D) : ∃ R' : TensorRestricts X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => convex_measure_eq_lem_828 (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ h_eq_hyp_4036 h_abs_lt_hyp_28 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' h_exp_le_hyp_114 hc using fun t => R.diff_eventually_of_finrank_inj_lem (hσ t).antitone fun k => (h_eq_hyp_4036 t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (h_abs_lt_hyp_28 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → convex_measure_eq_lem_828 (E' t) (E' t) ≤ convex_measure_eq_lem_828 (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (h_exp_le_hyp_114 t).convex_measure_le_lem_4158 ((ev t s h).mono fun k hk => R.convex_measure_le_lem_2894 (h_eq_hyp_4036 t k).2 hs hk.le)
  have hmono : Monotone fun t => convex_measure_eq_lem_828 (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (h_exp_le_hyp_114 t').convex_measure_le_lem_4158 (Eventually.of_forall fun k =>
      hK t _ (h_eq_hyp_4036 t' k).2 (h.trans_lt (h_eq_hyp_4036 t' k).1))
  have IsSumEqPred54 : ∀ t W, (∀ s ∈ D, ConvexMeasureNs92 (R.E s) W) → ConvexMeasureNs92 (E' t) W := fun t W h =>
    hc t W fun k => h _ (h_eq_hyp_4036 t k).2
  have cont_deriv_norm_eq_lem_4 : ∀ t t' m n, ConvexMeasureNs92 (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (h_eq_hyp_4036 t m).2 _ (h_eq_hyp_4036 t' n).2
  have tensorLiouvilleDef_126 : ∀ s t, s < t → convex_measure_eq_lem_828 (E' s) (E' t) = convex_measure_eq_lem_828 (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → convex_measure_eq_lem_828 (E' t) (R.E r) = convex_measure_eq_lem_828 (R.E r) (R.E r) := fun r hr log_height_finrank_eq_zero_of_mvpoly_poly_lem =>
      tendsto_nhds_unique ((h_exp_le_hyp_114 t).convex_measure_eq_lem_828 _) (tendsto_const_nhds.congr fun k =>
        (R.matrix_linear_eq_zero_lem_1342 r hr _ (h_eq_hyp_4036 t k).2 (log_height_finrank_eq_zero_of_mvpoly_poly_lem.trans (h_eq_hyp_4036 t k).1).le).symm.trans (convex_measure_eq_lem_6982 _ _))
    exact tendsto_nhds_unique ((h_exp_le_hyp_114 s).convex_measure_eq_lem_828 (E' t)) ((h_exp_le_hyp_114 s).convex_measure_le_lem_4158.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (h_eq_hyp_4036 s k).2 hk).symm.trans (convex_measure_eq_lem_6982 _ _)))
  have h_step_hyp_36862 : ∀ s ∈ D, ConvexMeasureNs92 (R.Q s) X := fun s hs => R.convex_measure_exists_lem_510 hs R.val_fld_2848 (R.base s hs)
  have h_step_hyp_58558 : ∀ t m n, ConvexMeasureNs92 (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.convex_measure_exists_lem_510 (h_eq_hyp_4036 t m).2 (R.convex_measure_exists_lem_510 (h_eq_hyp_4036 t n).2 (matrix_linear_eq_lem_12230 P₀) (R.prop_fld_1556 _ (h_eq_hyp_4036 t n).2)).symm
      (R.convex_measure_exists_lem_510 (h_eq_hyp_4036 t n).2 (R.prop_fld_1556 _ (h_eq_hyp_4036 t m).2).symm (cont_deriv_norm_eq_lem_4 t t n m)).symm
  have mvpoly_poly_eq_lem_1628 : ∀ t, ConvexMeasureNs92 P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    convex_measure_eq_lem_284 (IsSumEqPred54 t P₀ R.prop_fld_1556).symm _
  have hQ : ∀ t, MatrixLinearNs2860 (fun k => R.Q (σ t k)) (P₀.box _ (mvpoly_poly_eq_lem_1628 t)) := fun t =>
    convex_measure_prop_lem_902 (fun k => R.sum _ (h_eq_hyp_4036 t k).2) (convex_measure_eq_lem_3594 _) (tendsto_eq_lem_6 P₀)
      (convex_measure_eq_of_tendsto_lem_12 tendsto_const_nhds (h_exp_le_hyp_114 t))
  refine ⟨⟨E', fun t => P₀.box _ (mvpoly_poly_eq_lem_1628 t), R.val_fld_2848, fun t _ => IsSumEqPred54 t X R.base,
    fun t _ => IsSumEqPred54 t P₀ R.prop_fld_1556, fun s _ t _ => IsSumEqPred54 s _ fun r hr =>
      (IsSumEqPred54 t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (tensorLiouvilleDef_126 s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => convex_measure_eq_lem_3594 _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.core_arithmetic_eq_lem_114 _
    exact convex_measure_prop_lem_326 ((ev s t h).mono fun k hk =>
      R.mono _ (h_eq_hyp_4036 s k).2 _ (h_eq_hyp_4036 t k).2 (hk.trans (h_eq_hyp_4036 t k).1).le)
      (cont_deriv_norm_eq_lem_4 s s) (cont_deriv_norm_eq_lem_4 s t) (cont_deriv_norm_eq_lem_4 t t) (h_exp_le_hyp_114 s) (h_exp_le_hyp_114 t)
  · exact tendsto_nhds_unique (h_exp_le_hyp_114 t).convex_measure_le_lem_4158 (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (h_eq_hyp_4036 t k).2 hk).symm))
  · have e := fun k => R.top _ (h_eq_hyp_4036 t k).2 (h.trans (h_eq_hyp_4036 t k).1.le)
    exact ⟨tendsto_nhds_unique (h_exp_le_hyp_114 t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (h_exp_le_hyp_114 t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact convex_measure_prop_lem_326 (Eventually.of_forall fun k => R.lower _ (h_eq_hyp_4036 t k).2)
      (fun _ _ => (matrix_linear_eq_lem_12230 X).smul _ _)
      (fun _ n => convex_measure_eq_lem_7078 (h_step_hyp_36862 _ (h_eq_hyp_4036 t n).2).symm _) (h_step_hyp_58558 t)
      (convex_measure_eq_of_tendsto_lem_12 ((continuous_real_toNNReal.tendsto _).comp ((h_abs_lt_hyp_28 t).min tendsto_const_nhds))
        (tendsto_eq_lem_6 X)) (hQ t)
  · exact convex_measure_prop_lem_326 (Eventually.of_forall fun k => R.upper _ (h_eq_hyp_4036 t k).2 (h.trans (h_eq_hyp_4036 t k).1.le))
      (h_step_hyp_58558 t) (fun m _ => convex_measure_eq_lem_284 (h_step_hyp_36862 _ (h_eq_hyp_4036 t m).2) _)
      (fun _ _ => (matrix_linear_eq_lem_12230 X).smul _ _) (hQ t)
      (convex_measure_eq_of_tendsto_lem_12 ((continuous_real_toNNReal.tendsto _).comp ((h_abs_lt_hyp_28 t).const_mul _)) (tendsto_eq_lem_6 X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((h_exp_le_hyp_114 t).convex_measure_le_lem_4158.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (h_eq_hyp_4036 t k).1)] with t' ht'
  exact (hK t' _ (h_eq_hyp_4036 t k).2 ht').trans_lt hk
end TensorRestricts

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
