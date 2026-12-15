module

public import Proofs.ConvexMeasure.ConvexMeasureNs1426ConvexMeasureEq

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
theorem convex_measure_le_lem_2894 {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) : convex_measure_eq_lem_828 (R.E s) (R.E s) ≤ convex_measure_eq_lem_828 (R.E t) (R.E t) := by
  have h₁ := (R.mono s hs t ht h).convex_measure_le_lem_352 (R.compat s hs t ht) (matrix_linear_eq_lem_12230 _)
  rwa [R.matrix_linear_eq_zero_lem_1342 s hs t ht h] at h₁
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem convex_measure_exists_lem_510 {t} (ht : t ∈ D) {W} (h₀ : ConvexMeasureNs92 P₀ W) (h : ConvexMeasureNs92 (R.E t) W) : ConvexMeasureNs92 (R.Q t) W :=
  (R.sum t ht).convex_measure_eq_lem_100 h₀ (convex_measure_eq_lem_7078 h _)

theorem diff_eventually_of_finrank_inj_lem {u : ℕ → ℝ} (hu : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, MatrixLinearNs2860 (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, ConvexMeasureNs92 (R.E (u k)) W) → ConvexMeasureNs92 Y W := by
  let G : ℕ → ℝ := fun k => convex_measure_eq_lem_828 (R.E (u k)) (R.E (u k))
  have hG : Antitone G := fun i j h => R.convex_measure_le_lem_2894 (hD j) (hD i) (hu h)
  have hlim := tendsto_atTop_ciInf hG ⟨0, by rintro _ ⟨k, rfl⟩; exact convex_measure_le_lem_1754 _⟩
  have h_step_hyp_43414 : CauchySeq fun k => (R.E (u k)).f 0 := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (ε ^ 2) (by positivity)
    refine ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h₁ := (abs_lt.1 (hN k hk)).1
    rw [convex_measure_eq_lem_7076, R.matrix_linear_eq_zero_lem_1342 _ (hD k) _ (hD N) (hu hk)]
    simp only [G] at h₁
    linarith
  obtain ⟨Y, h₁, h₂, h₃⟩ := tendsto_eq_lem_416 _ (fun m k => R.compat _ (hD m) _ (hD k)) h_step_hyp_43414
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem cont_eq_lem_310 (hD : Dense D) : ∃ R' : TensorRestricts X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => convex_measure_eq_lem_828 (R'.E t) (R'.E t)) (Ici t) t := by
  choose u hu h_coeff_hyp_80 hut using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E hE h_closed_hyp_24 using fun t => R.diff_eventually_of_finrank_inj_lem (hu t).antitone fun k => (h_coeff_hyp_80 t k).2
  have uD : ∀ t k, u t k ∈ D := fun t k => (h_coeff_hyp_80 t k).2
  have complexAnalyticDef_140 : ∀ t k, t < u t k := fun t k => (h_coeff_hyp_80 t k).1
  have ev : ∀ {t d}, t < d → ∀ᶠ k in atTop, u t k < d := fun {t d} h => (hut t).eventually (gt_mem_nhds h)
  have cont_deriv_norm_eq_lem_4 : ∀ t, ∀ d ∈ D, ConvexMeasureNs92 (E t) (R.E d) := fun t d hd => h_closed_hyp_24 t _ fun k => R.compat _ (uD t k) d hd
  have IsSumEqPred54 : ∀ s t, ConvexMeasureNs92 (E s) (E t) := fun s t => h_closed_hyp_24 s _ fun k => (cont_deriv_norm_eq_lem_4 t _ (uD s k)).symm
  have c₀ : ∀ t, ConvexMeasureNs92 (E t) P₀ := fun t => h_closed_hyp_24 t _ fun k => R.prop_fld_1556 _ (uD t k)
  have matrix_linear_eq_lem_2250 : ∀ t m k, ConvexMeasureNs92 (R.E (u t m)) (R.E (u t k)) := fun t m k => R.compat _ (uD t m) _ (uD t k)
  have le₁ : ∀ t, ∀ d ∈ D, t < d → Le (E t) (R.E d) := fun t d hd h =>
    convex_measure_prop_lem_326 ((ev h).mono fun k hk => R.mono _ (uD t k) d hd hk.le) (matrix_linear_eq_lem_2250 t)
      (fun m _ => R.compat _ (uD t m) d hd) (fun _ _ => matrix_linear_eq_lem_12230 _) (hE t) (tendsto_eq_lem_6 _)
  have le₂ : ∀ t, ∀ d ∈ D, d ≤ t → Le (R.E d) (E t) := fun t d hd h =>
    convex_measure_prop_lem_326 (.of_forall fun k => R.mono d hd _ (uD t k) (h.trans (complexAnalyticDef_140 t k).le)) (fun _ _ => matrix_linear_eq_lem_12230 _)
      (fun _ k => R.compat d hd _ (uD t k)) (matrix_linear_eq_lem_2250 t) (tendsto_eq_lem_6 _) (hE t)
  have h_lt_hyp_1220 : ∀ t, ∀ d ∈ D, t < d → convex_measure_eq_lem_828 (E t) (R.E d) = convex_measure_eq_lem_828 (E t) (E t) := fun t d hd h =>
    tendsto_nhds_unique ((hE t).convex_measure_eq_lem_828 _) ((hE t).convex_measure_le_lem_4158.congr'
      ((ev h).mono fun k hk => (R.matrix_linear_eq_zero_lem_1342 _ (uD t k) d hd hk.le).symm))
  have sq₁ : ∀ t, ∀ d ∈ D, t < d → convex_measure_eq_lem_828 (E t) (E t) ≤ convex_measure_eq_lem_828 (R.E d) (R.E d) := fun t d hd h =>
    le_of_tendsto (hE t).convex_measure_le_lem_4158 ((ev h).mono fun k hk => R.convex_measure_le_lem_2894 (uD t k) hd hk.le)
  have hs : ∀ t, ConvexMeasureNs92 P₀ (((p : ℝ≥0) - 1) • E t) := fun t => convex_measure_eq_lem_284 (c₀ t).symm _
  have hQ : ∀ t, MatrixLinearNs2860 (fun k => R.Q (u t k)) (P₀.box _ (hs t)) := fun t =>
    convex_measure_prop_lem_902 (fun k => R.sum _ (uD t k)) (convex_measure_eq_lem_3594 _) (tendsto_eq_lem_6 _) (convex_measure_eq_of_tendsto_lem_12 tendsto_const_nhds (hE t))
  have h_step_hyp_36862 : ∀ t k, ConvexMeasureNs92 (R.Q (u t k)) X := fun t k => R.convex_measure_exists_lem_510 (uD t k) R.val_fld_2848 (R.base _ (uD t k))
  have h_step_hyp_58558 : ∀ t m k, ConvexMeasureNs92 (R.Q (u t m)) (R.Q (u t k)) := fun t m k =>
    R.convex_measure_exists_lem_510 (uD t m) (R.convex_measure_exists_lem_510 (uD t k) (matrix_linear_eq_lem_12230 _) (R.prop_fld_1556 _ (uD t k))).symm
      (R.convex_measure_exists_lem_510 (uD t k) (R.prop_fld_1556 _ (uD t m)).symm (matrix_linear_eq_lem_2250 t k m)).symm
  let R' : TensorRestricts X P₀ lo univ :=
    { E := E
      Q := fun t => P₀.box _ (hs t)
      val_fld_2848 := R.val_fld_2848
      base := fun t _ => h_closed_hyp_24 t _ fun k => R.base _ (uD t k)
      prop_fld_1556 := fun t _ => c₀ t
      compat := fun s _ t _ => IsSumEqPred54 s t
      mono := fun s _ t _ h => by
        rcases h.eq_or_lt with rfl | h
        · exact Le.core_arithmetic_eq_lem_114 _
        · obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
          exact (le₁ s d hd h₁).trans (le₂ t d hd h₂.le) (IsSumEqPred54 s t)
      matrix_linear_eq_zero_lem_1342 := fun s _ t _ h => by
        have := (hE t).convex_measure_eq_lem_828 (E s)
        simp only [convex_measure_eq_lem_6982 _ (E s), h_lt_hyp_1220 s _ (uD t _) (h.trans_lt (complexAnalyticDef_140 t _))] at this
        exact (tendsto_nhds_unique tendsto_const_nhds this).symm
      bot := fun t _ h => by
        obtain ⟨d, hd, h₁, h₂⟩ := hD.exists_between h
        exact le_antisymm ((sq₁ t d hd h₁).trans (R.bot d hd h₂).le) (convex_measure_le_lem_1754 _)
      top := fun t _ h => by
        have h₁ := fun k => R.top _ (uD t k) (h.trans (complexAnalyticDef_140 t k).le)
        obtain ⟨hf, hh⟩ := hE t
        simp only [(h₁ _).1] at hf
        simp only [(h₁ _).2] at hh
        exact ⟨(tendsto_nhds_unique tendsto_const_nhds hf).symm, (tendsto_nhds_unique tendsto_const_nhds hh).symm⟩
      sum := fun t _ => convex_measure_eq_lem_3594 _
      lower := fun t _ =>
        convex_measure_prop_lem_326 (.of_forall fun k => R.lower _ (uD t k)) (fun _ _ => (matrix_linear_eq_lem_12230 X).smul _ _)
          (fun _ k => convex_measure_eq_lem_7078 (h_step_hyp_36862 t k).symm _) (h_step_hyp_58558 t)
          (convex_measure_eq_of_tendsto_lem_12 ((continuous_real_toNNReal.tendsto _).comp ((hut t).min tendsto_const_nhds)) (tendsto_eq_lem_6 X)) (hQ t)
      upper := fun t _ h =>
        convex_measure_prop_lem_326 (.of_forall fun k => R.upper _ (uD t k) (h.trans (complexAnalyticDef_140 t k).le)) (h_step_hyp_58558 t)
          (fun m _ => convex_measure_eq_lem_284 (h_step_hyp_36862 t m) _) (fun _ _ => (matrix_linear_eq_lem_12230 X).smul _ _) (hQ t)
          (convex_measure_eq_of_tendsto_lem_12 ((continuous_real_toNNReal.tendsto _).comp ((hut t).const_mul _)) (tendsto_eq_lem_6 X)) }
  refine ⟨R', fun t => tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using hc.trans_le (R'.convex_measure_le_lem_2894 trivial trivial hs)
  · obtain ⟨k, hk⟩ := ((hE t).convex_measure_le_lem_4158.eventually (gt_mem_nhds hc)).exists
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (complexAnalyticDef_140 t k))] with s hs using (sq₁ s _ (uD t k) hs).trans_lt hk
end TensorRestricts

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1426
