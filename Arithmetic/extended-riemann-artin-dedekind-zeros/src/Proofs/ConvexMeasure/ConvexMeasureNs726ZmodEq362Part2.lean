module
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart47
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart46
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticEqPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

section CombinatoricsGraphNs822
omit [CharP K p] [IsAlgClosed K]
theorem zmod_eq_lem_362 : linear_recurrence_le_lem (K := K) p (0 : ZMod p) = (0 : K) :=
  congrArg _ (map_zero _)
theorem zmod_eq_lem_840 : linear_recurrence_le_lem (K := K) p (1 : ZMod p) = (1 : K) :=
  congrArg _ (map_one _)
theorem core_arithmetic_eq_lem_6088 : linear_recurrence_le_lem (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
def convexMeasureDef_14 : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}

theorem card_zmod_eq_lem_24 : (convexMeasureDef_14 p).card = 3 := by
  simp [convexMeasureDef_14]

open Classical in
theorem convex_measure_eq_lem_7656 : (convexMeasureDef_14 p).map (linear_recurrence_le_lem (K := K) p) =
    {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} := by
  simp [convexMeasureDef_14, zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]
end CombinatoricsGraphNs822

theorem convex_measure_eq_lem_588 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) :
    ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      (∀ i : ℤ, S.toCoreArithmeticNs506.suppSumProdDef i = (L (0 : K)).step (i / p ^ j)) ∧
      (∀ i : ℤ, (S.toCoreArithmeticNs506.suppSumProdDef i).matrixLinearDef_58 (S.u 1) = (L (1 : K)).step (i / p ^ j)) ∧
      ∀ i : ℤ, S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 i = (L OnePoint.infty).step (-(i / p ^ j)) := by
  have a₀ := zmod_eq_lem_362 (K := K) p ▸ ha (0 : ZMod p)
  have a₁ := zmod_eq_lem_840 (K := K) p ▸ ha (1 : ZMod p)
  have h_eq_hyp_7248 := zmod_eq_lem_362 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (0 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have o₁ := zmod_eq_lem_840 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (1 : ZMod p) OnePoint.infty (OnePoint.coe_ne_infty _)
  have h_zmod_eq_hyp_4 := zmod_eq_lem_362 (K := K) p ▸ zmod_eq_lem_840 (K := K) p ▸ hL.matrix_linear_eq_lem_3368 (1 : ZMod p) (0 : ZMod p) (by simp)
  obtain ⟨G, ge, lt, artin_galois_exists_of_submodule_lem⟩ := convex_measure_eq_lem_7204 h_eq_hyp_7248
    (one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j))
  simp only [mul_one_div] at ge lt
  have schemes_curves_lt_lem_130 := fun i : ℤ => lt i (a₀ _)
  let P : ℤ → M.Sub Unit := fun i => (L (1 : K)).step (i / p ^ j)
  have anti : Antitone P := (L (1 : K)).anti.comp_monotone fun _ _ h => by gcongr
  have k := hL.convex_measure_eq_lem_1400 p ha j G fun i => ⟨ge i, schemes_curves_lt_lem_130 i⟩
  obtain ⟨k₁, k₂⟩ := convex_measure_le_lem_2534 G P anti fun n i => by
    simpa [P, sub_div] using k n (i / p ^ j)
  obtain ⟨S, h_step_hyp_57512, hu, hst⟩ := convex_measure_eq_lem_5654 G P anti (fun i => by rw [schemes_curves_lt_lem_130]; exact o₁.convex_measure_prop_lem_14 (a₁ _))
    (fun i => by rw [ge, Int.cast_neg, neg_div]; exact h_zmod_eq_hyp_4.convex_measure_prop_lem_14 (a₁ _)) k₁ k₂
  obtain ⟨S', rfl⟩ := S.convex_measure_le_lem_848
  subst h_step_hyp_57512
  refine ⟨S', fun y hy a => hst _ (fun i => artin_galois_exists_of_submodule_lem _ (hy.2.1 a) i) (fun i => ?_) (fun i => ?_), ge, hu, schemes_curves_lt_lem_130⟩
  · rw [schemes_curves_lt_lem_130]
    exact (o₁.convex_measure_iff_lem_22 _).1 (hy.2.2 a) _ (a₁ _)
  · rw [ge, Int.cast_neg, neg_div]
    exact (h_zmod_eq_hyp_4.convex_measure_iff_lem_22 _).1 (hy.1 a).symm _ (a₁ _)

theorem convex_measure_le_lem_358 {L : Type*} [CoreArithmeticExtendNs4 L] {x w : FilteredRingGrading L} {Q : ℝ≥0} (hQ : 0 < Q)
    (h : ∀ a, w.step a = x.step ((⌈a - 1 / 2⌉ : ℤ) / Q)) : dist (Q⁻¹ • w) x ≤ 1 / 2 * √(mass_2 L) / Q := by
  have hQ' : (0 : ℝ) < Q := hQ
  have step : ∀ a, (Q⁻¹ • w).step a = x.step ((⌈a * Q - 1 / 2⌉ : ℤ) / Q) := fun a => by
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero hQ.ne'), h, NNReal.coe_inv, div_inv_eq_mul]
  have e : ∀ a : ℝ, (a - 1 / (2 * Q)) * Q = a * Q - 1 / 2 := fun a => by field_simp
  refine (FilteredRingGrading.convex_measure_le_lem_1622 (δ := 1 / (2 * Q)) (by positivity) (fun a => ?_) (fun a => ?_)).trans_eq (by ring)
  all_goals simp only [step, FilteredRingGrading.convex_measure_eq_zero_lem_412]
  · refine x.anti ((le_div_iff₀ hQ').2 ?_)
    linarith [e a, Int.le_ceil (a * Q - 1 / 2)]
  · refine x.anti ((div_le_iff₀ hQ').2 ?_)
    linarith [e a, Int.ceil_lt_add_one ((a - 1 / (2 * Q)) * Q - 1 / 2)]

omit [IsAlgClosed K] in
theorem zmod_eq_lem_644 (S : CoreArithmeticNs3906 M) (a : ℝ) : S.CoreArithmeticNs50 ((0 : CoreArithmeticNs2402 M).step a) := by
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs <;> simp [CoreArithmeticNs3906.CoreArithmeticNs50, Stab, CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906]

theorem convex_measure_eq_of_zmod_lem_354 (S : ConvexMeasureNs906 M) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p ((convexMeasureDef_14 p).map (linear_recurrence_le_lem p)) S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) = S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) := by
  have h := S.convex_measure_eq_of_prime_lem_8 p (convexMeasureDef_14 p) (fun _ => 0) (fun _ _ a => zmod_eq_lem_644 S.toCoreArithmeticNs3906 a) (fun _ => 1) (fun _ => 1)
    (fun _ _ => rfl) s
  obtain ⟨d, φ⟩ := card_lt_lem_54 (convexMeasureDef_14 p) 1 (by norm_num [card_zmod_eq_lem_24]) le_rfl
  have d₁ : zmodZmodDef_106 (convexMeasureDef_14 p) (fun _ => (1 : ℝ≥0)) = 1 := by norm_num [card_zmod_eq_lem_24] at d; exact d
  rw [d₁, show zmodZmodDef_230 (convexMeasureDef_14 p) (fun _ => (1 : ℝ≥0)) = id from
    φ (by rw [show zmodZmodDef_264 (convexMeasureDef_14 p) 1 = 1 from d₁]; exact one_pos)] at h
  simpa only [one_smul, convex_measure_eq_lem_2852, sum_eq_zero_lem_204, id_eq] using h

theorem convex_measure_eq_of_zmod_lem_504 (S : ConvexMeasureNs906 M) (j : ℕ) (s : OnePoint (ZMod p)) :
    convexMeasureDef_844 p ((convexMeasureDef_14 p).map (linear_recurrence_le_lem p)) (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (linear_recurrence_le_lem p s) =
      ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s) := by
  have hq : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h := convex_measure_eq_of_zmod_lem_584 p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (linear_recurrence_le_lem p s) (convexMeasureDef_14 p) j
  simp only [smul_inv_smul₀ hq, (convex_measure_prop_of_zmod_lem_98 p j s).1, convex_measure_eq_of_zmod_lem_354] at h
  rw [h, inv_smul_smul₀ hq]

theorem convex_measure_le_lem_848 {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (ha : IsConvexMeasureEqZeroPred12 p L) (j : ℕ) :
    ∃ S : ConvexMeasureNs906 M, (∀ y, IsConvexMeasureEqPred28 L y → ∀ a, S.CoreArithmeticNs50 (y.step a)) ∧
      ∀ s, dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s)) ≤ 3 / 2 * √M.mass_2 / p ^ j := by
  obtain ⟨S, schemes_curves_eq_lem_248, ge, u, lt⟩ := convex_measure_eq_lem_588 p hL ha j
  refine ⟨S, schemes_curves_eq_lem_248, fun s => ?_⟩
  have flag : ∀ x w : CoreArithmeticNs2402 M, (∀ a, w.step a = x.step (⌈a - 1 / 2⌉ / p ^ j)) →
      dist (((p : ℝ≥0) ^ j)⁻¹ • w) x ≤ 1 / 2 * √M.mass_2 / p ^ j := fun x w hw => by
    have := convex_measure_le_lem_358 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) fun a => by simpa using hw a
    rwa [show mass_2 (AbelianHeightsNs22 M) = M.mass_2 from ConvexMeasureNs826.sum_mem_lem_2074, NNReal.coe_pow, NNReal.coe_natCast] at this
  have node : ∀ v ∈ (convexMeasureDef_14 p).map (linear_recurrence_le_lem (K := K) p),
      dist (((p : ℝ≥0) ^ j)⁻¹ • S.mvpoly_poly_weighted_homog_le_lem_2 v) (L v) ≤ 1 / 2 * √M.mass_2 / p ^ j := fun v core_arithmetic_eq_lem_15176 => by
    simp only [convex_measure_eq_lem_7656, Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;> refine flag _ _ fun a => ?_
    · rw [S.convex_measure_eq_lem_1784]; exact ge _
    · rw [S.convex_measure_eq_lem_6986, u]
    · rw [S.convex_measure_eq_lem_4658]
      show S.toCoreArithmeticNs506.core_arithmetic_le_lem_36 (-⌈a - 1 / 2⌉) = _
      rw [lt, Int.cast_neg, neg_div, neg_neg]
  have e₂ := hL.injDef_56 s
  rw [← convex_measure_eq_lem_7656 (K := K) p] at e₂
  rw [← convex_measure_eq_of_zmod_lem_504, ← e₂]
  refine (sum_eq_zero_lem_60 p _ _ _ _).trans ((Finset.sum_le_card_nsmul _ _ _ node).trans_eq ?_)
  rw [Finset.card_map, card_zmod_eq_lem_24, nsmul_eq_mul]
  push_cast
  ring
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs726
