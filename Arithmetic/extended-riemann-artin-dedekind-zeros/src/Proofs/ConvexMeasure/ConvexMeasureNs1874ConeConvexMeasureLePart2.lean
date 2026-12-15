module
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodZmod176Part2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {x y z : X} {n : ℝ}
theorem convex_measure_le_lem_374 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0) : n ≤ tensorLiouvilleDef_126 x (x ⊞₂ y) := by
  have h := convex_measure_le_lem_3684 x x y; rw [convex_measure_eq_zero_lem_266, hx, hxy] at h; linarith
theorem core_arithmetic_le_lem_3554 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0) :
    norm_integral_eq_of_measurable_lem (x ⊞₂ y) ^ 2 = 2 * n := by rw [convex_measure_le_lem_3988, hx, hy, hxy]; ring
theorem convex_measure_eq_lem_2052 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n) (hxy : tensorLiouvilleDef_126 x y = 0)
    (hxz : tensorLiouvilleDef_126 x z = 0) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) = norm_integral_eq_of_measurable_lem (x ⊞₂ z) :=
  (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 <|
    (core_arithmetic_le_lem_3554 hx hy hxy).trans (core_arithmetic_le_lem_3554 hx hz hxz).symm
theorem convex_measure_le_lem_2504 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n)
    (hxy : tensorLiouvilleDef_126 x y = 0) (hxz : tensorLiouvilleDef_126 x z = 0) : tensorLiouvilleDef_126 (x ⊞₂ y) z ≤ n := by
  have h := convex_measure_le_lem_66 z (x ⊞₂ y) x
  rw [dist_comm, convex_measure_le_lem_3588, convex_measure_eq_lem_500 z x, hxz, sub_zero] at h
  rw [convex_measure_eq_lem_500]
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem z - norm_integral_eq_of_measurable_lem y)]
theorem convex_measure_eq_lem_4862 (hx : norm_integral_eq_of_measurable_lem x ^ 2 = n) (hy : norm_integral_eq_of_measurable_lem y ^ 2 = n) (hz : norm_integral_eq_of_measurable_lem z ^ 2 = n)
    (hxy : tensorLiouvilleDef_126 x y = 0) (hxz : tensorLiouvilleDef_126 x z = 0) (h : n ≤ tensorLiouvilleDef_126 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  convex_measure_eq_lem_7478 (convex_measure_eq_lem_2052 hx hy hz hxy hxz).le <| by
    linarith [core_arithmetic_le_lem_3554 hx hz hxz, convex_measure_eq_lem_500 x (x ⊞₂ y), convex_measure_le_lem_374 hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : ConvexMeasureNs826.{0} K}
theorem card_zmod_eq_lem_24 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem log_eventually_lem_42 (z : OnePoint (ZMod p) → M.F) : ∃ h : CurveReduction p M, h.ConvexMeasureNs310 ∧ norm_integral_eq_of_measurable_lem h = zmodDef_400 z ∧
    zmodDef_400 z ^ 2 = ∑ s, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) h - h.matrix_linear_le_lem_12 := by
  have H := convex_measure_eq_lem_3984 p (Finset.univ.map (linear_recurrence_le_lem (K := K) p)) fun v => z (Function.invFun (linear_recurrence_le_lem p) v)
  refine ⟨_, H.fin, (convex_measure_eq_of_zmod_lem_628 z).symm, ?_⟩
  rw [convex_measure_eq_of_zmod_lem_628, ← H.eq, ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map]
  simp only [zmod_mem_lem_34]
theorem sum_le_of_zmod_lem_56 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (zmodDef_400 z ^ 2 - zmodDef_400 z * norm_integral_eq_of_measurable_lem ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := log_eventually_lem_42 (K := K) z
  set V := z a ⊞₂ z b
  have h_abs_hyp_36 : ∀ s, tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ V) h + c * ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) h ≤
      zmodDef_400 z * norm_integral_eq_of_measurable_lem (V ⊞₂ c • z s) := fun s => by
    have h2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 h (linear_recurrence_le_lem p s) 0 V
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, zero_add, convex_measure_eq_lem_2438] at h2
    have h4 := convex_measure_le_lem_3684 (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) V (c • z s)
    rw [convex_measure_eq_lem_500 _ V, convex_measure_eq_lem_500 _ (c • z s), convex_measure_eq_lem_1146] at h4
    have h5 := abs_le_lem_606 (V ⊞₂ c • z s) (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s))
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, hn, convex_measure_eq_lem_500 (V ⊞₂ c • z s)] at h5
    have h3 : ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) V h ≤ tensorLiouvilleDef_126 V (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) := ConvexMeasureNs1422.convex_measure_le_lem_3826 h (linear_recurrence_le_lem p s) V
    linarith [le_abs_self (tensorLiouvilleDef_126 (h.convex_measure_eq_lem_120 (linear_recurrence_le_lem p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (ConvexMeasureNs1422.convex_measure_le_lem_3826 h (linear_recurrence_le_lem p s) (z s)) c.coe_nonneg]
  have htwo := convex_measure_le_lem_668 p ((linear_recurrence_le_lem (K := K) p).injective.ne hab) (z a) (z b) hfin
  have h_subset_hyp_30 : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ h_subset_hyp_30] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem h_subset_hyp_30, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, card_zmod_eq_lem_24, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => h_abs_hyp_36 s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [convex_measure_eq_lem_500] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : zmodDef_400 z ^ 2 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem p s) (z s) h) c.coe_nonneg]
theorem convex_measure_eq_of_zmod_lem_470 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, norm_integral_eq_of_measurable_lem (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → tensorLiouvilleDef_126 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ zmodDef_400 z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (convex_measure_prop_lem_1812 : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := sum_le_of_zmod_lem_56 (K := K) z hab hc
  have hS0 : 0 ≤ zmodDef_400 z := convex_measure_eq_zero_lem_728 _
  have hV := core_arithmetic_le_lem_3554 (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, norm_integral_eq_of_measurable_lem (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * tensorLiouvilleDef_126 V (z t) :=
    fun t => by
    rw [convex_measure_le_lem_3988, hV, convex_measure_eq_lem_6884, mul_pow, hn t, convex_measure_eq_lem_5064, hc]
    ring
  have hle : ∀ t, t ≠ a → norm_integral_eq_of_measurable_lem (V ⊞₂ c • z t) ≤ zmodDef_400 z := fun t core_arithmetic_prop_lem_2528 => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, convex_measure_eq_zero_lem_728 (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (convex_measure_le_lem_2504 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t core_arithmetic_prop_lem_2528.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have sum_le_lem_332 : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ zmodDef_400 z ^ 2 - zmodDef_400 z * norm_integral_eq_of_measurable_lem (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have witt_subspace_eq_zero_lem_174 := (Finset.sum_eq_zero_iff_of_nonneg sum_le_lem_332).1
    (le_antisymm hsum (Finset.sum_nonneg sum_le_lem_332)) s (by simp [convex_measure_prop_lem_1812.symm, hbs.symm])
  rcases hS0.eq_or_lt with h_lt_hyp_746 | h_lt_hyp_2038
  · have hz : ∀ t, z t = 0 := fun t => convex_measure_iff_lem_82.1 <| by
      rw [← h_lt_hyp_746] at hS
      nlinarith [hn t, convex_measure_eq_zero_lem_728 (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ h_lt_hyp_2038.ne'
      (show zmodDef_400 z * norm_integral_eq_of_measurable_lem (V ⊞₂ c • z s) = zmodDef_400 z * zmodDef_400 z by linarith [sq (zmodDef_400 z)])
    have hb := hsq s
    rw [heq] at hb
    refine convex_measure_eq_lem_4862 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s convex_measure_prop_lem_1812) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1874
