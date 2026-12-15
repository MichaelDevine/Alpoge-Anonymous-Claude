module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → CoreArithmeticNs2402 M} {n n' : ℝ} {w w' : CurveReduction p M}

structure ConvexMeasureNs1026 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (n : ℝ) : Prop where
  matrix_linear_eq_lem_3368 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → FilteredRingGrading.ConvexMeasureShiftNs (z a) (z b)
  norm : ∀ a ∈ N, norm_integral_eq_of_measurable_lem (z a) = n
omit [Infinite K] in
theorem ConvexMeasureNs1026.mono (h : ConvexMeasureNs1026 N z n) (hT : T ⊆ N) : ConvexMeasureNs1026 T z n :=
  ⟨fun a ha b hb hab => h.matrix_linear_eq_lem_3368 a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem convex_measure_le_lem_2082 (h : ConvexMeasureNs1026 N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ convex_measure_eq_zero_lem_728 _

private theorem sum_ne_lem_2 (ξ : CurveReduction p M) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ = ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) ξ - ξ.matrix_linear_le_lem_12 := rfl

theorem convex_measure_le_lem_3972 {a b : OnePoint K} (hab : a ≠ b) {x y : CoreArithmeticNs2402 M} (h : FilteredRingGrading.ConvexMeasureShiftNs x y)
    {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ ≤ ξ.matrix_linear_le_lem_12 := by
  have key := convex_measure_le_lem_668 p hab x y hξ
  have h0 : ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (0 : CoreArithmeticNs2402 M) = 0 := by
    rw [← convex_measure_iff_lem_82, ← ConvexMeasureNs1422.convex_measure_eq_lem_4080 _ OnePoint.infty, ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_iff_lem_362]
  rw [show x ⊞₂ y = 0 from h, h0, convex_measure_eq_zero_lem_128] at key
  linarith

theorem convex_measure_le_lem_796 (s : OnePoint K) (x : CoreArithmeticNs2402 M) (ξ : CurveReduction p M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s x ξ ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem ξ :=
  (ConvexMeasureNs1422.convex_measure_le_lem_3826 ξ s x).trans <| (le_abs_self _).trans <|
    (abs_le_lem_606 x (ξ.convex_measure_eq_lem_120 s)).trans_eq (by rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080])

theorem convex_measure_eq_lem_3852 (a : ℝ≥0) (ξ : CurveReduction p M) : ConvexMeasureNs1422.matrix_linear_le_lem_12 (a • ξ) = a * ξ.matrix_linear_le_lem_12 := by
  unfold ConvexMeasureNs1422.matrix_linear_le_lem_12
  rw [ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem ConvexMeasureNs1026.convex_measure_le_lem_444 (h : ConvexMeasureNs1026 N z n) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (ξ : CurveReduction p M) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) ξ ≤ n * norm_integral_eq_of_measurable_lem ξ := h.norm v core_arithmetic_eq_lem_15176 ▸ convex_measure_le_lem_796 v (z v) ξ

open Classical in
private theorem ConvexMeasureNs1026.log_card_sum_le_lem_2 (h : ConvexMeasureNs1026 N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) -
      ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z)) ≤ (N.card - 2) * n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) - ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z) := by
  have H := convex_measure_eq_lem_3984 p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z)) hb'
  have h3 := convex_measure_le_lem_3972 hab (h.matrix_linear_eq_lem_3368 a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => sub_nonneg.2 (h.convex_measure_le_lem_444 (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase core_arithmetic_eq_lem_15176)) _)⟩
  rw [sum_ne_lem_2] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem ConvexMeasureNs1026.core_arithmetic_le_lem_5470 (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card) :
    norm_integral_eq_of_measurable_lem (submoduleDef p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := convex_measure_le_lem_2082 h ⟨a, ha⟩
  have := h.log_card_sum_le_lem_2 ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure ConvexMeasureNs1108 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (n : ℝ) (w : CurveReduction p M) :
    Prop where
  fin : w.ConvexMeasureNs310
  norm : norm_integral_eq_of_measurable_lem w = n
  con : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) w = n ^ 2
  dg : w.matrix_linear_le_lem_12 = 2 * n ^ 2
theorem ConvexMeasureNs1108.mono (h : ConvexMeasureNs1108 N z n w) (hT : T ⊆ N) : ConvexMeasureNs1108 T z n w :=
  ⟨h.fin, h.norm, fun v core_arithmetic_eq_lem_15176 => h.con v (hT core_arithmetic_eq_lem_15176), h.dg⟩

theorem ConvexMeasureNs1108.deg_ne_lem (h : ConvexMeasureNs1108 N z n w) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z w = (N.card - 2) * n ^ 2 := by
  rw [sum_ne_lem_2, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem ConvexMeasureNs1108.convex_measure_eq_lem_120 (h : ConvexMeasureNs1108 N z n w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (z v) = n) :
    w.convex_measure_eq_lem_120 v = z v := by
  have h1 : n ^ 2 ≤ tensorLiouvilleDef_126 (z v) (w.convex_measure_eq_lem_120 v) := h.con v core_arithmetic_eq_lem_15176 ▸ ConvexMeasureNs1422.convex_measure_le_lem_3826 w v (z v)
  have hd := abs_le_lem_16 (w.convex_measure_eq_lem_120 v) (z v)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, h.norm, hn, convex_measure_eq_lem_500] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem card_le_lem_932 {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem ConvexMeasureNs1026.convex_measure_eq_lem_6368 (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    (hS : norm_integral_eq_of_measurable_lem (submoduleDef p N z) = (N.card - 2) * n) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z) = n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem core_arithmetic_eq_lem_15176]; omega : 1 < (N.erase v).card)
  have h_step_hyp_43026 : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, core_arithmetic_eq_lem_15176⟩⟩
  obtain ⟨h1, h2⟩ := h.log_card_sum_le_lem_2 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 = (N.card - 2) * n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v h_step_hyp_43026
  linarith

theorem ConvexMeasureNs1026.convex_measure_ne_zero_lem_152 (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z)) : ∃ w : CurveReduction p M, ConvexMeasureNs1108 N z n w := by
  have H := convex_measure_eq_lem_3984 p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.core_arithmetic_le_lem_5470 (by omega)) hS
  have matrix_linear_eq_lem_5466 : (submoduleDef p N z).matrix_linear_le_lem_12 = 2 * (n * norm_integral_eq_of_measurable_lem (submoduleDef p N z)) := by
    have heq := H.eq
    rw [sum_ne_lem_2, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => h.convex_measure_eq_lem_6368 h3 hnorm core_arithmetic_eq_lem_15176, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • submoduleDef p N z, H.fin.smul _, ?_, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  on_goal 1 => rw [convex_measure_eq_lem_6884]
  on_goal 2 => rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, h.convex_measure_eq_lem_6368 h3 hnorm core_arithmetic_eq_lem_15176]
  on_goal 3 => rw [convex_measure_eq_lem_3852, matrix_linear_eq_lem_5466]
  all_goals rw [hnorm, NNReal.coe_inv, card_le_lem_932 (by omega)]; field_simp

theorem convex_measure_le_lem_2556 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) (c : ℝ≥0) {r : ℝ} (h₁ : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ) : c ^ 2 * r ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 := by
  have H := (convex_measure_eq_lem_3984 p N z).coreArithmeticDef_2430 (hξ.smul c)
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884] at H
  nlinarith [sq_nonneg (dist (c • ξ) (submoduleDef p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem ConvexMeasureNs1108.card_eq_lem_322 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card) :
    submoduleDef p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((convex_measure_eq_lem_3984 p N z).abs_le_lem_12 (hw.fin.smul _) ?_).symm
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884, hw.deg_ne_lem, hw.norm, card_le_lem_932 h2]
  nlinarith [pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (h.core_arithmetic_le_lem_5470 h2) 2]

theorem ConvexMeasureNs1108.convex_measure_eq_lem_4730 (hw : ConvexMeasureNs1108 N z n w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : CurveReduction p M) :
    (1 - θ) * tensorLiouvilleDef_126 w η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (θ • z v) η := by
  have h_step_hyp_27092 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := abs_le_lem_16 (θ • z v) (z v)
    rw [convex_measure_eq_lem_6884, hn, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have h_step_hyp_47216 : ConvexMeasureNs1422.convex_measure_le_lem_46 v (θ • z v) w ≤ θ * n ^ 2 := (ConvexMeasureNs1422.convex_measure_le_lem_3826 w v _).trans_eq <| by
    rw [hw.convex_measure_eq_lem_120 core_arithmetic_eq_lem_15176 hn, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, hn]
  have h_mem_hyp_3566 := ConvexMeasureNs1422.matrix_linear_le_lem_1874 (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v core_arithmetic_eq_lem_15176]
    nlinarith)
  rw [hdist, hw.norm] at h_mem_hyp_3566
  exact le_of_mul_le_mul_left (by linarith) h0

theorem ConvexMeasureNs1108.card_le_lem_626 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : CurveReduction p M} (hη : η.ConvexMeasureNs310) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs N (fun v => θ • z v) η ≤ (N.card * θ - 2) * tensorLiouvilleDef_126 w η := by
  have hle := (convex_measure_eq_lem_3984 p N z).le η hη
  rw [hw.card_eq_lem_322 h h2, convex_measure_eq_lem_5064, card_le_lem_932 h2, convex_measure_eq_lem_500] at hle
  have hsum := Finset.sum_le_sum fun v (core_arithmetic_eq_lem_15176 : v ∈ N) => hw.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 (h.norm v core_arithmetic_eq_lem_15176) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [sum_ne_lem_2] at hle ⊢
  nlinarith

theorem ConvexMeasureNs1026.convex_measure_eq_zero_of_card_lem (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => θ • z v) = 0 := by
  have H := convex_measure_eq_lem_3984 p N fun v => θ • z v
  have IsPolyCoeffNatDegLePred6 : ConvexMeasureNs1422.PolynomialRingsLemmasNs N (fun v => θ • z v) (submoduleDef p N fun v => θ • z v) ≤ 0 := by
    rcases (convex_measure_le_lem_2082 h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | witt_subspace_eq_zero_lem_174
    · obtain ⟨w, hw⟩ := h.convex_measure_ne_zero_lem_152 h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.card_le_lem_626 h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [sum_ne_lem_2, sub_nonpos]
      exact (Finset.sum_nonpos fun v core_arithmetic_eq_lem_15176 => by
        simpa [convex_measure_eq_lem_6884, h.norm v core_arithmetic_eq_lem_15176, ← witt_subspace_eq_zero_lem_174] using
          convex_measure_le_lem_796 v (θ • z v) (submoduleDef p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at IsPolyCoeffNatDegLePred6
  nlinarith [convex_measure_eq_zero_lem_728 (submoduleDef p N fun v => θ • z v)]

theorem ConvexMeasureNs1108.convex_measure_le_of_card_sum_lem (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    {y : CoreArithmeticNs2402 M} (hy : 0 ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (z v) y) : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) w := by
  have hle := (convex_measure_eq_lem_3984 p N z).le (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) y) (by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86])
  rw [ConvexMeasureNs1422.sum_le_lem_1438, hw.card_eq_lem_322 h (by omega), convex_measure_eq_lem_5064, card_le_lem_932 (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem ConvexMeasureNs1108.card_le_lem_266 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, tensorLiouvilleDef_126 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => by
      linarith [hw.con v core_arithmetic_eq_lem_15176, ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.convex_measure_le_of_card_sum_lem h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v core_arithmetic_eq_lem_15176).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [sum_ne_lem_2, hw.dg]
  linarith

theorem ConvexMeasureNs1108.card_le_lem_852 (hw : ConvexMeasureNs1108 N z n w) (hw' : ConvexMeasureNs1108 N z' n' w') (h : ConvexMeasureNs1026 N z n)
    (h' : ConvexMeasureNs1026 N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, tensorLiouvilleDef_126 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.card_le_lem_266 h h3 h0
  have hd' := hw'.card_le_lem_266 (z' := z) h' h3 fun a ha b hb =>
    (convex_measure_eq_lem_500 _ _).trans (h0 b hb a ha)
  simp only [convex_measure_eq_lem_5090 (z' _)] at hd'
  have hsup := ConvexMeasureNs1422.convex_measure_le_lem_2942 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : tensorLiouvilleDef_126 w w' ≤ 0 := by
    have := ConvexMeasureNs1422.convex_measure_le_lem_186 w w' a
    rwa [hw.convex_measure_eq_lem_120 ha (h.norm a ha), hw'.convex_measure_eq_lem_120 ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : norm_integral_eq_of_measurable_lem (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [convex_measure_le_lem_3988, hw.norm, hw'.norm]
    linarith
  have key := convex_measure_le_lem_2556 (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [card_le_lem_932 (by omega)]; linarith)
  rwa [card_le_lem_932 (by omega)] at key

end PlacedTensorLiouville.MatrixLinearNs370
