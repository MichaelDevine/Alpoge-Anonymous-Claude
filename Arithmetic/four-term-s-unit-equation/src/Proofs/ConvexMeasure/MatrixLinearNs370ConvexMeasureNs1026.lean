module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1594
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → CoreArithmeticNs2402 M} {n n' : ℝ} {w w' : CurveReduction p M}

structure ConvexMeasureNs1026 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (n : ℝ) : Prop where
  matrix_linear_eq_lem_3368 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → FilteredRingGrading.ConvexMeasureShiftNs (z a) (z b)
  norm : ∀ a ∈ N, norm_integral_eq_of_measurable_lem (z a) = n
omit [Infinite K] in
theorem ConvexMeasureNs1026.mono (h : ConvexMeasureNs1026 N z n) (hT : T ⊆ N) : ConvexMeasureNs1026 T z n :=
  ⟨fun a ha b hb => h.matrix_linear_eq_lem_3368 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem ConvexMeasureNs1026.core_arithmetic_le_lem_5470 (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card) : norm_integral_eq_of_measurable_lem (submoduleDef p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → CoreArithmeticNs2402 M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : convexMeasureDef_844 p N u a = 0 := by
    rw [convex_measure_eq_lem_1262 p u a sub fun v _ core_arithmetic_eq_lem_15176 => ite_eq_right core_arithmetic_eq_lem_15176, inj_eq_lem_210 p u a hab]
    simpa [hu, FilteredRingGrading.ConvexMeasureShiftNs] using h.matrix_linear_eq_lem_3368 a ha b hb hab
  have IsSumZmodLePred8 := sum_eq_zero_lem_60 p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at IsSumZmodLePred8
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v core_arithmetic_eq_lem_15176 => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at core_arithmetic_eq_lem_15176
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right core_arithmetic_eq_lem_15176.2)).trans (h.norm v core_arithmetic_eq_lem_15176.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => dist_eq_zero.2 (ite_eq_left core_arithmetic_eq_lem_15176).symm
  rw [convex_measure_ne_lem_92 p N z a]
  change dist _ _ ≤ _
  linarith

theorem convex_measure_le_lem_3972 {a b : OnePoint K} (hab : a ≠ b) {x y : CoreArithmeticNs2402 M} (h : FilteredRingGrading.ConvexMeasureShiftNs x y) {ξ : CurveReduction p M}
    (hξ : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ ≤ ξ.matrix_linear_le_lem_12 := by
  have h₁ := convex_measure_le_lem_668 p hab x y hξ
  have h₀ : ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) (0 : CoreArithmeticNs2402 M) = 0 := by
    simpa using ConvexMeasureNs1422.convex_measure_eq_zero_lem_714 (Λ := ConvexMeasureNs412.convexMeasureDef_12 K p) (0 : CoreArithmeticNs2402 M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, convex_measure_eq_zero_lem_128] at h₁
  linarith

theorem convex_measure_le_lem_796 (s : OnePoint K) (x : CoreArithmeticNs2402 M) (ξ : CurveReduction p M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s x ξ ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem ξ :=
  (ConvexMeasureNs1422.convex_measure_le_lem_3826 ξ s x).trans ((le_abs_self _).trans (ConvexMeasureNs1422.convex_measure_eq_lem_4080 ξ s ▸ abs_le_lem_606 _ _))

theorem convex_measure_eq_lem_3852 (a : ℝ≥0) (ξ : CurveReduction p M) : ConvexMeasureNs1422.matrix_linear_le_lem_12 (a • ξ) = a * ξ.matrix_linear_le_lem_12 := by
  rw [ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal, ConvexMeasureNs1422.matrix_linear_le_lem_12]

structure ConvexMeasureNs1108 (N : Finset (OnePoint K)) (z : OnePoint K → CoreArithmeticNs2402 M) (n : ℝ) (w : CurveReduction p M) : Prop where
  fin : w.ConvexMeasureNs310
  norm : norm_integral_eq_of_measurable_lem w = n
  con : ∀ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) w = n ^ 2
  dg : w.matrix_linear_le_lem_12 = 2 * n ^ 2
theorem ConvexMeasureNs1108.mono (h : ConvexMeasureNs1108 N z n w) (hT : T ⊆ N) : ConvexMeasureNs1108 T z n w :=
  ⟨h.fin, h.norm, fun v core_arithmetic_eq_lem_15176 => h.con v (hT core_arithmetic_eq_lem_15176), h.dg⟩
theorem ConvexMeasureNs1108.deg_ne_lem (h : ConvexMeasureNs1108 N z n w) : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z w = (N.card - 2) * n ^ 2 := by
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem ConvexMeasureNs1108.convex_measure_eq_lem_120 (h : ConvexMeasureNs1108 N z n w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (z v) = n) : w.convex_measure_eq_lem_120 v = z v := by
  have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_3826 w v (z v)
  have h₂ := abs_le_lem_16 (z v) (w.convex_measure_eq_lem_120 v)
  rw [h.con v core_arithmetic_eq_lem_15176] at h₁
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.convex_measure_eq_lem_120 v)])).symm

private theorem ConvexMeasureNs1026.convex_measure_eq_lem_6368 (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card) (hS : norm_integral_eq_of_measurable_lem (submoduleDef p N z) = (N.card - 2) * n)
    {v} (core_arithmetic_eq_lem_15176 : v ∈ N) : ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) (submoduleDef p N z) = n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) := by
  classical
  have H := convex_measure_eq_lem_3984 p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem core_arithmetic_eq_lem_15176]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have h_le_hyp_5800 := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, h_le_hyp_5800]
  have le : ∀ u ∈ N \ {a, b}, ConvexMeasureNs1422.convex_measure_le_lem_46 u (z u) (submoduleDef p N z) ≤ n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ convex_measure_le_lem_796 u (z u) _
  have pair := convex_measure_le_lem_3972 hab (h.matrix_linear_eq_lem_3368 a haN b h_le_hyp_5800 hab) H.fin
  have eq := H.eq
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [core_arithmetic_eq_lem_15176, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem ConvexMeasureNs1026.convex_measure_ne_zero_lem_152 (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z)) :
    ∃ w : CurveReduction p M, ConvexMeasureNs1108 N z n w := by
  have H := convex_measure_eq_lem_3984 p N z
  have coreArithmeticDef_1410 := le_antisymm (h.core_arithmetic_le_lem_5470 (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v core_arithmetic_eq_lem_15176 => h.convex_measure_eq_lem_6368 h3 coreArithmeticDef_1410 (v := v) core_arithmetic_eq_lem_15176
  have dg : (submoduleDef p N z).matrix_linear_le_lem_12 = 2 * n * norm_integral_eq_of_measurable_lem (submoduleDef p N z) := by
    have eq := H.eq
    rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, coreArithmeticDef_1410] at eq
    rw [coreArithmeticDef_1410]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • submoduleDef p N z, H.fin.smul c, ?_, fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · rw [convex_measure_eq_lem_6884, coreArithmeticDef_1410, hc]; field_simp
  · rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, con v core_arithmetic_eq_lem_15176, coreArithmeticDef_1410, hc]; field_simp
  · rw [convex_measure_eq_lem_3852, dg, coreArithmeticDef_1410, hc]; field_simp

theorem convex_measure_le_lem_2556 {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) (c : ℝ≥0) {r : ℝ} (h₁ : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ) : c ^ 2 * r ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 := by
  have h := (convex_measure_eq_lem_3984 p N z).coreArithmeticDef_2430 (hξ.smul c)
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (submoduleDef p N z))]

theorem ConvexMeasureNs1108.card_eq_lem_322 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card) :
    submoduleDef p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((convex_measure_eq_lem_3984 p N z).abs_le_lem_12 (hw.fin.smul _) ?_).symm
  rw [ConvexMeasureNs1422.sum_mem_lem_910, convex_measure_eq_lem_6884, hc, hw.deg_ne_lem, hw.norm]
  nlinarith [h.core_arithmetic_le_lem_5470 (p := p) h2, convex_measure_eq_zero_lem_728 (submoduleDef p N z)]

theorem ConvexMeasureNs1108.convex_measure_eq_lem_4730 (hw : ConvexMeasureNs1108 N z n w) {v} (core_arithmetic_eq_lem_15176 : v ∈ N) (hn : norm_integral_eq_of_measurable_lem (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : CurveReduction p M) : (1 - θ) * tensorLiouvilleDef_126 w η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) η - ConvexMeasureNs1422.convex_measure_le_lem_46 v (θ • z v) η := by
  have h_step_hyp_27092 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := abs_eq_fld θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← norm_integral_eq_of_measurable_lem, hn] at this
  have h₁ := convex_measure_le_lem_796 v (θ • z v) w
  rw [convex_measure_eq_lem_6884, hn, hw.norm] at h₁
  have h₂ := ConvexMeasureNs1422.matrix_linear_le_lem_1874 w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v core_arithmetic_eq_lem_15176]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem ConvexMeasureNs1108.card_le_lem_626 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : CurveReduction p M} (hη : η.ConvexMeasureNs310) :
    ConvexMeasureNs1422.PolynomialRingsLemmasNs N (fun v => θ • z v) η ≤ (N.card * θ - 2) * tensorLiouvilleDef_126 w η := by
  have h₁ := (convex_measure_eq_lem_3984 p N z).le η hη
  rw [hw.card_eq_lem_322 h h2, convex_measure_eq_lem_5064, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, convex_measure_eq_lem_500] at h₁
  have h₂ := Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => hw.convex_measure_eq_lem_4730 core_arithmetic_eq_lem_15176 (h.norm v core_arithmetic_eq_lem_15176) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs] at h₁ ⊢
  linarith

theorem ConvexMeasureNs1026.convex_measure_eq_zero_of_card_lem (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ convex_measure_eq_zero_lem_728 (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (convex_measure_eq_zero_lem_728 _)
    rw [convex_measure_ne_lem_92 p N _ a]
    refine (sum_le_lem_898 p N _ a).trans (Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_).le
    rw [convex_measure_eq_lem_6884, h.norm v core_arithmetic_eq_lem_15176, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.convex_measure_ne_zero_lem_152 h3 hS
  have h_le_hyp_10488 : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := convex_measure_eq_lem_3984 p N fun v => θ • z v
  have h₁ := hw.card_le_lem_626 h (by omega) h0 h_le_hyp_10488 H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem ConvexMeasureNs1108.convex_measure_le_of_card_sum_lem (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card) {y : CoreArithmeticNs2402 M}
    (hy : 0 ≤ ∑ v ∈ N, tensorLiouvilleDef_126 (z v) y) : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) w := by
  have h₁ := (convex_measure_eq_lem_3984 p N z).le (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ y) (by rw [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]; exact ENNReal.zero_ne_top)
  rw [ConvexMeasureNs1422.sum_le_lem_1438, hw.card_eq_lem_322 h (by omega), convex_measure_eq_lem_5064] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem ConvexMeasureNs1108.card_le_lem_266 (hw : ConvexMeasureNs1108 N z n w) (h : ConvexMeasureNs1026 N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, tensorLiouvilleDef_126 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.deg_ne_lem, ConvexMeasureNs1422.PolynomialRingsLemmasNs, ConvexMeasureNs1422.PolynomialRingsLemmasNs]
  refine sub_le_sub_right (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_) _
  have h₁ := hw.convex_measure_le_of_card_sum_lem h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v core_arithmetic_eq_lem_15176).ge
  linarith [ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 w v (z v) (z' v)]

theorem ConvexMeasureNs1108.card_le_lem_852 (hw : ConvexMeasureNs1108 N z n w) (hw' : ConvexMeasureNs1108 N z' n' w') (h : ConvexMeasureNs1026 N z n) (h' : ConvexMeasureNs1026 N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, tensorLiouvilleDef_126 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ norm_integral_eq_of_measurable_lem (submoduleDef p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine convex_measure_le_lem_2556 (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_186 w w' a
    rw [hw.convex_measure_eq_lem_120 ha (h.norm a ha), hw'.convex_measure_eq_lem_120 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [convex_measure_le_lem_3988, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.card_le_lem_266 h h3 h0
    have h₂ := hw'.card_le_lem_266 h' h3 fun a ha b hb => (convex_measure_eq_lem_500 _ _).trans (h0 b hb a ha)
    simp only [convex_measure_eq_lem_5090 (z' _)] at h₂
    rw [hc]
    linarith [ConvexMeasureNs1422.convex_measure_le_lem_2942 N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end PlacedTensorLiouville.MatrixLinearNs370
