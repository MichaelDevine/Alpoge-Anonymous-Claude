module

public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_4748 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {x y : X} (h : norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 ≤ 2 * tensorLiouvilleDef_126 x y) :
    x = y := by
  have h₁ := abs_le_lem_16 x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem convex_measure_le_lem_1628 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : 2 * tensorLiouvilleDef_126 x y ≤ norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  have h₁ := abs_le_lem_16 x y
  nlinarith [sq_nonneg (dist x y)]

theorem convex_measure_eq_lem_6228 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs (y a) (y b)) (hz : FilteredRingGrading.WittSubspacePointsNs4 (y a) (y b) (y c)) (s : OnePoint K) :
    convexMeasureDef_844 p {a, b, c} y s = y c := by
  have coreArithmeticDef_1500 : ConvexMeasureNs1122 (y a) (y b) (y c) := (hn.polynomial_rings_iff_lem_330 _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [convex_measure_eq_lem_5090]; exact hn
  let y₀ : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases core_arithmetic_eq_lem_15176 : v = a <;> simp [y₀, α, core_arithmetic_eq_lem_15176]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), FilteredRingGrading.WittSubspacePointsNs4 (y a) (y b) (y₀ v) := fun v core_arithmetic_eq_lem_15176 => by
    rw [hn.polynomial_rings_iff_lem_330]
    simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, ConvexMeasureNs1122] using (convex_measure_eq_lem_1828 hn').symm
    · simpa [y₀, hac.symm, ConvexMeasureNs1122] using coreArithmeticDef_1500
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : convexMeasureDef_844 p {a, b, c} y₀ s = convexMeasureDef_844 p {b, c} y₀ s :=
    convex_measure_eq_lem_1262 p y₀ s (Finset.subset_insert _ _) fun v core_arithmetic_eq_lem_15176 hv' => by
      rcases Finset.mem_insert.1 core_arithmetic_eq_lem_15176 with rfl | core_arithmetic_eq_lem_15176
      · simp [y₀]
      · exact absurd core_arithmetic_eq_lem_15176 hv'
  rw [convex_measure_eq_zero_lem_892 p _ y _ s fun v _ => hy v, sum_mem_lem_820 p _ y₀ s hn hk α, hsum, one_smul, hsub,
    inj_eq_lem_210 p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [convex_measure_eq_lem_5090 (y b)]
  exact ConvexMeasureNs1122.witt_subspace_prop_lem_2 hn' coreArithmeticDef_1500.symm

theorem abs_sum_eventually_lem [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : CoreArithmeticNs2402 M) : ∃ l : OnePoint K → CoreArithmeticNs2402 M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : CurveReduction p M,
      ConvexMeasureNs1422.PolynomialRingsLemmasNs {a, b, c} l ξ = ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 := by
  let l : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem convex_measure_le_lem_2538 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : CoreArithmeticNs2402 M}
    (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : ConvexMeasureNs1122 n n' z) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a n ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b n' ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := abs_sum_eventually_lem (p := p) hab hac hbc n n' z
  have hh : submoduleDef p {a, b, c} l = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z := ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => by
    rw [convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_6228 hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.polynomial_rings_iff_lem_330]), lc]
  have h := (convex_measure_eq_lem_3984 p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem convex_measure_ne_lem_100 (u : CoreArithmeticNs2402 M) : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) u).ConvexMeasureNs310 := by simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]

theorem convex_measure_le_lem_3128 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : CoreArithmeticNs2402 M) {ξ : CurveReduction p M}
    (hξ : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 + (tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 y u + tensorLiouvilleDef_126 z u) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 a x (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) + ConvexMeasureNs1422.convex_measure_le_lem_46 b y (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) + ConvexMeasureNs1422.convex_measure_le_lem_46 c z (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) -
        ConvexMeasureNs1422.matrix_linear_le_lem_12 (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := abs_sum_eventually_lem (p := p) hab hac hbc x y z
  have h := ConvexMeasureNs1422.convex_measure_le_lem_2942 {a, b, c} l hξ (convex_measure_ne_lem_100 u)
  simpa only [hl, ConvexMeasureNs1422.convex_measure_eq_zero_lem_108, ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86, ENNReal.toReal_zero, sub_zero] using h

theorem convex_measure_le_lem_4212 {a b : OnePoint K} (hab : a ≠ b) {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') {ξ : CurveReduction p M}
    (hξ : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.convex_measure_le_lem_46 a n ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b n' ξ ≤ ξ.matrix_linear_le_lem_12 := by
  have h := convex_measure_le_lem_668 p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 (0 : CoreArithmeticNs2402 M), ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_zero_lem_128] at h
  linarith

theorem convex_measure_le_lem_146 (s : OnePoint K) (z : CoreArithmeticNs2402 M) (ξ : CurveReduction p M) : 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ ≤ norm_integral_eq_of_measurable_lem z ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_3826 ξ s z
  have h₂ := convex_measure_le_lem_1628 z (ξ.convex_measure_eq_lem_120 s)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080] at h₂
  linarith

theorem convex_measure_eq_lem_698 {s : OnePoint K} {z : CoreArithmeticNs2402 M} {ξ : CurveReduction p M} (h : norm_integral_eq_of_measurable_lem z ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ) :
    ξ.convex_measure_eq_lem_120 s = z := by
  have h₁ := ConvexMeasureNs1422.convex_measure_le_lem_3826 ξ s z
  exact (convex_measure_eq_lem_4748 (by rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080]; linarith)).symm

structure Frame (η : CurveReduction p M) (a b c : OnePoint K) (n n' y : CoreArithmeticNs2402 M) : Prop where
  matrixLinearDef_184 : a ≠ b
  ac : a ≠ c
  complexAnalyticDef_134 : b ≠ c
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs n n'
  fin : η.ConvexMeasureNs310
  dg : η.matrix_linear_le_lem_12 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 a n η + ConvexMeasureNs1422.convex_measure_le_lem_46 b n' η
  full : norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem η ^ 2 ≤ 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 c y η

namespace Frame
variable {η : CurveReduction p M} {a b c : OnePoint K} {n n' y z : CoreArithmeticNs2402 M}

theorem convex_measure_le_lem_904 (h : Frame η a b c n n' y) (hz : ConvexMeasureNs1122 n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) + ε * norm_integral_eq_of_measurable_lem z ^ 2 / 2 := by
  have h₁ := convex_measure_le_lem_2538 h.matrixLinearDef_184 h.ac h.complexAnalyticDef_134 h.matrix_linear_eq_lem_3368 (hz.smul ε) h.fin
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_5064] at h₁
  have h₂ := ConvexMeasureNs1422.matrix_linear_le_lem_2242 η c y (ε • z)
  have h₃ := abs_le_lem_16 y (ε • z)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_6884] at h₃
  have h₄ : norm_integral_eq_of_measurable_lem y = norm_integral_eq_of_measurable_lem η := by rw [← convex_measure_eq_lem_698 h.full, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
  have h₅ := sq_nonneg (dist y (ε • z) - norm_integral_eq_of_measurable_lem η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * tensorLiouvilleDef_126 y z ≤ ε * (tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) + ε * norm_integral_eq_of_measurable_lem z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem convex_measure_eq_lem_4082 (h : Frame η a b c n n' y) (hz : ConvexMeasureNs1122 n n' z) : tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) = tensorLiouvilleDef_126 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_698 h.full] using ConvexMeasureNs1422.convex_measure_le_lem_186 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) c
  · have hpos : 0 < δ / (norm_integral_eq_of_measurable_lem z ^ 2 + 1) := by positivity
    have h₁ : tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) + δ / (norm_integral_eq_of_measurable_lem z ^ 2 + 1) * norm_integral_eq_of_measurable_lem z ^ 2 / 2 :=
      h.convex_measure_le_lem_904 hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (norm_integral_eq_of_measurable_lem z ^ 2 + 1) * norm_integral_eq_of_measurable_lem z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem convex_measure_eq_lem_6368 (h : Frame η a b c n n' y) (hz : ConvexMeasureNs1122 n n' z) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a z η = ConvexMeasureNs1422.convex_measure_le_lem_46 a n η + tensorLiouvilleDef_126 y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [convex_measure_eq_lem_5090]; exact h.matrix_linear_eq_lem_3368
  have hk : ConvexMeasureNs1122 n n' (z ⊞₂ n') := hz.box h.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_1828 hn').symm
  have h₁ := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 η a n (z ⊞₂ n')
  rw [convex_measure_eq_lem_5090 n, ConvexMeasureNs1122.witt_subspace_prop_lem_2 hn' hz.symm, convex_measure_eq_lem_500, h.convex_measure_eq_lem_4082 hk] at h₁
  have h₂ := convex_measure_le_lem_668 p h.matrixLinearDef_184 z n' h.fin
  rw [h.convex_measure_eq_lem_4082 hk] at h₂
  linarith [h.dg]
end Frame

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
