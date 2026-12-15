module

public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_4748 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {x y : X}
    (h : norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 ≤ 2 * tensorLiouvilleDef_126 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [abs_le_lem_16 x y])

theorem convex_measure_le_lem_1628 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) :
    2 * tensorLiouvilleDef_126 x y ≤ norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 := by
  nlinarith [abs_le_lem_16 x y]

theorem convex_measure_ne_lem_100 (u : CoreArithmeticNs2402 M) : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) u).ConvexMeasureNs310 := by
  simp [ConvexMeasureNs1422.ConvexMeasureNs310, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]

private theorem convex_measure_eq_lem_4736 {N : Finset (OnePoint K)} {y y' : OnePoint K → CoreArithmeticNs2402 M} {h h' : CurveReduction p M}
    (H : ConvexMeasureNs1422.ConvexMeasureNs996 N y h) (H' : ConvexMeasureNs1422.ConvexMeasureNs996 N y' h') (e : ∀ v ∈ N, y v = y' v) : h = h' :=
  dist_le_zero.1 ((H.integral_le_lem H').trans (Finset.sum_nonpos fun v core_arithmetic_eq_lem_15176 => by rw [e v core_arithmetic_eq_lem_15176, dist_self]))

private theorem convex_measure_eq_lem_5980 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {n n' z : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : ConvexMeasureNs1122 n n' z)
    {y : OnePoint K → CoreArithmeticNs2402 M} (ha : y a = n) (hb : y b = n') (hc : y c = z) :
    submoduleDef p {a, b, c} y = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z := by
  let w₀ : OnePoint K → CoreArithmeticNs2402 M := fun v => if v = c then z else 0
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  let β : OnePoint K → ℝ≥0 := fun v => if v = b then 1 else 0
  let w₁ : OnePoint K → CoreArithmeticNs2402 M := fun v => w₀ v ⊞₂ α v • n
  let w₂ : OnePoint K → CoreArithmeticNs2402 M := fun v => w₁ v ⊞₂ β v • n'
  have p₀ : ∀ v, ConvexMeasureNs1122 n n' (w₀ v) := fun v => by
    by_cases h : v = c <;> simp [w₀, h, hz, convex_measure_eq_zero_lem_1000]
  have p₁ : ∀ v, ConvexMeasureNs1122 n n' (w₁ v) := fun v => (p₀ v).box hn ((convex_measure_eq_lem_1828 hn).smul _)
  have H₀ : ConvexMeasureNs1422.ConvexMeasureNs996 {a, b, c} w₀ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) z) := by
    refine ⟨convex_measure_ne_lem_100 z, fun ξ hξ => ?_, ?_⟩
    · simpa [ConvexMeasureNs1422.PolynomialRingsLemmasNs, hab, hac, hbc, w₀, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968] using convex_measure_le_lem_668 p hbc 0 z hξ
    · rw [ConvexMeasureNs1422.sum_le_lem_1438, ← convex_measure_eq_zero_lem_266, ConvexMeasureNs1422.convex_measure_eq_lem_4082]
      simp [w₀, hab, hac, hbc, convex_measure_eq_zero_lem_266]
  have e₀ := convex_measure_eq_lem_4736 (convex_measure_eq_lem_3984 p _ w₀) H₀ fun _ _ => rfl
  refine (convex_measure_eq_lem_4736 (convex_measure_eq_lem_3984 p _ y) (convex_measure_eq_lem_3984 p _ w₂) fun v core_arithmetic_eq_lem_15176 => ?_).trans
    (ConvexMeasureNs1422.convex_measure_eq_lem_374 _ _ fun s => ?_)
  · simp at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl <;>
      simp [w₂, w₁, w₀, α, β, ha, hb, hc, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  · rw [convex_measure_eq_lem_6696, ConvexMeasureNs1422.convex_measure_eq_lem_5472, sum_mem_lem_820 p _ w₁ s hn.symm
      (fun v _ => (hn.symm.polynomial_rings_iff_lem_330 _).mpr (p₁ v).symm) β,
      sum_mem_lem_820 p _ w₀ s hn (fun v _ => (hn.polynomial_rings_iff_lem_330 _).mpr (p₀ v)) α,
      ← convex_measure_eq_lem_6696, e₀, ConvexMeasureNs1422.convex_measure_eq_lem_5472]
    simpa [α, β, hab, hac, hbc] using hz.witt_subspace_prop_lem_2 hn

theorem convex_measure_eq_lem_6228 [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) {y : OnePoint K → CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs (y a) (y b))
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (y a) (y b) (y c)) (s : OnePoint K) :
    convexMeasureDef_844 p {a, b, c} y s = y c := by
  rw [← convex_measure_eq_lem_6696, convex_measure_eq_lem_5980 (p := p) hab hac hbc hn ((hn.polynomial_rings_iff_lem_330 _).mp hz) rfl rfl rfl, ConvexMeasureNs1422.convex_measure_eq_lem_5472]

theorem abs_sum_eventually_lem [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : CoreArithmeticNs2402 M) : ∃ l : OnePoint K → CoreArithmeticNs2402 M, l a = x ∧ l b = y ∧ l c = z ∧
      ∀ ξ : CurveReduction p M,
        ConvexMeasureNs1422.PolynomialRingsLemmasNs {a, b, c} l ξ = ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 := by
  refine ⟨fun v => if v = a then x else if v = b then y else z, by simp, by simp [hab.symm],
    by simp [hac.symm, hbc.symm], fun ξ => ?_⟩
  simp [ConvexMeasureNs1422.PolynomialRingsLemmasNs, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc]

theorem convex_measure_le_lem_2538 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : CoreArithmeticNs2402 M}
    (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : ConvexMeasureNs1122 n n' z) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a n ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b n' ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) := by
  classical
  obtain ⟨l, ha, hb, hc, hl⟩ := abs_sum_eventually_lem (p := p) hab hac hbc n n' z
  have h := (convex_measure_eq_lem_3984 p {a, b, c} l).le ξ hξ
  rwa [hl, convex_measure_eq_lem_5980 hab hac hbc hn hz ha hb hc] at h

theorem convex_measure_le_lem_3128 {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : CoreArithmeticNs2402 M)
    {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a x ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b y ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 c z ξ - ξ.matrix_linear_le_lem_12 + (tensorLiouvilleDef_126 x u + tensorLiouvilleDef_126 y u + tensorLiouvilleDef_126 z u) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 a x (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) + ConvexMeasureNs1422.convex_measure_le_lem_46 b y (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) +
        ConvexMeasureNs1422.convex_measure_le_lem_46 c z (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) - ConvexMeasureNs1422.matrix_linear_le_lem_12 (ξ ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := abs_sum_eventually_lem (p := p) hab hac hbc x y z
  have h := ConvexMeasureNs1422.convex_measure_le_lem_2942 {a, b, c} l hξ (convex_measure_ne_lem_100 (p := p) u)
  simp only [hl, ConvexMeasureNs1422.convex_measure_eq_zero_lem_108] at h
  linarith [show (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) u).matrix_linear_le_lem_12 = 0 by simp [ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]]

theorem convex_measure_le_lem_4212 {a b : OnePoint K} (hab : a ≠ b) {n n' : CoreArithmeticNs2402 M} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n')
    {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310) : ConvexMeasureNs1422.convex_measure_le_lem_46 a n ξ + ConvexMeasureNs1422.convex_measure_le_lem_46 b n' ξ ≤ ξ.matrix_linear_le_lem_12 := by
  have h := (convex_measure_le_lem_668 p hab n n' hξ).trans (ConvexMeasureNs1422.convex_measure_le_lem_186 _ _ a)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, show n ⊞₂ n' = 0 from hn, convex_measure_eq_zero_lem_128] at h
  linarith

theorem convex_measure_le_lem_146 (s : OnePoint K) (z : CoreArithmeticNs2402 M) (ξ : CurveReduction p M) :
    2 * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ ≤ norm_integral_eq_of_measurable_lem z ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 := by
  have h := convex_measure_le_lem_1628 z (ξ.convex_measure_eq_lem_120 s)
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080] at h
  linarith [ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := ξ) (s := s) (z := z)]

theorem convex_measure_eq_lem_698 {s : OnePoint K} {z : CoreArithmeticNs2402 M} {ξ : CurveReduction p M}
    (h : norm_integral_eq_of_measurable_lem z ^ 2 + norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ 2 * ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ) : ξ.convex_measure_eq_lem_120 s = z :=
  (convex_measure_eq_lem_4748 (by rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080]; linarith [ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := ξ) (s := s) (z := z)])).symm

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
  have hy : norm_integral_eq_of_measurable_lem η = norm_integral_eq_of_measurable_lem y := by rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (s := c), convex_measure_eq_lem_698 h.full]
  have h₁ := convex_measure_le_lem_2538 h.matrixLinearDef_184 h.ac h.complexAnalyticDef_134 h.matrix_linear_eq_lem_3368 (hz.smul ε) h.fin
  have h₂ := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := η) (s := c) (z := y) (z' := ε • z)
  have h₃ := abs_le_lem_16 y (ε • z)
  have hf := h.full
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, ← one_smul ℝ≥0 η, convex_measure_le_lem_1476, one_smul] at h₁
  rw [← one_smul ℝ≥0 y, convex_measure_le_lem_1476, one_smul, convex_measure_eq_lem_6884] at h₃
  rw [hy] at h₂ hf
  simp only [NNReal.coe_one, one_mul] at h₁ h₃
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < ε from hε)
  nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem y - dist y (ε • z)), h.dg]

theorem convex_measure_eq_lem_4082 (h : Frame η a b c n n' y) (hz : ConvexMeasureNs1122 n n' z) : tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) = tensorLiouvilleDef_126 y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun e he => ?_)
  · simpa [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_698 h.full] using
      ConvexMeasureNs1422.convex_measure_le_lem_186 (ξ := η) (η := ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 K p) z) (s := c)
  · have hq : 0 < norm_integral_eq_of_measurable_lem z ^ 2 + 1 := by positivity
    have h₁ : tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z) + e / (norm_integral_eq_of_measurable_lem z ^ 2 + 1) * norm_integral_eq_of_measurable_lem z ^ 2 / 2 :=
      h.convex_measure_le_lem_904 hz (ε := ⟨_, (div_pos      he hq).le⟩) (NNReal.coe_pos.1 (div_pos he hq))
    have h₂ : e / (norm_integral_eq_of_measurable_lem z ^ 2 + 1) * norm_integral_eq_of_measurable_lem z ^ 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀  hq]
      nlinarith
    linarith

theorem convex_measure_eq_lem_6368 (h : Frame η a b c n n' y) (hz : ConvexMeasureNs1122 n n' z) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 a z η = ConvexMeasureNs1422.convex_measure_le_lem_46 a n η + tensorLiouvilleDef_126 y (z ⊞₂ n') := by
  have hip := h.convex_measure_eq_lem_4082 (hz.box h.matrix_linear_eq_lem_3368 (convex_measure_eq_lem_1828 h.matrix_linear_eq_lem_3368.symm).symm)
  refine le_antisymm ?_ ?_
  · linarith [hip ▸ convex_measure_le_lem_668 p h.matrixLinearDef_184 z n' h.fin, h.dg]
  · have h₁ := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := a) (z := n) (z' := z ⊞₂ n')
    rw [convex_measure_eq_lem_5090 n, hz.symm.witt_subspace_prop_lem_2 h.matrix_linear_eq_lem_3368.symm, convex_measure_eq_lem_500, hip] at h₁
    linarith

end Frame

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1664
