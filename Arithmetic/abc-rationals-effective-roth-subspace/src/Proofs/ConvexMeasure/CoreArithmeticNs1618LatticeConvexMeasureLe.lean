module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1618
open CoreArithmeticNs3666

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_236 (x : FilteredRingGrading L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.convex_measure_le_lem_8 a ≤ (x.convex_measure_le_lem_8 b).convex_measure_eq_lem_126 δ := fun c => by
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_le_lem_2954]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem abs_le_lem_166 (hm : mass_2 L = 1) (x : FilteredRingGrading L) (a b : ℝ≥0) : dist (x.convex_measure_le_lem_8 a) (x.convex_measure_le_lem_8 b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using FilteredRingGrading.convex_measure_le_lem_1622 (abs_nonneg _) (convex_measure_le_lem_236 x h₁ h₂) (convex_measure_le_lem_236 x h₂ h₁)

theorem abs_eq_zero_lem_132 (a : ℝ≥0) : (0 : FilteredRingGrading L).convex_measure_le_lem_8 a = 0 := (FilteredRingGrading.integral_eq_zero_lem_2.mono a.coe_nonneg).convex_measure_le_lem_2782

theorem abs_le_lem_2408 (hm : mass_2 L = 1) (x : FilteredRingGrading L) : dist x x.matrix_linear_eq_lem_3254 = |x.integrable_integral_eq_of_tendsto_lem| := by
  rw [dist_comm, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.sqrt_abs_le_lem_10 hm, abs_neg]

theorem abs_le_lem_38 (hm : mass_2 L = 1) {x : FilteredRingGrading L} {r : ℝ} (h : x.ConvexMeasureNs78 r) (hr : 0 ≤ r) :
    |x.integrable_integral_eq_of_tendsto_lem| ≤ r := by
  have := FilteredRingGrading.abs_le_lem_2170 hm x 0
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_854, sub_zero] at this
  exact this.trans (h.abs_le_lem_2132 hr hm.le)
end Lattice

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ : ℕ}

theorem convex_measure_iff_lem_282 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (n : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs836 (y.convex_measure_le_lem_8 n) n := by
  refine .convex_measure_le_lem_4340 (fun a => ?_) (FilteredRingGrading.convex_measure_prop_lem_1338 y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast, low, high, ← h.1 a]

theorem convex_measure_le_lem_2782 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : y.convex_measure_le_lem_8 ρ = y := FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 h.computable_exists_lem_38

theorem convex_measure_prop_lem_1732 {r : ℝ} (h : y.ConvexMeasureNs78 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((y.convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem convex_measure_le_lem_210 {A : ConvexMeasureNs210 K} {y : A.M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) : ConvexMeasureNs2026.ConvexMeasureNs836 (A.matrix_linear_eq_lem_120 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_13016 _),
    (congrArg _ h.2.2).trans (CoreArithmeticNs170.Hom.matrix_linear_eq_lem_9968 _)⟩
end ConvexMeasureNs544

section Heights
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F}

theorem convex_measure_eq_lem_1214 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := A.mass

theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : d.D (y.convex_measure_eq_lem_126 c) = d.D y := by
  simpa using d.convex_measure_eq_lem_1554 1 c y

theorem artin_galois_ne_zero_lem_280 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (t : ℝ≥0) : ∃ y', A.ConvexMeasureReductionNs2 y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → ConvexMeasureNs2026.ConvexMeasureNs836 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 (polynomial_rings_eq_lem_7266.smul t) one_pos
  refine ⟨((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ), ((polynomial_rings_eq_lem_7266.smul t).convex_measure_prop_lem θ one_pos).convex_measure_eq_lem_126 _, ?_, ?_,
    fun ρ h => convex_measure_prop_lem_1732 (h.computable_exists_lem_38.smul t) hθ⟩
  · rw [convex_measure_exists_lem_334, ← d.convex_measure_eq_lem_1554 t 0 y, FilteredRingGrading.convex_measure_eq_lem_2798]
    exact hD
  · have shift := FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_1214 A) ((t • y).convex_measure_prop_lem 1 θ one_pos) (-θ)
    have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) one_pos (t • y)
    rw [convex_measure_eq_lem_1214, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)) ((t • y).convex_measure_prop_lem 1 θ one_pos) (t • y), hθ.2]

theorem convex_measure_exists_lem_492 {ρ : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (a : ℝ≥0) : ∃ y', A.ConvexMeasureReductionNs2 y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 2 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := convex_measure_eq_lem_1214 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem
  have mean : |m| ≤ n := abs_le_lem_38 hm (FilteredRingGrading.convex_measure_prop_lem_1338 y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ), (polynomial_rings_eq_lem_7266.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 _, ?_, ?_,
    ((convex_measure_iff_lem_282 hy n).convex_measure_eq_lem_126 _).core_arithmetic_le_lem_78 ?_⟩
  · rw [convex_measure_exists_lem_334]
    exact d.convex_measure_eventually_lem_166 polynomial_rings_eq_lem_7266 n
  · have shift : dist ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 ≤ 1 := by
      have e : (y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ) = (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254.convex_measure_eq_lem_126 (⌈-m⌉ + m) := by
        rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_364]; congr 1; ring
      rw [e, FilteredRingGrading.sqrt_abs_le_lem_10 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 1 := by
      refine (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans ((abs_le_lem_166 hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (⌈-m⌉ : ℤ)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem convex_measure_le_lem_4284 {C : ℝ} (hC : 0 ≤ C) (box : d.IsLogLePred24 C) {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.log_le_lem_1104 (MatrixLinearNs110.ConvexMeasureNs.triv A) box one_pos hr' polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy) (convex_measure_iff_lem_166.2 hz)
  simp only [d.convex_measure_eq_zero_lem_158, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end Heights

end PlacedTensorLiouville.Heights.CoreArithmeticNs1618
