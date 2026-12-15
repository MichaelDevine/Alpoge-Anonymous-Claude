module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs1618
open CoreArithmeticNs3666

section Lattice
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private theorem convex_measure_le_lem_236 (x : FilteredRingGrading L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.convex_measure_le_lem_8 a ≤ (x.convex_measure_le_lem_8 b).convex_measure_eq_lem_126 δ := by
  intro c
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem abs_le_lem_166 (hm : mass_2 L = 1) (x : FilteredRingGrading L) (a b : ℝ≥0) :
    dist (x.convex_measure_le_lem_8 a) (x.convex_measure_le_lem_8 b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := FilteredRingGrading.convex_measure_le_lem_1622 (abs_nonneg _) (convex_measure_le_lem_236 x (le_abs_self _) e)
    (convex_measure_le_lem_236 x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem abs_eq_zero_lem_132 (a : ℝ≥0) : (0 : FilteredRingGrading L).convex_measure_le_lem_8 a = 0 :=
  (FilteredRingGrading.integral_eq_zero_lem_2.mono a.coe_nonneg).convex_measure_le_lem_2782

theorem abs_le_lem_2408 (hm : mass_2 L = 1) (x : FilteredRingGrading L) : dist x x.matrix_linear_eq_lem_3254 = |x.integrable_integral_eq_of_tendsto_lem| := by
  rw [dist_comm, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.sqrt_abs_le_lem_10 hm, abs_neg]

theorem abs_le_lem_38 (hm : mass_2 L = 1) {x : FilteredRingGrading L} {r : ℝ} (h : x.ConvexMeasureNs78 r) (hr : 0 ≤ r) :
    |x.integrable_integral_eq_of_tendsto_lem| ≤ r := by
  have h₁ := FilteredRingGrading.abs_le_lem_2170 hm x 0
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_854, sub_zero] at h₁
  exact h₁.trans (h.abs_le_lem_2132 hr hm.le)

private theorem convex_measure_eq_lem_5912 (x : FilteredRingGrading L) (θ a : ℝ) :
    ((x.convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_5548, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section ConvexMeasureNs544
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {y : M.F} {ρ : ℕ}

theorem convex_measure_iff_lem_282 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (n : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs836 (y.convex_measure_le_lem_8 n) n := by
  refine ConvexMeasureNs2026.ConvexMeasureNs836.convex_measure_le_lem_4340 (fun a => ?_) (by simpa using FilteredRingGrading.convex_measure_prop_lem_1338 y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem convex_measure_le_lem_2782 (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : y.convex_measure_le_lem_8 ρ = y :=
  FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 (by rw [NNReal.coe_natCast]; exact h.computable_exists_lem_38)

theorem convex_measure_prop_lem_1732 {r : ℝ} (h : y.ConvexMeasureNs78 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    ConvexMeasureNs2026.ConvexMeasureNs836 ((y.convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [convex_measure_eq_lem_5912, convex_measure_eq_lem_5912, Int.ceil_intCast], ?_, ?_⟩
  · rw [convex_measure_eq_lem_5912, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [convex_measure_eq_lem_5912, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem convex_measure_le_lem_210 {A : ConvexMeasureNs210 K} {y : A.M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (A.matrix_linear_eq_lem_120 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926, h.1 a]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h.2.1]; simp
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h.2.2]; simp
end ConvexMeasureNs544

section Heights
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F}

theorem convex_measure_eq_lem_1214 (A : MatrixLinearNs110) : mass_2 (A.M.Sub Unit) = 1 := A.mass

theorem convex_measure_exists_lem_334 (y : A.M.F) (c : ℝ) : d.D (y.convex_measure_eq_lem_126 c) = d.D y := by
  unfold ConvexMeasureNs62.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem artin_galois_ne_zero_lem_280 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (t : ℝ≥0) : ∃ y', A.ConvexMeasureReductionNs2 y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, ConvexMeasureNs2026.ConvexMeasureNs836 y ρ → ConvexMeasureNs2026.ConvexMeasureNs836 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 (polynomial_rings_eq_lem_7266.smul t) one_pos
  refine ⟨_, ((polynomial_rings_eq_lem_7266.smul t).convex_measure_prop_lem θ one_pos).convex_measure_eq_lem_126 (-θ), ?_, ?_,
    fun ρ h => convex_measure_prop_lem_1732 (h.computable_exists_lem_38.smul t) hθ⟩
  · rw [convex_measure_exists_lem_334, ← d.convex_measure_eq_lem_1554 t 0 y, FilteredRingGrading.convex_measure_eq_lem_2798]; exact hD
  refine (FilteredRingGrading.convex_measure_le_lem_1622 (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [convex_measure_eq_lem_1214 A])
  · rw [convex_measure_eq_lem_5912, FilteredRingGrading.convex_measure_eq_zero_lem_412]; exact FilteredRingGrading.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, convex_measure_eq_lem_5912]
    exact FilteredRingGrading.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem convex_measure_exists_lem_492 {ρ : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) (a : ℝ≥0) :
    ∃ y', A.ConvexMeasureReductionNs2 y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254 ≤ 2 ∧
      ConvexMeasureNs2026.ConvexMeasureNs836 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := convex_measure_eq_lem_1214 A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := convex_measure_iff_lem_282 hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (abs_le_lem_38 hm hc.computable_exists_lem_38 n.cast_nonneg)
  set k := ⌊(y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem⌋
  have hk₁ := Int.floor_le (y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem
  have hk₂ := Int.lt_floor_add_one (y.convex_measure_le_lem_8 n).integrable_integral_eq_of_tendsto_lem
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (-k), (polynomial_rings_eq_lem_7266.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 _, ?_, ?_, ?_⟩
  · rw [convex_measure_exists_lem_334]; exact d.convex_measure_eventually_lem_166 polynomial_rings_eq_lem_7266 n
  · have h₁ : dist ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (-k)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 ≤ 1 := by
      rw [← FilteredRingGrading.convex_measure_eq_lem_6644 hm _ (-k), abs_le_lem_2408 hm, FilteredRingGrading.convex_measure_eq_zero_lem_802, hm, abs_le]
      constructor <;> linarith
    have h₂ := (FilteredRingGrading.abs_le_lem_1176 hm _ _).trans (abs_le_lem_166 hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.convex_measure_le_lem_8 n).convex_measure_eq_lem_126 (-k)) (y.convex_measure_le_lem_8 n).matrix_linear_eq_lem_3254 (y.convex_measure_le_lem_8 a).matrix_linear_eq_lem_3254,
      Nat.lt_floor_add_one (a : ℝ)]
  refine ConvexMeasureNs2026.ConvexMeasureNs836.convex_measure_le_lem_4340 (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.computable_exists_lem_38.low _ (by linarith)
  · exact hc.computable_exists_lem_38.high _ (by linarith)

theorem convex_measure_le_lem_4284 {C : ℝ} (hC : 0 ≤ C) (box : d.IsLogLePred24 C) {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 hy)
    (convex_measure_iff_lem_166.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.suppSumDef ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold ConvexMeasureNs62.logPrimeSumDef_4 at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end Heights

end PlacedTensorLiouville.Heights.CoreArithmeticNs1618
