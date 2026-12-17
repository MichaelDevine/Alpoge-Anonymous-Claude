module

public import Proofs.Measure.MeasureIntegralFilter9
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasurePolySubmodule2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2793
open aux_sym_10020

section Lattice
variable {L : Type*} [aux_sym_7861 L]

private theorem le_of_nnreal_lem_6 (x : aux_sym_6440 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.aux_decl_133 a ≤ (x.aux_decl_133 b).aux_sym_366 δ := by
  intro c
  simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_7525]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem dist_le_of_nnreal_lem_4 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) (a b : ℝ≥0) :
    dist (x.aux_decl_133 a) (x.aux_decl_133 b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := aux_sym_6440.dist_le_lem_143 (abs_nonneg _) (le_of_nnreal_lem_6 x (le_abs_self _) e)
    (le_of_nnreal_lem_6 x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem of_nnreal_lem_143 (a : ℝ≥0) : (0 : aux_sym_6440 L).aux_decl_133 a = 0 :=
  (aux_sym_6440.aux_lem_2976.mono a.coe_nonneg).aux_eq_lem_10710

theorem dist_eq_lem_154 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) : dist x x.aux_sym_2728 = |x.aux_sym_181| := by
  rw [dist_comm, aux_sym_6440.aux_sym_2728, aux_sym_6440.dist_eq_lem_42 hm, abs_neg]

theorem aux_le_lem_169 (hm : aux_sym_127 L = 1) {x : aux_sym_6440 L} {r : ℝ} (h : x.AuxNs381 r) (hr : 0 ≤ r) :
    |x.aux_sym_181| ≤ r := by
  have h₁ := aux_sym_6440.dist_le_lem_339 hm x 0
  rw [aux_sym_6440.aux_sym_8397, sub_zero] at h₁
  exact h₁.trans (h.aux_sym_9458 hr hm.le)

private theorem aux_lem_25917 (x : aux_sym_6440 L) (θ a : ℝ) :
    ((x.aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_12189, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ : ℕ}

theorem aux_lem_25550 (h : aux_sym_10033.AuxNs2652 y ρ) (n : ℕ) : aux_sym_10033.AuxNs2652 (y.aux_decl_133 n) n := by
  refine aux_sym_10033.AuxNs2652.aux_lem_33218 (fun a => ?_) (by simpa using aux_sym_6440.of_nnreal_lem_371 y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [aux_sym_6440.aux_sym_7525, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem aux_eq_lem_10710 (h : aux_sym_10033.AuxNs2652 y ρ) : y.aux_decl_133 ρ = y :=
  aux_sym_6440.AuxNs381.aux_eq_lem_10710 (by rw [NNReal.coe_natCast]; exact h.aux_sym_7862)

theorem aux_lem_31817 {r : ℝ} (h : y.AuxNs381 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    aux_sym_10033.AuxNs2652 ((y.aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [aux_lem_25917, aux_lem_25917, Int.ceil_intCast], ?_, ?_⟩
  · rw [aux_lem_25917, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [aux_lem_25917, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem aux_lem_1490 {A : AuxStruct53 K} {y : A.M.F} (h : aux_sym_10033.AuxNs2652 y ρ) (g : aux_sym_4202 aux_sym_247) :
    aux_sym_10033.AuxNs2652 (A.aux_sym_192 g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [AuxStruct53.aux_sym_4406, AuxStruct53.aux_sym_4406, h.1 a]
  · rw [AuxStruct53.aux_sym_4406, h.2.1]; simp
  · rw [AuxStruct53.aux_sym_4406, h.2.2]; simp
end AuxNs1832

section AuxNs1028
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F}

theorem aux_sym_1852 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass

theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : d.D (y.aux_sym_366 c) = d.D y := by
  unfold AuxNs273.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem aux_lem_11091 (aux_sym_10730 : A.AuxNs1526 y) (t : ℝ≥0) : ∃ y', A.AuxNs1526 y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, aux_sym_10033.AuxNs2652 y ρ → aux_sym_10033.AuxNs2652 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 (aux_sym_10730.smul t) one_pos
  refine ⟨_, ((aux_sym_10730.smul t).aux_decl_82 θ one_pos).aux_sym_366 (-θ), ?_, ?_,
    fun ρ h => aux_lem_31817 (h.aux_sym_7862.smul t) hθ⟩
  · rw [aux_eq_lem_9841, ← d.aux_sym_2338 t 0 y, aux_sym_6440.aux_eq_lem_6083]; exact hD
  refine (aux_sym_6440.dist_le_lem_143 (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [aux_sym_1852 A])
  · rw [aux_lem_25917, aux_sym_6440.aux_sym_3903]; exact aux_sym_6440.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [aux_sym_6440.aux_sym_3903, aux_lem_25917]
    exact aux_sym_6440.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem aux_lem_29105 {ρ : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y ρ) (a : ℝ≥0) :
    ∃ y', A.AuxNs1526 y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.aux_decl_133 a).aux_sym_2728 ≤ 2 ∧
      aux_sym_10033.AuxNs2652 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := aux_sym_1852 A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := aux_lem_25550 hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (aux_le_lem_169 hm hc.aux_sym_7862 n.cast_nonneg)
  set k := ⌊(y.aux_decl_133 n).aux_sym_181⌋
  have hk₁ := Int.floor_le (y.aux_decl_133 n).aux_sym_181
  have hk₂ := Int.lt_floor_add_one (y.aux_decl_133 n).aux_sym_181
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.aux_decl_133 n).aux_sym_366 (-k), (aux_sym_10730.aux_decl_133 n).aux_sym_366 _, ?_, ?_, ?_⟩
  · rw [aux_eq_lem_9841]; exact d.le_of_nnreal_lem_203 aux_sym_10730 n
  · have h₁ : dist ((y.aux_decl_133 n).aux_sym_366 (-k)) (y.aux_decl_133 n).aux_sym_2728 ≤ 1 := by
      rw [← aux_sym_6440.aux_eq_lem_14391 hm _ (-k), dist_eq_lem_154 hm, aux_sym_6440.aux_eq_lem_11344, hm, abs_le]
      constructor <;> linarith
    have h₂ := (aux_sym_6440.dist_le_lem_184 hm _ _).trans (dist_le_of_nnreal_lem_4 hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.aux_decl_133 n).aux_sym_366 (-k)) (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728,
      Nat.lt_floor_add_one (a : ℝ)]
  refine aux_sym_10033.AuxNs2652.aux_lem_33218 (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [aux_sym_6440.aux_sym_3903, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.aux_sym_7862.low _ (by linarith)
  · exact hc.aux_sym_7862.high _ (by linarith)

theorem aux_le_lem_10485 {C : ℝ} (hC : 0 ≤ C) (box : d.logDef_47 C) {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y)
    (aux_sym_403 : A.AuxNs1526 z) (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy)
    (aux_iff_lem_984.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.aux_sym_139 ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (aux_sym_279.aux_le_lem_7000 ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold AuxNs273.logSumDef_11 at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end AuxNs1028

end aux_sym_4249.AuxNs1028.AuxNs2793
