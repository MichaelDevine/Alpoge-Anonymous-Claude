module

public import Proofs.Measure.MeasureIntegralFilter2
public import Proofs.Measure.MeasureFilterDistEqZero2
public import Proofs.Measure.MeasureIntegrableIntegralDefs
public import Proofs.Measure.MeasurePolyFilter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2793
open aux_sym_10020

section Lattice
variable {L : Type*} [aux_sym_7861 L]

private theorem le_of_nnreal_lem_6 (x : aux_sym_6440 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.aux_decl_133 a ≤ (x.aux_decl_133 b).aux_sym_366 δ := fun c => by
  rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_7525]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem dist_le_of_nnreal_lem_4 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) (a b : ℝ≥0) : dist (x.aux_decl_133 a) (x.aux_decl_133 b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using aux_sym_6440.dist_le_lem_143 (abs_nonneg _) (le_of_nnreal_lem_6 x h₁ h₂) (le_of_nnreal_lem_6 x h₂ h₁)

theorem of_nnreal_lem_143 (a : ℝ≥0) : (0 : aux_sym_6440 L).aux_decl_133 a = 0 := (aux_sym_6440.aux_lem_2976.mono a.coe_nonneg).aux_eq_lem_10710

theorem dist_eq_lem_154 (hm : aux_sym_127 L = 1) (x : aux_sym_6440 L) : dist x x.aux_sym_2728 = |x.aux_sym_181| := by
  rw [dist_comm, aux_sym_6440.aux_sym_2728, aux_sym_6440.dist_eq_lem_42 hm, abs_neg]

theorem aux_le_lem_169 (hm : aux_sym_127 L = 1) {x : aux_sym_6440 L} {r : ℝ} (h : x.AuxNs381 r) (hr : 0 ≤ r) :
    |x.aux_sym_181| ≤ r := by
  have := aux_sym_6440.dist_le_lem_339 hm x 0
  rw [aux_sym_6440.aux_sym_8397, sub_zero] at this
  exact this.trans (h.aux_sym_9458 hr hm.le)
end Lattice

section AuxNs1832
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {y : M.F} {ρ : ℕ}

theorem aux_lem_25550 (h : aux_sym_10033.AuxNs2652 y ρ) (n : ℕ) : aux_sym_10033.AuxNs2652 (y.aux_decl_133 n) n := by
  refine .aux_lem_33218 (fun a => ?_) (aux_sym_6440.of_nnreal_lem_371 y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [aux_sym_6440.aux_sym_7525, NNReal.coe_natCast, low, high, ← h.1 a]

theorem aux_eq_lem_10710 (h : aux_sym_10033.AuxNs2652 y ρ) : y.aux_decl_133 ρ = y := aux_sym_6440.AuxNs381.aux_eq_lem_10710 h.aux_sym_7862

theorem aux_lem_31817 {r : ℝ} (h : y.AuxNs381 r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    aux_sym_10033.AuxNs2652 ((y.aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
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

theorem aux_lem_1490 {A : AuxStruct53 K} {y : A.M.F} (h : aux_sym_10033.AuxNs2652 y ρ) (g : aux_sym_4202 aux_sym_247) : aux_sym_10033.AuxNs2652 (A.aux_sym_192 g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (AuxStruct26.Hom.aux_eq_lem_15408 _),
    (congrArg _ h.2.2).trans (AuxStruct26.Hom.aux_sym_7875 _)⟩
end AuxNs1832

section AuxNs1028
variable {A : aux_sym_279} (d : AuxNs273 A) {y z : A.M.F}

theorem aux_sym_1852 (A : aux_sym_279) : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass

theorem aux_eq_lem_9841 (y : A.M.F) (c : ℝ) : d.D (y.aux_sym_366 c) = d.D y := by
  simpa using d.aux_sym_2338 1 c y

theorem aux_lem_11091 (aux_sym_10730 : A.AuxNs1526 y) (t : ℝ≥0) : ∃ y', A.AuxNs1526 y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, aux_sym_10033.AuxNs2652 y ρ → aux_sym_10033.AuxNs2652 y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.aux_lem_9704 (aux_sym_10730.smul t) one_pos
  refine ⟨((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ), ((aux_sym_10730.smul t).aux_decl_82 θ one_pos).aux_sym_366 _, ?_, ?_,
    fun ρ h => aux_lem_31817 (h.aux_sym_7862.smul t) hθ⟩
  · rw [aux_eq_lem_9841, ← d.aux_sym_2338 t 0 y, aux_sym_6440.aux_eq_lem_6083]
    exact hD
  · have shift := aux_sym_6440.dist_eq_lem_42 (aux_sym_1852 A) ((t • y).aux_decl_82 1 θ one_pos) (-θ)
    have round := aux_sym_6440.dist_le_lem_299 (θ := θ) one_pos (t • y)
    rw [aux_sym_1852, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).aux_decl_82 1 θ one_pos).aux_sym_366 (-θ)) ((t • y).aux_decl_82 1 θ one_pos) (t • y), hθ.2]

theorem aux_lem_29105 {ρ : ℕ} (aux_sym_10730 : A.AuxNs1526 y) (hy : aux_sym_10033.AuxNs2652 y ρ) (a : ℝ≥0) : ∃ y', A.AuxNs1526 y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.aux_decl_133 a).aux_sym_2728 ≤ 2 ∧ aux_sym_10033.AuxNs2652 y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := aux_sym_1852 A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.aux_decl_133 n).aux_sym_181
  have mean : |m| ≤ n := aux_le_lem_169 hm (aux_sym_6440.of_nnreal_lem_371 y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ), (aux_sym_10730.aux_decl_133 n).aux_sym_366 _, ?_, ?_,
    ((aux_lem_25550 hy n).aux_sym_366 _).aux_sym_224 ?_⟩
  · rw [aux_eq_lem_9841]
    exact d.le_of_nnreal_lem_203 aux_sym_10730 n
  · have shift : dist ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 ≤ 1 := by
      have e : (y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ) = (y.aux_decl_133 n).aux_sym_2728.aux_sym_366 (⌈-m⌉ + m) := by
        rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_eq_lem_752]; congr 1; ring
      rw [e, aux_sym_6440.dist_eq_lem_42 hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728 ≤ 1 := by
      refine (aux_sym_6440.dist_le_lem_184 hm _ _).trans ((dist_le_of_nnreal_lem_4 hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.aux_decl_133 n).aux_sym_366 (⌈-m⌉ : ℤ)) (y.aux_decl_133 n).aux_sym_2728 (y.aux_decl_133 a).aux_sym_2728]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem aux_le_lem_10485 {C : ℝ} (hC : 0 ≤ C) (box : d.logDef_47 C) {r : ℕ} (hr : 1 ≤ r) (aux_sym_10730 : A.AuxNs1526 y) (aux_sym_403 : A.AuxNs1526 z)
    (hy : aux_sym_10033.AuxNs2652 y r) (hz : aux_sym_10033.AuxNs2652 z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.log_le_lem_594 (aux_sym_279.AuxNs3.triv A) box one_pos hr' aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 hy) (aux_iff_lem_984.2 hz)
  simp only [d.aux_eq_lem_2290, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end AuxNs1028

end aux_sym_4249.AuxNs1028.AuxNs2793
