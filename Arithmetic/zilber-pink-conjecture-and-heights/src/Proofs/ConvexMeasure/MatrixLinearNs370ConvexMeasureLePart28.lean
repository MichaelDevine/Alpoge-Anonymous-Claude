module

public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ}

private theorem convex_measure_le_lem_3150 (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in val_eq_lem_8, 0 < s.convexMeasureDef_126 (c + 1) ∧ k * s.convexMeasureDef_126 (c + 1) ≤ s.convexMeasureDef_126 c ∧ s.convexMeasureDef_126 c ≤ 1 := by
  filter_upwards [convex_measure_eventually_lem_106 k 0 c, convex_measure_eventually_lem_46 1, convex_measure_lt_lem_288] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem convex_measure_le_of_log_prime_lem_2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => s.lam ^ b * f p.1 ≤ s.convexMeasureDef_126 c ^ 2 := by
  filter_upwards [convex_measure_le_lem_436 h₀, convex_measure_le_lem_3066 2 (b + 3 * c), convex_measure_eventually_lem_42 1, convex_measure_eventually_lem_46 1, convex_measure_lt_lem_288]
    with s hn matrix_eq_zero_lem_168 hJ1 val_fld_1682 ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.convexMeasureDef_126 c * s.convexMeasureDef_126 c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.convexMeasureDef_126, inv_pow]; field_simp; ring
  refine ConvexMeasureNs2124.convex_measure_prop_of_log_prime_lem (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (matrix_eq_zero_lem_168.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.convexMeasureDef_126 c * s.convexMeasureDef_126 c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.convexMeasureDef_126 c * s.convexMeasureDef_126 c ^ 2)
  rw [← hx]
  linarith
private theorem submodule_le_of_witt_mvpoly_lem {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), convex_measure_eq_lem_7224 b x c x, dist_self x]
variable (hA : IsLogLePred30 d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem convex_measure_exists_lem_432 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 →
    norm_integral_eq_of_measurable_lem (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_lem_368 (c + 1), convex_measure_eventually_lem_10 400, convex_measure_le_lem_3816 1 2, convex_measure_le_lem_3816 (2 * C) 1, convex_measure_le_lem_3150 2 c,
    convex_measure_eventually_lem_46 1] with s h_step_hyp_26082 ht polynomial_rings_mem_of_mvpoly_poly_lem_170 h_ne_zero_hyp_908 ⟨hδ, h2, h1⟩ val_fld_1682 x hx hn
  have hC := hA.nonneg
  have core_arithmetic_le_lem_1142 := convex_measure_eq_zero_lem_728 (A.F x)
  have hn' : norm_integral_eq_of_measurable_lem (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := h_step_hyp_26082 (A.F x) a (convex_measure_eq_lem_3174 hx)
    (by linarith [le_self_pow₀ (n := c + 1) val_fld_1682 (by omega)])
    (calc 10 * √s.t * norm_integral_eq_of_measurable_lem (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.coreArithmeticDef_2316 x _ 0 hδ a hx
  have hr := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) hδ (A.F x)
  rw [convex_measure_eq_lem_2252 A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).convex_measure_prop_lem _ 0 hδ
  have l := (FilteredRingGrading.abs_integral_eq_lem_10 a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := abs_le_lem_1176 (convex_measure_eq_lem_2252 A) (y.convex_measure_le_lem_8 a) (A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 hx).1
  have hy : dist (y.convex_measure_le_lem_8 a) (A.F x) ≤ 2 * s.convexMeasureDef_126 (c + 1) := by
    linarith [dist_triangle (y.convex_measure_le_lem_8 a) ((A.F x).convex_measure_le_lem_8 a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).convex_measure_le_lem_8 a)]
  refine ⟨_, (IsRat.matrix_linear_eq_lem_3254 hA fin (convex_measure_eq_lem_1712 a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem convex_measure_exists_lem_56 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ {Γ : Type} (Z : towerBound → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) ≤ s.convexMeasureDef_126 c := by
  exact ⟨1, (convex_measure_exists_lem_432 hA c).mono fun s hs _ Z IsConvexMeasureExistsPred82 hH =>
    hs _ (convex_measure_eq_lem_3392 IsConvexMeasureExistsPred82) ((convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) IsConvexMeasureExistsPred82).trans_le hH)⟩
theorem convex_measure_exists_lem_290 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ I : Finset CombinatoricsGraphNs16, H (IsPrimeLePred116 I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (convexMeasureDef_424 A.toConvexMeasureNs210 I) ≤ s.convexMeasureDef_126 c := by
  exact ⟨1, (convex_measure_exists_lem_432 hA c).mono fun s hs I hI =>
    hs _ (convex_measure_eq_lem_3806 I) ((convex_measure_eq_lem_1878 (W := A.toConvexMeasureNs210) I).2.trans_le hI)⟩
include h₀
private theorem convex_measure_eq_lem_5538 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.convexMeasureDef_126 (c + 1) ∧ dist z' z ≤ 2 * s.convexMeasureDef_126 (c + 1) ∧ A.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧
      ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * s.convexMeasureDef_126 (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 (c + 1)) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 (y' ⊞₂ z')) (A.primeDef_126 p.1 y' ⊞₂ A.primeDef_126 p.1 z') ≤ s.convexMeasureDef_126 (c + 1) ∧
        dist y' z' ≤ dist (A.primeDef_126 p.1 y') (A.primeDef_126 p.1 z') + s.convexMeasureDef_126 (c + 1) := by
  filter_upwards [convex_measure_le_of_log_prime_lem_2 h₀ (c + 1) (c + 1), convex_measure_eventually_lem_46 (18 * C + 24), convex_measure_le_lem_3066 1 (3 * c + 2),
    convex_measure_eventually_lem_42 2, convex_measure_le_lem_3150 1 c] with s hM hl matrix_eq_zero_lem_168 hJ2 ⟨hδ, h1, h_eq_hyp_8490⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have val_fld_1682 : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ val_fld_1682
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, fin, IsMatrixLinearLePred72, hD, linear_recurrence_eq_lem_96, fs, hf⟩ :=
    log_prime_sum_exists_lem hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.convexMeasureDef_126 (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.convexMeasureDef_126, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have val_fld_5744 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, fin, IsMatrixLinearLePred72, hD.trans (by linarith), (hM f linear_recurrence_eq_lem_96 fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have h_eq_hyp_32 := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (linear_recurrence_eq_lem_96 p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans h_eq_hyp_32),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.primeDef_126 p.1 y') (y := A.primeDef_126
      p.1 z')]⟩
theorem convex_measure_le_lem_2242 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (A.primeDef_126 p.1 y ⊞₂ A.primeDef_126 p.1 z)
        ≤ s.convexMeasureDef_126 c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [convex_measure_eq_lem_5538 hA h₀ c, convex_measure_le_lem_3150 9 c] with s hs ⟨hδ, h_eq_hyp_32, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, fin, IsMatrixLinearLePred72, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').integrable_integral_eq_of_tendsto_lem| ≤ 4 * s.convexMeasureDef_126 (c + 1) := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062]
    linarith [abs_add_le y'.integrable_integral_eq_of_tendsto_lem z'.integrable_integral_eq_of_tendsto_lem, (abs_le_lem_1176 (convex_measure_eq_lem_2252 A) y' hy.mean).2,
      (abs_le_lem_1176 (convex_measure_eq_lem_2252 A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y' ⊞₂ z') ≤ 4 * s.convexMeasureDef_126 (c + 1) :=
    ((FilteredRingGrading.sqrt_abs_le_lem_10 (convex_measure_eq_lem_2252 A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.matrix_linear_eq_lem_3254 hA fin IsMatrixLinearLePred72).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').matrix_linear_eq_lem_3254 (y' ⊞₂ z') (y ⊞₂ z), convex_measure_eq_lem_7224 y' z' y z]
  · refine (dist_triangle4 _ (A.primeDef_126 p.1 (y' ⊞₂ z')) (A.primeDef_126 p.1 y' ⊞₂ A.primeDef_126 p.1 z') _).trans ?_
    linarith [hp.1, (convex_measure_le_lem_2554 p.1 _ _).trans sh, (convex_measure_eq_lem_7224 _ _ _ _).trans
      (add_le_add ((convex_measure_le_lem_2554 p.1 _ _).trans matrix_exists_lem_224) ((convex_measure_le_lem_2554 p.1 _ _).trans mvpoly_poly_tot_deg_le_lem_236))]
private theorem convex_measure_le_lem_4308 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (abs_eq_zero_lem_246 u N) ≤ N * s.convexMeasureDef_126 (2 * c + 1) ∧
      ConvexMeasureNs2124 (N * s.convexMeasureDef_126 (2 * c + 1)) fun p : PolynomialRingsNs922 C₀ s.J =>
        dist (A.primeDef_126 p.1 w) (abs_eq_zero_lem_246 (fun i => A.primeDef_126 p.1 (u i)) N) ≤ N * s.convexMeasureDef_126 (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := convex_measure_le_lem_2242 hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_eventually_lem_46 2, convex_measure_le_lem_3066 4 c, convex_measure_le_lem_3066 2 (c + C'), convex_measure_eventually_lem_42 1] with s hs hl val_fld_6672 hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have val_fld_5744 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.mvpoly_poly_eq_lem_20 hA), (by simp [abs_eq_zero_lem_246]),
      ConvexMeasureNs2124.core_arithmetic_eq_lem_180 (by simp) fun p => ?_⟩
    simp only [abs_eq_zero_lem_246, Nat.cast_zero, zero_mul]
    exact ((convex_measure_eq_lem_1674 p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, abs_lt_lem_58, submodule_eq_lem_196⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have h_step_hyp_14068 : 0 ≤ R := hu'.range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
    have hB0 : 0 ≤ B := (d.convex_measure_eq_zero_lem_348 hu'.fin).trans hu'.ht
    obtain ⟨w', hw', h_step_hyp_35186, h_step_hyp_27342⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right val_fld_6672 (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (h_step_hyp_27342.core_arithmetic_eq_lem_264 submodule_eq_lem_196).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [abs_eq_zero_lem_246] <;> push_cast
    · linarith [submodule_le_of_witt_mvpoly_lem h_step_hyp_35186 abs_lt_lem_58]
    · linarith [submodule_le_of_witt_mvpoly_lem hp.1 hp.2]
theorem convex_measure_le_lem_1316 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (convexMeasureDef_132 u N) ≤ s.convexMeasureDef_126 c ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist (A.primeDef_126 p.1 w) (convexMeasureDef_132 (fun i => A.primeDef_126 p.1 (u i)) N) ≤
        s.convexMeasureDef_126 c := by
  obtain ⟨C', hC'⟩ := convex_measure_le_lem_4308 hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_eventually_lem_106 1 c c, convex_measure_lt_lem_288] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu h_eq_hyp_2344
    hR hB
  obtain ⟨w, hw, abs_lt_lem_58, submodule_eq_lem_196⟩ := hs u N R B hu h_eq_hyp_2344 hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.convexMeasureDef_126 (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.convexMeasureDef_126 c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).trans_le (sc _ abs_lt_lem_58),
    submodule_eq_lem_196.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
  exact (CoreArithmeticNs3666.convex_measure_eq_zero_lem _ _ _).trans_le (sc _ hp)
theorem convex_measure_le_lem_290 (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => dist y z ≤ dist (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 z) + s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_eq_lem_5538 hA h₀ c, convex_measure_le_lem_3150 9 c] with s hs ⟨hδ, h_eq_hyp_32, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', convex_measure_le_lem_2554 p.1 y' y,
    convex_measure_le_lem_2554 p.1 z z', dist_triangle4 (A.primeDef_126 p.1 y') (A.primeDef_126 p.1 y) (A.primeDef_126 p.1 z) (A.primeDef_126 p.1 z')]
theorem convex_measure_le_of_log_sum_lem (c : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k), (E.PolynomialRingsNs1248 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ E' : ConvexMeasureNs2026.Data2 (A.res p.1).M k, E.ArtinGaloisNs1788 p.1 E' →
      ∀ x : ℤ × ℤ, E'.MatrixLinearNs2764 (x.1, x.2) →
      dist (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef x))) (E'.convex_measure_eq_lem_120 (x.1, x.2)) ≤ s.convexMeasureDef_126 c := by
  filter_upwards [convex_measure_le_of_log_prime_lem_2 h₀ (c + 1) c, convex_measure_eventually_lem_46 4, convex_measure_le_lem_3066 4 c, convex_measure_le_lem_3066 (4 * C) (4 * c), convex_measure_eventually_lem_42 2,
    convex_measure_lt_lem_288] with s hM hl matrix_eq_zero_lem_168 hJC hJ2 ⟨_, _, hti, _⟩ k E hR diff_on_diff_exists_lem_8 hD
  obtain ⟨IsSumPrimeExistsPred2, e0, sum_eq_lem_1098, coreArithmeticDef_1504⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM IsSumPrimeExistsPred2 e0 fun T => (sum_eq_lem_1098 T).trans ?_).mono le_rfl fun p hp E' h_exp_le_hyp_114 x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((coreArithmeticDef_1504 p.1 E' h_exp_le_hyp_114).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.PolynomialRingsNs1248 : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.PolynomialRingsNs1248 : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end PlacedTensorLiouville.MatrixLinearNs370
