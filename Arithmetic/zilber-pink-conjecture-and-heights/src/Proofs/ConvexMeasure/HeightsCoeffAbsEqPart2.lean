module
public import Proofs.ConvexMeasure.HeightsSchemeEq284Part2
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

namespace ConvexMeasureNs2052
variable (R : ConvexMeasureNs2052)
def coeff_abs_eq_zero_lem (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def rho (i : ℕ) : ℕ := ⌈R.coeff_abs_eq_zero_lem i ^ 3⌉₊
theorem convex_measure_eventually_lem_104 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.coeff_abs_eq_zero_lem i :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.matrix_eq_zero_lem_168.mono_left R.hU)).eventually_ge_atTop c
theorem convex_measure_eventually_lem_160 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.coeff_abs_eq_zero_lem i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.coeff_abs_eq_zero_lem i ^ 2 := by
  filter_upwards [(R.matrix_eq_zero_lem_168.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [coeff_abs_eq_zero_lem, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem convex_measure_eventually_lem_126 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.rho i ∧ R.coeff_abs_eq_zero_lem i ^ 3 ≤ R.rho i ∧ (R.rho i : ℝ) ≤ 2 * R.coeff_abs_eq_zero_lem i ^ 3 := by
  filter_upwards [R.convex_measure_eventually_lem_104 1] with i h
  have h3 : 1 ≤ R.coeff_abs_eq_zero_lem i ^ 3 := one_le_pow₀ h
  simp only [rho]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.coeff_abs_eq_zero_lem i ^ 3)]
end ConvexMeasureNs2052

theorem convex_measure_le_lem_2408 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem convex_measure_le_lem_1124 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_le_hyp_604 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : IsLogPrimeSumExistsPred2 d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have matrixLinearDef_900 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_step_hyp_36044 : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have matrix_linear_lt_lem_352 : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left matrixLinearDef_900 (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold IsLogPrimeSumExistsPred2
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem tendsto_log_eventually_lem_10 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.coeff_abs_eq_zero_lem i := by
  filter_upwards [R.hU S.convex_measure_le_lem_2478, R.hU S.exp_le_lem_62] with i h h'
  exact ⟨h, h'⟩
theorem tendsto_eq_lem_42 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_eventually_lem_44.mono_left R.hU)

def ConvexMeasureNs408 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (k * R.rho i) ∧ S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem convex_measure_eq_lem_4348 (h : S.ConvexMeasureNs1540 y) : S.ConvexMeasureNs408 1 y := by
  obtain ⟨ρ, convexMeasureDef_462, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.convex_measure_eventually_lem_160, R.convex_measure_eventually_lem_126, S.tendsto_log_eventually_lem_10, R.convex_measure_eventually_lem_104 1, R.convex_measure_eventually_lem_104 c,
    R.convex_measure_eventually_lem_104 c'] with i hi hi' ⟨matrix_eq_zero_lem_168, hJ'⟩ ⟨_, matrix_linear_le_lem_238, _⟩ ⟨_, hl⟩ t1 prod_eq_of_matrix_sum_lem h_step_hyp_60830
  refine ⟨h.fin i, (convexMeasureDef_462 i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.rho i := hi.trans ((convex_measure_le_lem_2408 prod_eq_of_matrix_sum_lem t1 (by norm_num : 2 < 3)).trans matrix_linear_le_lem_238)
    have : ρ i ≤ R.rho i := by exact_mod_cast this
    omega
  · rw [matrix_eq_zero_lem_168, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.coeff_abs_eq_zero_lem i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.coeff_abs_eq_zero_lem i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.coeff_abs_eq_zero_lem i ^ 2 * R.coeff_abs_eq_zero_lem i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.coeff_abs_eq_zero_lem i ^ 22 := by ring
      _ ≤ R.coeff_abs_eq_zero_lem i ^ (22 + 1) := convex_measure_le_lem_2408 h_step_hyp_60830 t1 (by norm_num)

theorem ConvexMeasureNs408.box (h : S.ConvexMeasureNs408 1 y) (h' : S.ConvexMeasureNs408 1 z) : S.ConvexMeasureNs408 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.convex_measure_eventually_lem_126, R.convex_measure_eventually_lem_104 3, R.convex_measure_eventually_lem_104 (8 * S.c₀)]
    with i ⟨polynomial_rings_eq_lem_7266, ly, matrix_exists_lem_224⟩ ⟨abelianHeightsDef_16, mvpolyPolyDef_976, mvpoly_poly_tot_deg_le_lem_236⟩ ⟨r1, _, r2⟩ matrix_linear_le_lem_2088 prod_eq_of_matrix_sum_lem
  rw [one_mul] at ly mvpolyPolyDef_976
  have t1 : (1 : ℝ) ≤ R.coeff_abs_eq_zero_lem i := by linarith
  have h_eq_hyp_404 : (1 : ℝ) ≤ R.rho i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨polynomial_rings_eq_lem_7266.box abelianHeightsDef_16, by rw [two_mul]; exact ly.box mvpolyPolyDef_976, ?_⟩
  have main := S.d.log_le_lem_1104 (MatrixLinearNs110.ConvexMeasureNs.triv _) S.hA.box one_pos h_eq_hyp_404 polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (convex_measure_iff_lem_166.2 ly)
    (convex_measure_iff_lem_166.2 mvpolyPolyDef_976)
  simp only [ConvexMeasureNs62.convex_measure_eq_zero_lem_158, div_one] at main
  have matrixLinearDef_900 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.rho i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.rho i))
  have sq : (R.rho i : ℝ) ^ 2 ≤ 4 * R.coeff_abs_eq_zero_lem i ^ 6 := by nlinarith
  calc _ ≤ R.coeff_abs_eq_zero_lem i ^ (22 + 1) + R.coeff_abs_eq_zero_lem i ^ (22 + 1) + S.c₀ * R.rho i * (2 * R.rho i) := by linarith
    _ = 2 * R.coeff_abs_eq_zero_lem i ^ 23 + 2 * S.c₀ * (R.rho i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.coeff_abs_eq_zero_lem i ^ 23 + 8 * S.c₀ * R.coeff_abs_eq_zero_lem i ^ 6 := by nlinarith
    _ ≤ 2 * R.coeff_abs_eq_zero_lem i ^ 23 + R.coeff_abs_eq_zero_lem i ^ 23 := by gcongr; exact convex_measure_le_lem_2408 prod_eq_of_matrix_sum_lem t1 (by norm_num)
    _ ≤ R.coeff_abs_eq_zero_lem i * R.coeff_abs_eq_zero_lem i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.coeff_abs_eq_zero_lem i)   23]
    _ = R.coeff_abs_eq_zero_lem i ^ (22 + 2) := by ring

theorem convex_measure_eventually_lem_146 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (3 * R.rho i) ∧
      S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (z i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z i) (3 * R.rho i) ∧ S.d.D (z i) ≤ R.coeff_abs_eq_zero_lem i ^ 60) :
    ∀ᶠ p in R.primeDef_32, dist (S.A.primeDef_126 p.2 (y p.1 ⊞₂ z p.1)) (S.A.primeDef_126 p.2 (y p.1) ⊞₂ S.A.primeDef_126 p.2 (z p.1)) ≤ 1 := by
  refine (convex_measure_eventually_lem_20 (ρ := fun i => 3 * R.rho i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.convex_measure_eventually_lem_160, R.convex_measure_eventually_lem_126, R.convex_measure_eventually_lem_104 6]
    with i ⟨polynomial_rings_eq_lem_7266, ly, matrix_exists_lem_224⟩ ⟨abelianHeightsDef_16, mvpolyPolyDef_976, mvpoly_poly_tot_deg_le_lem_236⟩ ⟨matrix_eq_zero_lem_168, _⟩ ⟨r1, _, r2⟩ matrix_linear_prop_lem_1706
  have t1 : (1 : ℝ) ≤ R.coeff_abs_eq_zero_lem i := by linarith
  have CoreArithmeticNs2978 : R.J i ^ 3 = R.coeff_abs_eq_zero_lem i ^ 60 := by rw [matrix_eq_zero_lem_168, ← pow_mul]
  refine ⟨polynomial_rings_eq_lem_7266, abelianHeightsDef_16, ly, mvpolyPolyDef_976, by omega, ?_, CoreArithmeticNs2978 ▸ matrix_exists_lem_224, CoreArithmeticNs2978 ▸ mvpoly_poly_tot_deg_le_lem_236⟩
  push_cast
  calc 3 * (R.rho i : ℝ) ≤ 6 * R.coeff_abs_eq_zero_lem i ^ 3 := by linarith
    _ ≤ R.coeff_abs_eq_zero_lem i ^ 4 := convex_measure_le_lem_2408 matrix_linear_prop_lem_1706 t1 (by norm_num)
    _ ≤ R.coeff_abs_eq_zero_lem i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := matrix_eq_zero_lem_168.symm

theorem ConvexMeasureNs408.tendsto_norm_exists_lem (h : S.ConvexMeasureNs408 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (3 * R.rho i) ∧
    S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ 60 := by
  filter_upwards [h, R.convex_measure_eventually_lem_104 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem convex_measure_eventually_lem_36 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.ConvexMeasureNs408 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (primeDef_176 S.A (y · i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (primeDef_176 S.A (y · i)) (3 * (k * R.rho i)) ∧
      S.d.D (primeDef_176 S.A (y · i)) ≤ R.coeff_abs_eq_zero_lem i ^ 60) ∧
    ∀ᶠ p in R.primeDef_32, dist (S.A.primeDef_126 p.2 (primeDef_176 S.A (y · p.1))) (primeDef_274 S.A p.2 fun v => S.A.primeDef_126 p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.ConvexMeasureReductionNs2 (y v i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y v i) (k * R.rho i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ IsLogPrimeSumExistsPred2 S.d S.c₀ (y · i) (k * R.rho i)) ∧
      ∀ P, dist (S.A.primeDef_126 P (primeDef_176 S.A (y · i))) (primeDef_274 S.A P fun v => S.A.primeDef_126 P (y v i)) ^ 2 ≤
        12 * ((k * R.rho i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.ConvexMeasureReductionNs2 (y v i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y v i) (k * R.rho i)
    · obtain ⟨-, -, -, err, e0, sum_eq_lem_1098, core_arithmetic_exists_lem_920⟩ := log_prime_sum_le_lem_32 S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨sum_eq_lem_1098, core_arithmetic_exists_lem_920⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.ConvexMeasureReductionNs2 (y v i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y v i) (k * R.rho i)) ∧
      IsLogPrimeSumExistsPred2 S.d S.c₀ (y · i) (k * R.rho i) ≤ R.coeff_abs_eq_zero_lem i ^ 60 ∧
      12 * ((k * R.rho i : ℕ) : ℝ) ≤ R.coeff_abs_eq_zero_lem i ^ 40 ∧
      R.J i = R.coeff_abs_eq_zero_lem i ^ 20 ∧ 1 ≤ R.coeff_abs_eq_zero_lem i := by
    filter_upwards [Filter.eventually_all.2 h, R.convex_measure_eventually_lem_126, R.convex_measure_eventually_lem_160, R.convex_measure_eventually_lem_104 13,
      R.convex_measure_eventually_lem_104 (5 * S.c₀), R.convex_measure_eventually_lem_104 48] with i core_arithmetic_eq_lem_15176 ⟨_, _, r2⟩ ⟨matrix_eq_zero_lem_168, _⟩ h_step_hyp_7428 prod_eq_of_matrix_sum_lem h_step_hyp_16590
    have t1 : (1 : ℝ) ≤ R.coeff_abs_eq_zero_lem i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h_le_hyp_5524 : ((k * R.rho i : ℕ) : ℝ) ≤ 4 * R.coeff_abs_eq_zero_lem i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.rho i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(core_arithmetic_eq_lem_15176 v).1, (core_arithmetic_eq_lem_15176 v).2.1⟩, convex_measure_le_lem_1124 S.hA.nonneg h_step_hyp_7428 prod_eq_of_matrix_sum_lem h_le_hyp_5524 fun v =>
      (core_arithmetic_eq_lem_15176 v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, matrix_eq_zero_lem_168, t1⟩
    calc 12 * ((k * R.rho i : ℕ) : ℝ) ≤ 48 * R.coeff_abs_eq_zero_lem i ^ 3 := by linarith
      _ ≤ R.coeff_abs_eq_zero_lem i ^ 4 := convex_measure_le_lem_2408 h_step_hyp_16590 t1 (by norm_num)
      _ ≤ R.coeff_abs_eq_zero_lem i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := log_prime_sum_le_lem_32 S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.convex_measure_eventually_of_log_prime_lem err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, matrix_eq_zero_lem_168, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.coeff_abs_eq_zero_lem i ^ 60 := hb
      _ ≤ R.coeff_abs_eq_zero_lem i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [matrix_eq_zero_lem_168, ← pow_mul])
  filter_upwards [small, R.tendsto_eventually_lem_6.eventually good] with p hp ⟨hg, _, h12, matrix_eq_zero_lem_168, t1⟩
  have core_arithmetic_ne_zero_lem_178 : R.coeff_abs_eq_zero_lem p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.rho p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.coeff_abs_eq_zero_lem p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [matrix_eq_zero_lem_168, ← pow_mul]; field_simp

variable (S) in
theorem convex_measure_eventually_lem_24 (c : ℝ) : (fun _ => c) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_eq_lem_42.comp R.tendsto_eventually_lem_6)))
theorem convex_measure_eq_lem_6094 {w w' : S.WittSubspaceNs26} (h : ∀ᶠ p in R.primeDef_32, dist (w p) (w' p) ≤ 1) : S.MatrixLinearExpansionNs w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (convex_measure_eventually_lem_24 S 1)

theorem core_arithmetic_eq_lem_4860 (y : Fin 3 → S.A.M.F) : S.det_eq_lem_342 (y 0) (y 1) (y 2) = primeDef_176 S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold ConvexMeasureNs30.det_eq_lem_342
  rw [e]
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
