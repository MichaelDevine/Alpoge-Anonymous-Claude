module

public import Proofs.ConvexMeasure.HeightsSchemeEq284
public import Proofs.ConvexMeasure.HeightsWittSubspaceNs26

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
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_abs_eventually_lem_2).eventually_ge_atTop c
theorem convex_measure_eventually_lem_160 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.coeff_abs_eq_zero_lem i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.coeff_abs_eq_zero_lem i ^ 2 := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i h
  constructor
  · rw [coeff_abs_eq_zero_lem, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [coeff_abs_eq_zero_lem, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem convex_measure_eventually_lem_126 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.rho i ∧ R.coeff_abs_eq_zero_lem i ^ 3 ≤ R.rho i ∧ (R.rho i : ℝ) ≤ 2 * R.coeff_abs_eq_zero_lem i ^ 3 := by
  filter_upwards [R.convex_measure_eventually_lem_104 1] with i h
  have h₁ : 1 ≤ R.coeff_abs_eq_zero_lem i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end ConvexMeasureNs2052

theorem convex_measure_le_lem_2408 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem convex_measure_le_lem_1124 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_le_hyp_604 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : IsLogPrimeSumExistsPred2 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := convex_measure_le_lem_2408 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have matrixLinearDef_900 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have matrix_linear_eventually_lem_94 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc IsLogPrimeSumExistsPred2 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := convex_measure_le_lem_2408 h_le_hyp_604 t1 (by norm_num)

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)
theorem tendsto_log_eventually_lem_10 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.coeff_abs_eq_zero_lem i :=
  (S.convex_measure_le_lem_2478.and S.exp_le_lem_62).filter_mono R.hU
theorem tendsto_eq_lem_42 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_eventually_lem_44).mono_left R.hU

def ConvexMeasureNs408 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (k * R.rho i) ∧ S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem convex_measure_eq_lem_4348 (h : S.ConvexMeasureNs1540 y) : S.ConvexMeasureNs408 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.convex_measure_eventually_lem_104 c, R.convex_measure_eventually_lem_104 (max c' 0), R.convex_measure_eventually_lem_104 1, R.convex_measure_eventually_lem_160, R.convex_measure_eventually_lem_126, S.tendsto_log_eventually_lem_10] with
    i hc hc' prod_eq_of_matrix_sum_lem h_step_hyp_60830 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((convex_measure_le_lem_2408 prod_eq_of_matrix_sum_lem t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.coeff_abs_eq_zero_lem i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.coeff_abs_eq_zero_lem i ^ 2 * R.coeff_abs_eq_zero_lem i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.coeff_abs_eq_zero_lem i ^ 22 := by ring
      _ ≤ _ := convex_measure_le_lem_2408 h_step_hyp_60830 t1 (by norm_num)

theorem ConvexMeasureNs408.box (h : S.ConvexMeasureNs408 1 y) (h' : S.ConvexMeasureNs408 1 z) : S.ConvexMeasureNs408 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.convex_measure_eventually_lem_104 (2 + 8 * S.c₀), R.convex_measure_eventually_lem_104 1, R.convex_measure_eventually_lem_126] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ prod_eq_of_matrix_sum_lem t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.rho i) ▸ r.box r', ?_⟩
  have box := S.d.log_le_lem_1104 (MatrixLinearNs110.ConvexMeasureNs.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (convex_measure_iff_lem_166.2 r) (convex_measure_iff_lem_166.2 r')
  simp only [ConvexMeasureNs62.convex_measure_eq_zero_lem_158, div_one] at box
  have c0 := S.hA.nonneg
  have matrixLinearDef_900 : Real.log (2 * R.rho i) ≤ 4 * R.coeff_abs_eq_zero_lem i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.coeff_abs_eq_zero_lem i ^ 23 + R.coeff_abs_eq_zero_lem i ^ 23 + S.c₀ * (2 * R.coeff_abs_eq_zero_lem i ^ 3) * (4 * R.coeff_abs_eq_zero_lem i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left matrixLinearDef_900 (by positivity)).trans ?_
        gcongr
    _ = 2 * R.coeff_abs_eq_zero_lem i ^ 23 + 8 * S.c₀ * R.coeff_abs_eq_zero_lem i ^ 6 := by ring
    _ ≤ 2 * R.coeff_abs_eq_zero_lem i ^ 23 + 8 * S.c₀ * R.coeff_abs_eq_zero_lem i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.coeff_abs_eq_zero_lem i ^ 23 := by ring
    _ ≤ _ := convex_measure_le_lem_2408 prod_eq_of_matrix_sum_lem t1 (by norm_num)

theorem convex_measure_eventually_lem_146 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (3 * R.rho i) ∧
      S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (z i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (z i) (3 * R.rho i) ∧ S.d.D (z i) ≤ R.coeff_abs_eq_zero_lem i ^ 60) :
    ∀ᶠ p in R.primeDef_32, dist (S.A.primeDef_126 p.2 (y p.1 ⊞₂ z p.1)) (S.A.primeDef_126 p.2 (y p.1) ⊞₂ S.A.primeDef_126 p.2 (z p.1)) ≤ 1 := by
  refine (convex_measure_eventually_lem_20 (ρ := fun i => 3 * R.rho i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.convex_measure_eventually_lem_104 6, R.convex_measure_eventually_lem_160, R.convex_measure_eventually_lem_126] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ matrix_linear_prop_lem_1706 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.coeff_abs_eq_zero_lem i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := convex_measure_le_lem_2408 matrix_linear_prop_lem_1706 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem ConvexMeasureNs408.tendsto_norm_exists_lem (h : S.ConvexMeasureNs408 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (y i) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (3 * R.rho i) ∧
    S.d.D (y i) ≤ R.coeff_abs_eq_zero_lem i ^ 60 := by
  filter_upwards [h, R.convex_measure_eventually_lem_104 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem convex_measure_eventually_lem_36 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.ConvexMeasureNs408 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.ConvexMeasureReductionNs2 (primeDef_176 S.A (y · i)) ∧ ConvexMeasureNs2026.ConvexMeasureNs836 (primeDef_176 S.A (y · i)) (3 * (k * R.rho i)) ∧
      S.d.D (primeDef_176 S.A (y · i)) ≤ R.coeff_abs_eq_zero_lem i ^ 60) ∧
    ∀ᶠ p in R.primeDef_32, dist (S.A.primeDef_126 p.2 (primeDef_176 S.A (y · p.1))) (primeDef_274 S.A p.2 fun v => S.A.primeDef_126 p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.rho i : ℕ) : ℝ) ≤ 4 * R.coeff_abs_eq_zero_lem i ^ 3 := by
    filter_upwards [R.convex_measure_eventually_lem_126] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.rho i ≤ 2 * R.rho i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), IsLogPrimeSumExistsPred2 S.d S.c₀ (y · i) (k * R.rho i) ≤ R.coeff_abs_eq_zero_lem i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.convex_measure_eventually_lem_104 13, R.convex_measure_eventually_lem_104 (5 * S.c₀)] with i h r t₁ t₂
    exact convex_measure_le_lem_1124 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => log_prime_sum_le_lem_32 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, h_sum_hyp_8⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.convex_measure_eventually_of_log_prime_lem err (h_sum_hyp_8.mono fun i h => h.1) (by
    filter_upwards [h_sum_hyp_8, β, R.convex_measure_eventually_lem_104 1, R.convex_measure_eventually_lem_160] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendsto_eventually_lem_6.eventually (h_sum_hyp_8.and (range.and ((R.convex_measure_eventually_lem_104 48).and R.convex_measure_eventually_lem_160)))] with
    p hp ⟨h, r, t, e, _⟩
  have submoduleDef_184 : 0 < R.coeff_abs_eq_zero_lem p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.rho p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.coeff_abs_eq_zero_lem p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.coeff_abs_eq_zero_lem p.1 ^ 3 / R.coeff_abs_eq_zero_lem p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (convex_measure_le_lem_2408 t (by linarith) (by norm_num))

variable (S) in
theorem convex_measure_eventually_lem_24 (c : ℝ) : (fun _ => c) =o[R.primeDef_32] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_eq_lem_42.comp R.tendsto_eventually_lem_6)))
theorem convex_measure_eq_lem_6094 {w w' : S.WittSubspaceNs26} (h : ∀ᶠ p in R.primeDef_32, dist (w p) (w' p) ≤ 1) : S.MatrixLinearExpansionNs w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.convex_measure_eventually_lem_24 1)

theorem core_arithmetic_eq_lem_4860 (y : Fin 3 → S.A.M.F) : S.det_eq_lem_342 (y 0) (y 1) (y 2) = primeDef_176 S.A y := by
  rw [det_eq_lem_342]
  congr
  funext v
  fin_cases v <;> rfl
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
