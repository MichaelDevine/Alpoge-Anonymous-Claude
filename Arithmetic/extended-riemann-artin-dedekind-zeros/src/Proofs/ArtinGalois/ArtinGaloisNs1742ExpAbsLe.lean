module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1742
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_abs_le_of_log_lem_2 {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem artin_galois_le_lem_1204 (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem core_arithmetic_le_lem_344 (u Ω P : ℕ) (hP : 1 < P) (h_step_hyp_61992 : 1 ≤ Ω) (h_le_hyp_11444 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) h_step_hyp_61992)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact h_le_hyp_11444.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have artin_galois_exists_of_submodule_matrix_lem : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp artin_galois_exists_of_submodule_matrix_lem).le

set_option maxHeartbeats 800000 in
theorem artin_galois_le_of_exp_lem_10 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      ConvexMeasureNs1540 E.w E.sc m q → E.SchemesCurvesNs40 m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : CoreArithmeticNs3722, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        ConvexMeasureNs1540 E.w E.sc m (S.N 0) ∧ ConvexMeasureNs1540 E.w E.sc m S.Ω ∧ (∀ j ≤ r, ConvexMeasureNs1540 E.w E.sc m' (S.N j)) ∧
        ConvexMeasureNs1540 E.w E.sc m' S.IsDetNormEqPred ∧ (∀ j ≤ r, E.SchemesCurvesNs40 m r (S.N j)) ∧ E.SchemesCurvesNs40 m r S.Ω ∧ E.Υ * S.IsDetNormEqPred ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.IsDetNormEqPred ∧ E.Υ * S.Ω ≤ S.IsDetNormEqPred ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr h_lt_hyp_1362 h_mem_hyp_2948 hmn h_step_hyp_14174 h_step_hyp_59220 hqX
  obtain ⟨hS1, hS2, -⟩ := h_step_hyp_59220
  have h_step_hyp_29356 : 5 ≤ E.P := E.core_arithmetic_le_lem_6742
  have h_lt_hyp_200 : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have h_le_hyp_5192 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_step_hyp_29356
  have h_lt_hyp_28 : (1 : ℝ) < E.P := by linarith
  have h_lt_hyp_182 : (0 : ℝ) < E.P := by linarith
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) ≤ E.Z := by linarith
  have h_step_hyp_33202 : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have h_lt_hyp_836 : 0 < E.Υ := pow_pos h_lt_hyp_200 _
  have h_le_hyp_11730 : 1 ≤ E.Υ := h_lt_hyp_836
  have h_le_hyp_12376 : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ]
  have h_le_hyp_7112 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_11730
  have h_le_hyp_11118 : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ h_lt_hyp_200
  have h_le_hyp_6376 : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_lt_hyp_836)) hS2
  have polynomial_rings_eq_lem_774 : 1 ≤ q := h_le_hyp_11118.trans h_le_hyp_6376
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with h_step_hyp_26958
  have h_eq_hyp_4722 : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_ne_zero_hyp_1822 : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq h_diff_hyp
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr h_eq_hyp_4722
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have h_step_hyp_45578 : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) h_le_hyp_7112).trans hqX
  have h_step_hyp_29984 : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := h_step_hyp_45578.trans hB
    exact_mod_cast h
  have h_step_hyp_56102 : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (exp_abs_le_of_log_lem_2 E.log_sqrt_le_fld) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul h_mem_hyp_2948 h_ne_zero_hyp_1822 hs0 h_diff_hyp)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := exp_abs_le_of_log_lem_2 E.log_sqrt_le_fld_2
  have h_mem_hyp_920 : E.υ ≤ K + 1 := by
    have h_exp_hyp_66 : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.prop_fld_170
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact h_exp_hyp_66.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ h_lt_hyp_28).mp h1
  have h_norm_le_hyp_162 : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast h_lt_hyp_1362
      linarith
    exact_mod_cast h
  have h_le_hyp_15214 : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [h_le_hyp_12376]; exact E.prop_fld_1228
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have h_lt_hyp_888 : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨h_mem_hyp_2082, h_step_hyp_31284⟩ := artin_galois_le_lem_1204 q (E.P ^ r) (by omega)
  rw [← hw] at h_mem_hyp_2082 h_step_hyp_31284
  obtain ⟨Ω, h_step_hyp_61992⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← h_step_hyp_61992] at h_mem_hyp_2082 h_step_hyp_31284
  have h_le_hyp_4074 : Ω ≤ 2 * q := by omega
  have h_step_hyp_14296 : 1 ≤ Ω := polynomial_rings_eq_lem_774.trans h_mem_hyp_2082
  have h_le_hyp_1230 : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := h_le_hyp_4074
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) h_step_hyp_29984
      _ = E.P ^ (K + 1) := by ring
  have h_le_hyp_3872 : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right h_lt_hyp_200 h_mem_hyp_920
  obtain ⟨IsDetNormEqPred, h_step_hyp_43338⟩ : ∃ IsDetNormEqPred : ℕ,
      IsDetNormEqPred = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have h_abs_hyp_156 : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ IsDetNormEqPred :=
    h_step_hyp_43338 ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have h_le_hyp_190 : (E.Υ : ℝ) * Ω ≤ IsDetNormEqPred := h_step_hyp_43338 ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have h_le_hyp_2526 : E.Υ * Ω ≤ IsDetNormEqPred := by exact_mod_cast h_le_hyp_190
  have h_step_hyp_19248 : 1 ≤ IsDetNormEqPred := le_trans (Nat.mul_le_mul h_le_hyp_11730 h_step_hyp_14296) h_le_hyp_2526
  have h_le_hyp_1660 : IsDetNormEqPred ≤ E.P ^ (4 * K + 2) := by
    rw [h_step_hyp_43338, Nat.ceil_le]
    have h_le_hyp_9222 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ h_lt_hyp_28.le h_norm_le_hyp_162
    have h_le_hyp_2698 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_le_hyp_3872
    have h_le_hyp_10538 : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast h_le_hyp_1230
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact h_step_hyp_56102.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ h_lt_hyp_28.le (by omega)
  obtain ⟨a, h_step_hyp_60342, h_step_hyp_2974⟩ := core_arithmetic_le_lem_344 (E.Υ * IsDetNormEqPred) Ω E.P hP1 h_step_hyp_14296
    ((le_mul_of_one_le_left (Nat.zero_le _) h_le_hyp_11730).trans (h_le_hyp_2526.trans (le_mul_of_one_le_left (Nat.zero_le _) h_le_hyp_11730)))
  let S : CoreArithmeticNs3722 := ⟨E.P, w, E.υ, a, r, IsDetNormEqPred, by omega, h_lt_hyp_888, hr, h_step_hyp_19248⟩
  have h_subset_hyp_100 : S.Ω = Ω := by rw [h_step_hyp_61992]; rfl
  have h_le_hyp_9800 : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← h_subset_hyp_100]; rfl
  have h_step_hyp_36878 : S.IsDetNormEqPred = IsDetNormEqPred := rfl
  have h_ne_hyp_420 : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have h_step_hyp_19990 : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have h_le_hyp_13118 : S.N 0 * E.Υ ≤ E.top := by
    have matrix_linear_eq_lem_5150 : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul h_norm_le_hyp_162 (by omega)
    rw [h_le_hyp_9800]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * IsDetNormEqPred) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h_step_hyp_2974 (Nat.pow_le_pow_right h_lt_hyp_200 matrix_linear_eq_lem_5150)) h_le_hyp_3872
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right h_lt_hyp_200 h_ne_hyp_420
  have h_le_hyp_3754 : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [h_le_hyp_9800, h_le_hyp_9800]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_lt_hyp_200
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_le_hyp_12302 : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [h_le_hyp_9800, h_le_hyp_9800]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right h_lt_hyp_200
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have h_le_hyp_15320 : ∀ j, Ω ≤ S.N j := fun j => by
    rw [h_le_hyp_9800]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ h_lt_hyp_200)
  have h_le_hyp_4046 : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) h_le_hyp_11730).trans h_le_hyp_13118
  have log_le_fld_16 : E.Υ * IsDetNormEqPred ≤ S.N r := by
    rw [h_le_hyp_9800, Nat.sub_self, zero_mul, add_zero]; exact h_step_hyp_60342
  have diff_on_diff_exists_lem_8 : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 h_step_hyp_47464
    have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have h_le_hyp_14598 : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := h_step_hyp_47464
      exact_mod_cast this
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have h_log_le_hyp_12 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos h_lt_hyp_182 _) E.pow_le
    have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_eq_hyp_3706 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg core_arithmetic_exists_lem_828 (Real.log_nonneg h_lt_hyp_28.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_le_hyp_14598) core_arithmetic_exists_lem_828
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (h_log_le_hyp_12.trans h_log_card_le_hyp_24) h_eq_hyp_3706 (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg h_diff_hyp (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right h_diff_hyp hu]
      _ ≤ E.sc.T := hE.2.1
  have h_le_hyp_3888 : IsDetNormEqPred ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) h_le_hyp_11730).trans (log_le_fld_16.trans ((h_le_hyp_12302 0).trans h_le_hyp_4046))
  have h_eq_hyp_9586 : E.sc.Y ^ m' * E.sc.lo ≤ IsDetNormEqPred := by
    have h_mem_hyp_2608 : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have h_le_hyp_10734 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_lt_hyp_28.le) h_le_hyp_7112
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left h_le_hyp_15214 h_mem_hyp_2608
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg h_mem_hyp_2608 (by positivity)) h_le_hyp_10734
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ IsDetNormEqPred := h_abs_hyp_156
  have h_step_hyp_37696 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.SchemesCurvesNs40 m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans h_le_hyp_13118)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_le_hyp_13118, ?_⟩
  · rw [h_subset_hyp_100]; exact h_mem_hyp_2082
  · rw [h_subset_hyp_100]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast h_step_hyp_31284
    push_cast at this
    linarith
  · exact And.intro (h_step_hyp_14174.1.trans (by exact_mod_cast h_mem_hyp_2082.trans (h_le_hyp_15320 0)))
      (diff_on_diff_exists_lem_8 _ (polynomial_rings_eq_lem_774.trans (h_mem_hyp_2082.trans (h_le_hyp_15320 0))) h_le_hyp_4046)
  · rw [h_subset_hyp_100]
    exact And.intro (h_step_hyp_14174.1.trans (by exact_mod_cast h_mem_hyp_2082))
      (diff_on_diff_exists_lem_8 _ h_step_hyp_14296 ((h_le_hyp_15320 0).trans h_le_hyp_4046))
  · intro j _
    have h_le_hyp_2204 : IsDetNormEqPred ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) h_le_hyp_11730).trans (log_le_fld_16.trans (h_le_hyp_12302 j))
    exact And.intro (h_eq_hyp_9586.trans (by exact_mod_cast h_le_hyp_2204))
      (diff_on_diff_exists_lem_8 _ (h_step_hyp_14296.trans (h_le_hyp_15320 j)) ((h_le_hyp_3754 j).trans h_le_hyp_4046))
  · rw [h_step_hyp_36878]
    exact And.intro h_eq_hyp_9586 (diff_on_diff_exists_lem_8 _ h_step_hyp_19248 h_le_hyp_3888)
  · intro j _
    exact h_step_hyp_37696 _ (h_mem_hyp_2082.trans (h_le_hyp_15320 j)) (h_le_hyp_3754 j)
  · rw [h_subset_hyp_100]
    exact h_step_hyp_37696 _ h_mem_hyp_2082 (h_le_hyp_15320 0)
  · rw [h_step_hyp_36878]; exact log_le_fld_16
  · rw [h_step_hyp_36878]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (IsDetNormEqPred : ℝ) := h_abs_hyp_156
  · rw [h_step_hyp_36878, h_subset_hyp_100]; exact h_le_hyp_2526
  · rw [h_subset_hyp_100]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast h_le_hyp_4074
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1742

end
