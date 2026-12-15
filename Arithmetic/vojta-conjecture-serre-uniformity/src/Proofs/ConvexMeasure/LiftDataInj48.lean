module

public import Proofs.ConvexMeasure.MatrixLinearNs370LogCardLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Lift
open CoreArithmeticNs3666

section Data
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def injDef_48 (hc : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) : ConvexMeasureNs2026.Data2 M 3 where
  g v := ConvexMeasureNs2026.matrixDef_26 (((convexMeasureDef_106 v : ℤ) : K) : OnePoint K)
  det _ := det_inj_ne_zero_lem_2 _
  IsMatrixLePred24 := convex_measure_ne_of_inj_lem hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ}
theorem matrix_eq_lem_2940 : (injDef_48 hc z ρ h).PolynomialRingsNs1248 = 3 * ρ := by simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, injDef_48]
def matrixDef_254 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(convexMeasureDef_106 v : ℤ); 0, 1]
theorem convex_measure_le_lem_58 (v : Fin 3) : (injDef_48 hc z ρ h).g v = matrixMatrixDef_262 K (matrixDef_254 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [injDef_48, det_ne_zero_lem_110, matrixDef_254]
theorem core_arithmetic_le_lem_3750 (v : Fin 3) : matrixMatrixDef_2 (matrixDef_254 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_254, convexMeasureDef_106]
theorem convex_measure_ne_zero_lem_70 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem convex_measure_eq_lem_4682 (core_arithmetic_eq_lem_23628 : ∀ v, ((6 - convexMeasureDef_106 v : ℤ) : K) ≠ 0) : (injDef_48 hc z ρ h).MatrixLinearNs2764 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨convex_measure_ne_zero_lem_70, fun v => by simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, injDef_48, det_ne_zero_lem_110, sub_eq_add_neg] using core_arithmetic_eq_lem_23628 v⟩
theorem matrix_linear_le_lem_470 {y : M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureExactNs y ρ := (convex_measure_iff_lem_166.2 h).2

theorem sum_le_lem_1494 [Infinite K] (hM : M.mass_2 = 1) {p : K × K} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem ((injDef_48 hc z ρ h).matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) := by
  let D₀ := injDef_48 hc (fun _ => (0 : M.F)) 0 fun _ => ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20
  have zero : norm_integral_eq_of_measurable_lem (D₀.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ 0 := by
    have := ((matrix_linear_le_lem_470 (D₀.convex_measure_eq_lem_882 hp)).abs_le_lem_2132 hM).1
    rwa [matrix_eq_lem_2940, mul_zero, Nat.cast_zero] at this
  have h4 := ConvexMeasureNs2026.sum_le_lem_754 (injDef_48 hc z ρ h) D₀ rfl p hp
  rwa [convex_measure_iff_lem_82.1 (zero.antisymm (convex_measure_eq_zero_lem_728 _))] at h4
end Data

theorem abs_le_lem_2408 {L : Type*} [CoreArithmeticExtendNs4 L] (hL : mass_2 L = 1) (x : FilteredRingGrading L) : dist x.matrix_linear_eq_lem_3254 x = |x.integrable_integral_eq_of_tendsto_lem| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), FilteredRingGrading.convex_measure_le_lem_2794 hL, FilteredRingGrading.convex_measure_eq_zero_lem_670 hL, FilteredRingGrading.convex_measure_eq_zero_lem_532 hL, sq_abs]
  simp

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}

theorem core_arithmetic_eq_zero_lem_838 (P) (y : A.M.F) : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, MatrixLinearNs110.convex_measure_eq_lem_7690, MatrixLinearNs110.convex_measure_eq_lem_1674]

theorem inj_ne_zero_lem_16 : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [convexMeasureDef_106]
theorem prime_ne_zero_lem (v : Fin 3) : ((6 - convexMeasureDef_106 v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [convexMeasureDef_106]
theorem convex_measure_ne_zero_of_prime_lem (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - convexMeasureDef_106 v : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [convexMeasureDef_106] <;> omega

def IsConvexMeasureEqPred144 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)) : MatrixLinearNs110.WittSubspaceNs624 A 3 :=
  ⟨injDef_48 inj_ne_zero_lem_16 z ρ h, matrixDef_254, convex_measure_le_lem_58, fun v => by simp [matrixDef_254], fin, 3, core_arithmetic_le_lem_3750⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v))
theorem convex_measure_eq_lem_5570 : (IsConvexMeasureEqPred144 z ρ h fin).PolynomialRingsNs1248 = 3 * ρ := matrix_eq_lem_2940 (hc := inj_ne_zero_lem_16)
theorem sum_le_lem_1114 : (IsConvexMeasureEqPred144 z ρ h fin).MatrixLinearNs2764 (primeDef (6, 1)) := convex_measure_eq_lem_4682 (hc := inj_ne_zero_lem_16) prime_ne_zero_lem
theorem sum_le_lem_1540 : ConvexMeasureExactNs ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) (3 * ρ : ℕ) ∧
    ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))).integrable_integral_eq_of_tendsto_lem = ∑ v, (z v).integrable_integral_eq_of_tendsto_lem ∧
    norm_integral_eq_of_measurable_lem ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) := by
  have off := sum_le_lem_1114 h fin
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ off, ← convex_measure_eq_lem_5570 h fin]
  exact ⟨matrix_linear_le_lem_470 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 _ off.1), ConvexMeasureNs2026.Data2.sum_eq_lem_2154 _ off.1,
    sum_le_lem_1494 (hc := inj_ne_zero_lem_16) A.mass off.1⟩
end Exact

theorem sum_le_lem_1320 (hA : IsLogLePred30 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have artinGaloisDef_144 := hA.val_fld_4722 (IsConvexMeasureEqPred144 z ρ h fin) (6, 1) isCoprime_one_right (sum_le_lem_1114 h fin)
  have hC := hA.nonneg
  have h_le_hyp_700 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [convex_measure_eq_lem_5570] at artinGaloisDef_144
  refine artinGaloisDef_144.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left h_le_hyp_700 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem convex_measure_eq_of_prime_lem_60 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ)
    (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)) : ∃ E' : ConvexMeasureNs2026.Data2 (A.res P).M 3, (IsConvexMeasureEqPred144 z ρ h fin).ArtinGaloisNs1788 P E' ∧
      E'.MatrixLinearNs2764 ((6 : ℤ), (1 : ℤ)) ∧ E'.convex_measure_eq_lem_120 ((6 : ℤ), (1 : ℤ)) =
        IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod P)) P (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => A.primeDef_126 P (z v)) 6 := by
  let E' := injDef_48 (inj_zmod_mem_lem hP) (fun v => A.primeDef_126 P (z v)) ρ fun v => MatrixLinearNs110.convex_measure_eq_lem_2164 P (h v)
  have off : E'.MatrixLinearNs2764 ((6 : ℤ), (1 : ℤ)) := convex_measure_eq_lem_4682 (convex_measure_ne_zero_of_prime_lem P hP)
  refine ⟨E', ⟨convex_measure_le_lem_58, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.convex_measure_ne_zero_lem_170 off, Int.cast_one]
  exact (convex_measure_eq_lem_7674 P (inj_zmod_mem_lem hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem convex_measure_eventually_lem_136 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [convex_measure_eventually_lem_42 7] with s matrix_eq_zero_lem_168 p
  exact_mod_cast (matrix_eq_zero_lem_168.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem sum_eventually_lem_10 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 6 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [convex_measure_le_of_log_sum_lem hA h₀ (c + 2), convex_measure_eventually_lem_136 h₀, convex_measure_eventually_lem_46 18, convex_measure_eventually_lem_46 (6 + 6 * C), convex_measure_eventually_lem_42 3, convex_measure_lt_lem_288]
    with s fib computable_eq_lem_80 hl h_ne_zero_hyp_908 matrix_eq_zero_lem_168 ⟨_, _, _, anti⟩ y R D hy hR hD
  have MatrixLinearNs1918 : 0 ≤ R := (convex_measure_eq_zero_lem_728 _).trans ((hy 0).range.abs_le_lem_2132 A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_le_hyp_14944 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one MatrixLinearNs1918]
  choose z fin IsConvexMeasureLePred64 ht sum_ne_zero_of_abs_lem mean using fun v => (hy v).convex_measure_prop_lem hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ := fun v => convex_measure_iff_lem_166.1 (IsConvexMeasureLePred64 v)
  obtain ⟨range, h_step_hyp_16764, h_step_hyp_29548⟩ := sum_le_lem_1540 int fin
  have PolynomialRingsNs1248 := convex_measure_eq_lem_5570 int fin
  have h_le_hyp_108 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_sum_hyp_298 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_mem_hyp_104 := sum_le_lem_1320 hA int fin (one_le_pow₀ (by linarith)) h_le_hyp_108
  set E := IsConvexMeasureEqPred144 z ρ int fin
  have h_eq_hyp_8354 : |(E.convex_measure_eq_lem_120 (primeDef (6, 1))).integrable_integral_eq_of_tendsto_lem| ≤ 6 := by
    rw [h_step_hyp_16764]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.matrix_linear_eq_lem_3254 hA (MatrixLinearNs110.witt_subspace_eq_lem_3204 E.toData2 fin (primeDef (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_mem_hyp_104.trans (add_le_add h_sum_hyp_298 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (FilteredRingGrading.matrix_linear_le_lem_668 (L := A.M.Sub Unit) A.mass _).trans (h_step_hyp_29548.trans ?_)
    have : ∀ v, norm_integral_eq_of_measurable_lem (z v) ≤ norm_integral_eq_of_measurable_lem (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, sum_ne_zero_of_abs_lem v, show norm_integral_eq_of_measurable_lem (z v) = dist (z v) 0 from rfl,
        show norm_integral_eq_of_measurable_lem (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sum_exists_of_norm_lem_2 : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [PolynomialRingsNs1248, show E.H = 3 from rfl]
      push_cast at h_le_hyp_108 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_sum_hyp_298.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 3])
    refine (fib E (by rw [PolynomialRingsNs1248]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_ne_zero_hyp_1162, e⟩ := convex_measure_eq_of_prime_lem_60 p.1 (computable_eq_lem_80 p) int fin
    have h₁ : dist (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef (6, 1))).matrix_linear_eq_lem_3254) (A.primeDef_126 p.1 (E.convex_measure_eq_lem_120 (primeDef (6, 1)))) ≤ 6 :=
      (convex_measure_le_lem_2554 _ _ _).trans ((abs_le_lem_2408 (L := A.M.Sub Unit) A.mass _).trans_le h_eq_hyp_8354)
    have h₂ := (hp E' red (6, 1) h_ne_zero_hyp_1162).trans (anti (Nat.zero_le _))
    have h₃ := sum_le_lem_792 p.1 (inj_zmod_mem_lem (computable_eq_lem_80 p)) (fun v => A.primeDef_126 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.primeDef_126 p.1 (z v)) (yb v) ≤ 2 + dist (A.primeDef_126 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.primeDef_126 p.1 (y v)) _).trans (by linarith [convex_measure_le_lem_2554 p.1 (z v) (y v), sum_ne_zero_of_abs_lem v])
    rw [e, Sc.convexMeasureDef_126, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end PlacedTensorLiouville.MatrixLinearNs370.Lift
