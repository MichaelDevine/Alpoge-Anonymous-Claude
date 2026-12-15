module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasure306

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

def matrixPrimeDef (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

def primeDef_136 (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (PrimeZmodPrimeStruct P) :=
  fun v => ((c v : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))

theorem matrix_det_lt_lem_14 (u : ℤ) : matrixMatrixDef_262 ℚ (matrixPrimeDef u) = convexMeasureDef_306 u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixPrimeDef, convexMeasureDef_306, matrixMatrixDef_262, Matrix.map_apply]

theorem matrix_det_prime_eq_zero_lem (u : ℤ) : (matrixPrimeDef u).det = 1 := by
  simp [matrixPrimeDef, Matrix.det_fin_two]

theorem matrix_linear_eq_zero_of_prime_lem_2 (P : Nat.Primes) (u : ℤ) :
    mvpolyPolySumDef_34 (matrixPrimeDef u) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (((u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))) = 0 := by
  simp [mvpolyPolySumDef_34, matrixPrimeDef, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]

theorem matrix_linear_le_lem_784 (u : ℤ) : matrixMatrixDef_2 (matrixPrimeDef u) ≤ 1 + u.natAbs := by
  unfold matrixMatrixDef_2
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [matrixPrimeDef]

theorem exp_le_of_log_abs_lem {u : ℤ} {T : ℝ} (h : Real.log (1 + |(u : ℝ)|) ≤ T ^ 2) :
    1 + u.natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
  apply Nat.le_floor
  have hpos : (0 : ℝ) < 1 + |(u : ℝ)| := by positivity
  have := (Real.log_le_iff_le_exp hpos).mp h
  push_cast
  rw [Nat.cast_natAbs]
  simpa using this

theorem log_exp_le_lem_112 (T : ℝ) : Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ T ^ 2 := by
  have h1 : (1 : ℝ) ≤ ⌊Real.exp (T ^ 2)⌋₊ := by
    have : 1 ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    exact_mod_cast this
  calc Real.log (⌊Real.exp (T ^ 2)⌋₊ : ℕ) ≤ Real.log (Real.exp (T ^ 2)) :=
        Real.log_le_log (by linarith) (Nat.floor_le (Real.exp_pos _).le)
    _ = T ^ 2 := Real.log_exp _

def matrixLinearDef_1600 {A : MatrixLinearNs110} {k : ℕ} (c : Fin k → ℤ) (D : ConvexMeasureNs2026.Data2 A.M k) (hg : ∀ v, D.g v = convexMeasureDef_306 (c v))
    (hfin : ∀ v, A.ConvexMeasureReductionNs2 (D.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H) : MatrixLinearNs110.WittSubspaceNs624 A k where
  toData2 := D
  submoduleZmodDef_2 v := matrixPrimeDef (c v)
  cast v := by rw [hg v, matrix_det_lt_lem_14]
  one v := matrix_det_prime_eq_zero_lem _
  fin := hfin
  H := H
  bound v := (matrix_linear_le_lem_784 _).trans (hH v)

def matrixDetDef_94 {A : MatrixLinearNs110} {k : ℕ} (c : Fin k → ℤ) (g' : Matrix (Fin 2) (Fin 2) ℤ) (D' : ConvexMeasureNs2026.Data2 A.M (k + 1))
    (hg : ∀ v : Fin k, D'.g v.castSucc = convexMeasureDef_306 (c v)) (hgl : D'.g (Fin.last k) = matrixMatrixDef_262 ℚ g')
    (hg' : g'.det = 1) (hfin : ∀ v, A.ConvexMeasureReductionNs2 (D'.z v)) (H : ℕ) (hH : ∀ v, 1 + (c v).natAbs ≤ H)
    (h_lt_hyp_1960 : matrixMatrixDef_2 g' ≤ H) : MatrixLinearNs110.WittSubspaceNs624 A (k + 1) where
  toData2 := D'
  submoduleZmodDef_2 := Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixPrimeDef (c v)) g'
  cast v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hgl]
    · simp [hg v, matrix_det_lt_lem_14]
  one v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simp [hg']
    · simp [matrix_det_prime_eq_zero_lem]
  fin := hfin
  H := H
  bound v := by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · simpa using h_lt_hyp_1960
    · simpa using (matrix_linear_le_lem_784 _).trans (hH v)

theorem matrix_linear_le_of_log_sum_lem {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) {Y : ℝ} (hY : 100 ≤ Y)
    (h_eq_hyp_1778 : (E.PolynomialRingsNs1248 : ℝ) ≤ Y) (hD0 : 0 ≤ ∑ v, d.D (E.z v)) (hD : ∑ v, d.D (E.z v) ≤ Y)
    (h_le_hyp_1782 : 1 ≤ E.H) (hH : Real.log E.H ≤ Y ^ 2) : 8 * IsLogPrimeInjEqZeroPred d E ≤ Y ^ 80 := by
  unfold IsLogPrimeInjEqZeroPred
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have h_step_hyp_53190 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have deriv_coeff_nat_deg_le_lem_6 : 96016 * Y ^ 5 ≤ Y ^ 80 := by
    have h_log_le_hyp_1190 : (96016 : ℝ) ≤ Y ^ 75 := by
      have : (100 : ℝ) ^ 75 ≤ Y ^ 75 := pow_le_pow_left₀ (by norm_num) hY 75
      have h2 : (96016 : ℝ) ≤ 100 ^ 75 := by norm_num
      linarith
    have : Y ^ 80 = Y ^ 5 * Y ^ 75 := by ring
    rw [this]
    nlinarith [pow_nonneg h_mem_hyp_2608 5]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with h0 | hpos
  · rw [h0]
    simp
    linarith [pow_nonneg h_mem_hyp_2608 80]
  · have h_step_hyp_14040 : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast hpos
    have h_le_hyp_12766 : (1 : ℝ) ≤ E.H := by exact_mod_cast h_le_hyp_1782
    have hL : Real.log (2 * E.H * E.PolynomialRingsNs1248)  ≤ 3 * Y ^ 2 := by
      have e : (2 : ℝ) * E.H * E.PolynomialRingsNs1248 =    (2 * E.PolynomialRingsNs1248) * E.H := by ring
      rw [e, Real.log_mul (by positivity)     (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos   (show (0 : ℝ) < 2 * E.PolynomialRingsNs1248 by positivity)
      nlinarith
    have h_le_hyp_4022 : 0 ≤ Real.log (2 * E.H *    E.PolynomialRingsNs1248) :=
      Real.log_nonneg (by nlinarith)
    have step : 2 * (E.PolynomialRingsNs1248 : ℝ) * (∑ v,   d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)) ≤
        2 * Y * (Y + 2000 * Y ^ 2 * (3        * Y ^ 2)) := by
      have a1 : (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ Y ^ 2 * (3 * Y ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ h_step_hyp_53190  h_eq_hyp_1778 2) hL h_le_hyp_4022 (by positivity)
      have a2 : 0 ≤ ∑ v, d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := by positivity
      have a3 : ∑ v, d.D (E.z v) + 2000 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤
          Y + 2000 * Y ^ 2 * (3 * Y ^ 2) := by nlinarith
      have := mul_le_mul h_eq_hyp_1778 a3 a2 h_mem_hyp_2608
      nlinarith
    have h_le_hyp_11368 : Y ≤ Y ^ 4 := by
      have : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith [pow_nonneg h_mem_hyp_2608 4, pow_nonneg h_mem_hyp_2608 5]

open Classical in
theorem prime_spectrum_ideal_norm_exists_of_log_sum_lem (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {n : ℕ} {T ε e₁ R B τ : ℝ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0) (V : σ → towerBound → ℤ) (i j : σ) {k : ℕ} (c : Fin k → ℤ)
    (D : ConvexMeasureNs2026.Data2 w.A.M k) (hT : 1 ≤ T) (hk : 1 ≤ k) (diff_on_diff_exists_lem_8 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hg : ∀ v, D.g v = convexMeasureDef_306 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.ConvexMeasureReductionNs2 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (prop_fld_166 : ∀ P ∈ ω.S, ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V)
    (val_fld_5684 : ∀ v, ω.ConvexMeasureNs2124 ε fun P => ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
      dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (g' : Matrix (Fin 2) (Fin 2) ℤ) (h_eq_hyp_3412 : g'.det = 1) (h_step_hyp_12534 : (matrixMatrixDef_2 g' : ℝ) ≤ Real.exp (T ^ 2))
    (s' : ∀ P : Nat.Primes, OnePoint (PrimeZmodPrimeStruct P)) (hs' : ∀ P, mvpolyPolySumDef_34 g' (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (s' P)) = 0)
    (prop_fld_2334 : ω.ConvexMeasureNs2124 ε fun P => Function.Injective (Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (primeDef_136 P c) (s' P)))
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    (D' : ConvexMeasureNs2026.Data2 w.A.M (k + 1)) (h_mem_hyp_16 : ∀ v : Fin k, D'.g v.castSucc = D.g v)
    (h_step_hyp_12788 : ∀ v : Fin k, D'.z v.castSucc = D.z v) (h_step_hyp_34740 : ∀ v : Fin k, D'.R v.castSucc = D.R v)
    (hgl : D'.g (Fin.last k) = matrixMatrixDef_262 ℚ g') (h_step_hyp_27298 : (D'.R (Fin.last k) : ℝ) ≤ R)
    (hfl : w.A.ConvexMeasureReductionNs2 (D'.z (Fin.last k))) (h_discr_eq_hyp_4 : w.d.D (D'.z (Fin.last k)) ≤ B + R) :
    ∃ P ∈ ω.S, Function.Injective (Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (primeDef_136 P c) (s' P)) ∧
      (∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V) ∧
      (∀ v, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 τ E V →
        dist (w.A.primeDef_126 P (D.z v)) (w.ideal_mem_of_mvpoly_poly_lem P n b (zmodZmodDef_24 E i j (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁) ∧
      (∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F, (∀ v, z (primeDef_136 P c v) = w.A.primeDef_126 P (D.z v)) →
        ∀ s, norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤ norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (primeDef_136 P c)) z s) ^ 2) ∧
      (∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
        (∀ v, z (Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (primeDef_136 P c) (s' P) v) = w.A.primeDef_126 P (D'.z v)) → ∀ s,
        norm_integral_eq_of_measurable_lem (convexMeasureDef_844 (P : ℕ) (Finset.univ.image (Fin.snoc (α := fun _ => OnePoint (PrimeZmodPrimeStruct P)) (primeDef_136 P c) (s' P))) z s) ^ 2
          ≤ norm_integral_eq_of_measurable_lem (D'.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 + 1) := by
  classical
  have hB : 0 ≤ B := (w.d.convex_measure_eq_zero_lem_348 (hfin ⟨0, hk⟩)).trans (hD ⟨0, hk⟩)
  have h_step_hyp_14068 : 0 ≤ R := (Nat.cast_nonneg _).trans (hR ⟨0, hk⟩)
  have hε0 : 0 ≤ ε := by
    have h := prop_fld_2334
    unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h
    exact (Finset.sum_nonneg fun P _ => ω.nonneg P).trans h
  have hH : ∀ v, 1 + (c v).natAbs ≤ ⌊Real.exp (T ^ 2)⌋₊ := fun v => exp_le_of_log_abs_lem (diff_on_diff_exists_lem_8 v)
  have h_lt_hyp_1960 : matrixMatrixDef_2 g' ≤ ⌊Real.exp (T ^ 2)⌋₊ := Nat.le_floor h_step_hyp_12534
  have h_step_hyp_3578 : ∀ v : Fin k, D'.g v.castSucc = convexMeasureDef_306 (c v) := fun v => (h_mem_hyp_16 v).trans (hg v)
  have h_prod_hyp_16 : ∀ v, w.A.ConvexMeasureReductionNs2 (D'.z v) := fun v => by
    refine Fin.lastCases ?_ (fun v => ?_) v
    · exact hfl
    · rw [h_step_hyp_12788 v]; exact hfin v
  let E := matrixLinearDef_1600 c D hg hfin _ hH
  let E' := matrixDetDef_94 c g' D' h_step_hyp_3578 hgl h_eq_hyp_3412 h_prod_hyp_16 _ hH h_lt_hyp_1960
  obtain ⟨mvpoly_poly_ideal_exists_lem_42, -⟩ := prime_inj_ne_zero_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω E
  obtain ⟨-, h_step_hyp_8128⟩ := prime_inj_ne_zero_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω E'
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : ℝ, Y = (k + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← h_step_hyp_54166] at hΛ
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have core_arithmetic_eq_lem_1694 : (1 : ℝ) ≤ k + 2 := by linarith
  have hY : 100 ≤ Y := by
    rw [h_step_hyp_54166]
    calc (100 : ℝ) = 1 * 100 := by ring
      _ ≤ (k + 2) * (R + B + T + 100) := mul_le_mul core_arithmetic_eq_lem_1694 (by linarith) (by norm_num) (by linarith)
  have hTY : T ≤ Y := by
    rw [h_step_hyp_54166]
    calc T ≤ R + B + T + 100 := by linarith
      _ ≤ (k + 2) * (R + B + T + 100) := le_mul_of_one_le_left (by linarith) core_arithmetic_eq_lem_1694
  have h_step_hyp_34028 : 2 * IsLogPrimeInjEqZeroPred w.d E' / ω.Λ ≤ 1 / 4 := by
    have h_eq_hyp_1778 : (E'.PolynomialRingsNs1248 : ℝ) ≤ Y := by
      show ((∑ v, D'.R v : ℕ) : ℝ) ≤ Y
      push_cast
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ k * R := by
        calc ∑ v : Fin k, (D'.R v.castSucc : ℝ) ≤ ∑ _v : Fin k, R :=
              Finset.sum_le_sum fun v _ => by rw [h_step_hyp_34740 v]; exact hR v
          _ = k * R := by simp
      linarith [mul_nonneg core_arithmetic_exists_lem_758 hB, mul_nonneg core_arithmetic_exists_lem_758 val_fld_2864]
    have hDs : ∑ v, w.d.D (E'.z v) ≤ Y := by
      show ∑ v, w.d.D (D'.z v) ≤ Y
      rw [Fin.sum_univ_castSucc]
      have : ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ k * B := by
        calc ∑ v : Fin k, w.d.D (D'.z v.castSucc) ≤ ∑ _v : Fin k, B :=
              Finset.sum_le_sum fun v _ => by rw [h_step_hyp_12788 v]; exact hD v
          _ = k * B := by simp
      linarith [mul_nonneg core_arithmetic_exists_lem_758 h_step_hyp_14068, mul_nonneg core_arithmetic_exists_lem_758 val_fld_2864]
    have hD0 : 0 ≤ ∑ v, w.d.D (E'.z v) := Finset.sum_nonneg fun v _ => w.d.convex_measure_eq_zero_lem_348 (h_prod_hyp_16 v)
    have h_le_hyp_1782 : 1 ≤ E'.H := Nat.le_floor (by simpa using Real.one_le_exp (sq_nonneg T))
    have h_log_le_hyp_144 : Real.log E'.H ≤ Y ^ 2 := (log_exp_le_lem_112 T).trans (pow_le_pow_left₀ val_fld_2864 hTY 2)
    have h_dvd_hyp_98 := matrix_linear_le_of_log_sum_lem E' hY h_eq_hyp_1778 hD0 hDs h_le_hyp_1782 h_log_le_hyp_144
    have h_le_hyp_6862 := ω.val_fld_550
    rw [div_le_iff₀ h_le_hyp_6862]
    linarith
  clear hΛ
  have core_arithmetic_eq_lem_7230 := ((prop_fld_2334.core_arithmetic_eq_lem_264 ω (ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => ε) _ fun v _ => val_fld_5684 v)).core_arithmetic_eq_lem_264 ω h_step_hyp_8128).core_arithmetic_eq_lem_264 ω
    (ω.matrix_linear_eq_lem_1110 prop_fld_166)
  have hsum : ε + ∑ _v : Fin k, ε + 2 * IsLogPrimeInjEqZeroPred w.d E' / ω.Λ + 0 < 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  obtain ⟨P, hP, ⟨⟨hinj, h_step_hyp_37070⟩, h_step_hyp_48784⟩, h_step_hyp_42818⟩ := core_arithmetic_eq_lem_7230.exists ω hsum
  have hnd : Function.Injective (primeDef_136 P c) := by
    intro a a' h
    have := @hinj a.castSucc a'.castSucc (by simpa using h)
    exact Fin.castSucc_injective _ this
  have matrix_linear_le_lem_662 : ((0, 1) : ℚ × ℚ) ≠ 0 := by simp
  refine ⟨P, hP, hinj, h_step_hyp_42818, fun v E hE => h_step_hyp_37070 v (Finset.mem_univ v) E hE, ?_, ?_⟩
  · intro z hz s
    exact mvpoly_poly_ideal_exists_lem_42 P (primeDef_136 P c) hnd (fun v => matrix_linear_eq_zero_of_prime_lem_2 P (c v)) z hz s (0, 1) matrix_linear_le_lem_662
  · intro z hz s
    refine h_step_hyp_48784 _ hinj (fun v => ?_) z hz s (0, 1) matrix_linear_le_lem_662
    refine Fin.lastCases ?_ (fun v => ?_) v
    · show mvpolyPolySumDef_34 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixPrimeDef (c v)) g' (Fin.last k)) _ = 0
      simpa using hs' P
    · show mvpolyPolySumDef_34 (Fin.snoc (α := fun _ => Matrix (Fin 2) (Fin 2) ℤ) (fun v => matrixPrimeDef (c v)) g' v.castSucc) _ = 0
      simpa [primeDef_136] using matrix_linear_eq_zero_of_prime_lem_2 P (c v)

end AnalyticZeroFree
