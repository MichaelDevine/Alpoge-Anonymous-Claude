module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart4
import Proofs.ConvexMeasure.ConvexMeasureNs678OnlyPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

open ConvexMeasureNs2052 ConvexMeasureNs678

private theorem core_arithmetic_le_lem_2896 (n r : ℕ) : 0 ≤ expDef_4 n r := by
  unfold expDef_4
  exact Real.sqrt_nonneg _

private theorem convex_measure_ne_zero_lem_40 (n : ℕ) {r : ℕ} (hr : 0 < r) : (expDef_4 n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, expDef_4, Real.sq_sqrt (by positivity)]
  field_simp

private theorem convex_measure_le_lem_288 (n r : ℕ) : expDef_4 n r ≤ convexMeasureDef_468 n r := by
  unfold convexMeasureDef_468
  have he := core_arithmetic_le_lem_2896 n r
  have h2 : 2 * expDef_4 n r ≤ √(8 * expDef_4 n r + 4 * expDef_4 n r ^ 2) := by
    calc 2 * expDef_4 n r = √((2 * expDef_4 n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * expDef_4 n r + 4 * expDef_4 n r ^ 2)]

private theorem norm_le_lem_1052 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem core_arithmetic_eventually_lem_60 (R : ConvexMeasureNs2052) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.matrix_eq_zero_lem_168.eventually_ge_atTop 1)

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

private theorem convex_measure_eventually_lem_64 : 0 ≤ W.matrix_linear_ne_zero_lem_38 :=
  mul_nonneg (Nat.cast_nonneg _) W.val_fld_4552.le

theorem convex_measure_prop_of_exp_abs_lem {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r
    z) {X L Y V : convexMeasureDef_416}
    {val_fld_6270 submoduleZmodSubmoduleDef} (hX : R.ConvexMeasureNs40 X val_fld_6270) (hL : R.ConvexMeasureNs40 L submoduleZmodSubmoduleDef) (hX' : val_fld_6270 ∈ 𝔖) (hL' : submoduleZmodSubmoduleDef ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β) (h_ne_zero_hyp_1696 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_step_hyp_41426 : R.ConvexMeasureNs834 L (β • X + (𝔭.sumDef_10 ^ r) • Y)) (hb : R.Below Y fun i => Real.exp (z r i) / R.J i)
    (h_eq_hyp_6070 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (val_fld_6270 i) ≤ Real.exp (z 0 i))
    (hV : R.ConvexMeasureNs40 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) CoreArithmeticInjNs2) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 + 8 * r * W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β := ⟨hX, hL, hY, hβ, h_ne_zero_hyp_1696, h_step_hyp_41426, hb, h_eq_hyp_6070⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.ConvexMeasureNs492 V ![X, L, Y] := by
    refine convex_measure_prop_lem_768 (hV.1 ()) hd.core_arithmetic_eq_lem_236 fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.convex_measure_prop_lem_236 hV hiV).1
  have h_mem_hyp_452 : R.ConvexMeasureNs52 ![V, X] ![z 0, val_fld_6270] := convex_measure_prop_lem_512 hV hd.core_arithmetic_eq_lem_236 hiV 0 hX
  have key := fun V' (h1 : R.ConvexMeasureNs40 V' (z 0)) (h2 : R.ConvexMeasureNs492 V' ![X, L, Y]) => by
    have hst := hd.matrix_linear_eq_lem_192 W h_step_hyp_14842 hc hl h1 h2
    rwa [convex_measure_eq_lem_2994 W h_step_hyp_14842 h_mem_hyp_452 (convex_measure_prop_lem_512 h1 hd.core_arithmetic_eq_lem_236 h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := convex_measure_le_lem_2458 W h_step_hyp_14842 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def TowerConstants (R : ConvexMeasureNs2052) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstants.convex_measure_mem_lem_12 {𝔖} {z : ℕ → ℝ} (h : TowerConstants R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem exp_eventually_lem_8 (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * IsConvexMeasureEqZeroPred14 R i) =
      Real.exp (z i + (k : ℝ) * IsConvexMeasureEqZeroPred14 R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [core_arithmetic_eventually_lem_60 R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, tendsto_exp_eq_lem hi]

private theorem convex_measure_eq_lem_6700 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg
    : W.CoreArithmeticNs3170 𝔖 P)
    {z} (hz : TowerConstants R 𝔖 z) (hs : R.ConvexMeasureNs764 z) (r : ℕ) :
    W.IsPrimePrimeEqPred (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), log_eventually_lem hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [exp_eventually_lem_8 z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [exp_eventually_lem_8 z (r + 1 - (α + 1)), core_arithmetic_eventually_lem_60 R, hP] with i hi matrix_eq_zero_lem_168 hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have h_eq_hyp_998 := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 h_eq_hyp_998.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have h_eq_hyp_7050 : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_7050 (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * IsConvexMeasureEqZeroPred14 R i)
    simp only [CoreArithmeticNs226.sumDef_10, Int.cast_natCast]
    nlinarith

private theorem exp_eventually_lem_4 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * IsConvexMeasureEqZeroPred14 R i) := by
  filter_upwards [core_arithmetic_eventually_lem_60 R] with i hi
  have h1 := exp_le_lem_310 hi
  have hP : (1 : ℝ) ≤ R.P₀ i := convex_measure_le_lem_246 hi
  have hk' : Real.exp (IsConvexMeasureEqZeroPred14 R i) ≤ Real.exp (k * IsConvexMeasureEqZeroPred14 R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [tendsto_exp_eq_lem hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem convex_measure_le_lem_1504 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg :
    W.CoreArithmeticNs3170 𝔖 P) {z}
    (hz : TowerConstants R 𝔖 z) {X X₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X z) (h₂ : R.ConvexMeasureNs40 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ expDef_4 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  have h_step_hyp_7150 := core_arithmetic_eq_lem_7640 hP
  have hs : R.ConvexMeasureNs764 z := h.2.1 ()
  have val_fld_4726 : ∀ i, Loc (X i) := h.1 ()
  have h_step_hyp_14420 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have h_exp_le_hyp_80 : R.ConvexMeasureNs88 (1 : convexMeasureDef_58) := ⟨0, .of_forall fun i => by simp⟩
  have coeff_ne_zero_of_val_lem : ∀ᶠ i in (R.U : Filter ℕ), (1 : convexMeasureDef_58) i ≠ 0 := .of_forall fun i => one_ne_zero
  have h_step_hyp_41426 : R.ConvexMeasureNs834 X₂ ((1 : convexMeasureDef_58) • X + ((CoreArithmeticNs226.fin P).sumDef_10 ^ r) • coreArithmeticDef_68 (fun i => P i ^ r) X X₂) := by
    convert exp_eventually_lem_6 hc using 2 <;> funext i ω <;> simp [CoreArithmeticNs226.sumDef_10]
  have hb : R.Below (coreArithmeticDef_68 (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * IsConvexMeasureEqZeroPred14 R i) / R.J i := by
    refine convex_measure_prop_of_exp_lem_14 _ h h₂ ?_
    filter_upwards [exp_eventually_lem_4 (R := R) z (k := r + 1 - r) (by omega), core_arithmetic_eventually_lem_60 R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_eq_hyp_6070 : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : convexMeasureDef_58) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * IsConvexMeasureEqZeroPred14 R i)
          := by
    filter_upwards [exp_eventually_lem_4 (R := R) z (k := r + 1 - 0) (by omega), core_arithmetic_eventually_lem_60 R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : ConvexMeasureNs1548 R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * IsConvexMeasureEqZeroPred14 R i) X X₂
      (coreArithmeticDef_68 (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, convex_measure_prop_lem_1372 _ val_fld_4726 h_step_hyp_14420, h_exp_le_hyp_80, coeff_ne_zero_of_val_lem, h_step_hyp_41426, hb, h_eq_hyp_6070⟩
  have hpos : 0 ≤ expDef_4 R.n r * r * √W.matrix_linear_ne_zero_lem_38 :=
    mul_nonneg (mul_nonneg (core_arithmetic_le_lem_2896 _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine convex_measure_le_lem_2458 W h_step_hyp_7150 hg.1 h h₂ hz.convex_measure_mem_lem_12 hz.convex_measure_mem_lem_12 (convex_measure_prop_lem_1372 (fun i => P i ^ r) val_fld_4726 h_step_hyp_14420)
    (log_eventually_lem hs _) (hz (r + 1 - 0)) _ fun V hV hiV => norm_le_lem_1052 hpos ?_
  have h_mem_hyp_452 : R.ConvexMeasureNs52 ![V, X] ![_, z] := convex_measure_prop_lem_512 hV hd.core_arithmetic_eq_lem_236 hiV 0 h
  have hF := convex_measure_prop_lem_1202 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 h_mem_hyp_452)) h_exp_le_hyp_80 coeff_ne_zero_of_val_lem (hd.convex_measure_prop_lem_236 hV hiV).1
  have e1 : V + (1 : convexMeasureDef_58) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have polynomial_rings_eq_lem_148 := hg.2.1 ![V, X] _ h_mem_hyp_452 (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.convex_measure_mem_lem_12]) (by
    filter_upwards [h_eq_hyp_6070] with i hi
    simpa using hi)
  have hst := hd.matrix_linear_eq_lem_192 W h_step_hyp_7150 hg.1 (W.convex_measure_eq_lem_6700 hP hg hz hs r) hV hiV
  have hcd : W.diff_deriv_eq_lem (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := polynomial_rings_eq_lem_148 _ (convex_measure_eq_zero_lem_338 W hF (r : ℝ≥0) 0) _ (convex_measure_eq_zero_lem_338
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, convex_measure_ne_zero_lem_40 R.n hr, Real.sq_sqrt W.convex_measure_eventually_lem_64]
  exact hst

private theorem convex_measure_le_lem_2086 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804
    i) (hg : W.CoreArithmeticNs3170 𝔖 P) {x y}
    (hx : TowerConstants R 𝔖 x) (hy : TowerConstants R 𝔖 y) {X X' Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y])
    (h' : R.ConvexMeasureNs52 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * expDef_4 R.n r + 4 * expDef_4 R.n r ^ 2) * r * √W.matrix_linear_ne_zero_lem_38 := by
  have h_step_hyp_7150 := core_arithmetic_eq_lem_7640 hP
  have hF : ConvexMeasureNs1988 R ![X, Y] := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have hF' : ConvexMeasureNs1988 R ![X', Y] := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h'
  have hδ := W.convex_measure_le_lem_1504 hP hg hx (X := X) (X₂ := X') (h.core_arithmetic_prop_lem_3572 0) (h'.core_arithmetic_prop_lem_3572 0) hr hc
  have hip : tensorLiouvilleDef_126 (W.ζ r X) (W.ζ r Y) ≤ tensorLiouvilleDef_126 (W.ζ r X') (W.ζ r Y) :=
    ((convex_measure_eq_zero_lem_330 W hF (α := 0) (γ := 1) (by decide) _ _).trans (convex_measure_eq_zero_lem_330 W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := convex_measure_le_lem_1996 W h_step_hyp_7150 hip hδ
  have polynomial_rings_eq_lem_148 := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.convex_measure_mem_lem_12, hy.convex_measure_mem_lem_12])
  have hcd : W.diff_deriv_eq_lem (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := polynomial_rings_eq_lem_148 _ (convex_measure_eq_zero_lem_338 W hF (r : ℝ≥0) 0) _ (convex_measure_eq_zero_lem_338 W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.convex_measure_eq_lem_6328 (X := Y) (z := y) (h.core_arithmetic_prop_lem_3572 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := core_arithmetic_le_lem_2896 R.n r
  have h_dvd_hyp_98 : 0 ≤ 8 * expDef_4 R.n r + 4 * expDef_4 R.n r ^ 2 := by nlinarith
  refine norm_le_lem_1052 (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.matrix_linear_ne_zero_lem_38 ^ 2)) * Real.sq_sqrt h_dvd_hyp_98

private theorem convex_measure_le_lem_2970 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804
    i) (hg : W.CoreArithmeticNs3170 𝔖 P) {x y}
    (hx : TowerConstants R 𝔖 x) (hy : TowerConstants R 𝔖 y) {X Y X₂ Y₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y])
    (h₂ : R.ConvexMeasureNs52 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂)
    (hY : R.IsAbsEqPred2 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ convexMeasureDef_468 R.n r * r *
        √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨X₃, h13, h23, h_le_hyp_1108, h_step_hyp_30934⟩ :=
    convex_measure_exists_of_exp_lem h h₂ (fun i => P i ^ r) (exp_eventually_lem_22 hP (h.2.1 0) r) hX
  have s1 := W.convex_measure_le_lem_2086 hP hg hx hy h h13 hr h_le_hyp_1108
  have s2 := W.convex_measure_le_lem_2086 hP hg hy hx (convex_measure_eq_lem_4558 h13) (convex_measure_eq_lem_4558 h23) hr hY
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_5090 (W.ζ r Y), ConvexMeasureNs1358.convex_measure_eq_lem_5090 (W.ζ r Y₂)] at s2
  have witt_subspace_eq_lem_2272 := W.convex_measure_le_lem_2086 hP hg hx hy h23 h₂ hr h_step_hyp_30934
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) witt_subspace_eq_lem_2272).trans (le_of_eq ?_))
  unfold convexMeasureDef_468
  ring

theorem convex_measure_le_of_card_lem_8 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg :
    W.CoreArithmeticNs3170 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstants R 𝔖 (z α) ∧ 0 < R.matrix_linear_le_lem_4 (z
        α))
    {Z Z₂ : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs52 Z z) (h₂ : R.ConvexMeasureNs52 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.IsAbsEqPred2 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  have hpos : 0 ≤ convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
    unfold convexMeasureDef_468
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → convexMeasureDef_416, R.ConvexMeasureNs52 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.convex_measure_exists_lem_250 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.convex_measure_eq_lem_1530 (h.core_arithmetic_prop_lem_3572 α), ← W.convex_measure_eq_lem_1530 (h₂.core_arithmetic_prop_lem_3572 α)]
    refine (W.convex_measure_le_lem_1504 hP hg (hz α).1 (h.core_arithmetic_prop_lem_3572 α) (h₂.core_arithmetic_prop_lem_3572 α) hr (hc α)).trans ?_
    gcongr
    exact convex_measure_le_lem_288 _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have norm_le_lem_26 : ∀ Z' : σ → convexMeasureDef_416, R.ConvexMeasureNs52 Z' z → R.ConvexMeasureNs52 ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → convexMeasureDef_416, R.ConvexMeasureNs52 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.convex_measure_exists_lem_250 (ConvexMeasureNs1988.convex_measure_eq_lem_6540 hZ') e, ← convex_measure_eq_lem_3130 W (ConvexMeasureNs1988.convex_measure_eq_lem_6540 (norm_le_lem_26 Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, ConvexMeasureNs1358.convex_measure_eq_lem_5054, ConvexMeasureNs1358.convex_measure_eq_lem_5054, ← W.convex_measure_eq_lem_1530 (h.core_arithmetic_prop_lem_3572 (e 0)),
      ← W.convex_measure_eq_lem_1530 (h.core_arithmetic_prop_lem_3572 (e 1)), ← W.convex_measure_eq_lem_1530 (h₂.core_arithmetic_prop_lem_3572 (e 0)), ← W.convex_measure_eq_lem_1530 (h₂.core_arithmetic_prop_lem_3572 (e 1))]
    exact W.convex_measure_le_lem_2970 hP hg (hz (e 0)).1 (hz (e 1)).1 (norm_le_lem_26 Z h) (norm_le_lem_26 Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end ConvexMeasureNs1562

theorem tendsto_eq_lem_334 (n : ℕ) : Tendsto (convexMeasureDef_468 n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => expDef_4 n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold expDef_4
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * expDef_4 n r + 4 * expDef_4 n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end PlacedTensorLiouville.Heights
