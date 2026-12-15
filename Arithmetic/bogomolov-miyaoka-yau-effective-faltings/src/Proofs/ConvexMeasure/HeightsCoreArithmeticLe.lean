module

public import Proofs.ConvexMeasure.HeightsConvexMeasureExists
import Proofs.ConvexMeasure.ConvexMeasureNs678Only

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights

open ConvexMeasureNs2052 ConvexMeasureNs678

private theorem core_arithmetic_le_lem_2896 (n r : ℕ) : 0 ≤ expDef_4 n r := Real.sqrt_nonneg _

private theorem convex_measure_ne_zero_lem_40 (n : ℕ) {r : ℕ} (hr : 0 < r) : (expDef_4 n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, expDef_4, Real.sq_sqrt (by positivity)]
  field_simp

private theorem convex_measure_le_lem_288 (n r : ℕ) : expDef_4 n r ≤ convexMeasureDef_468 n r := by
  have h0 := core_arithmetic_le_lem_2896 n r
  have h : expDef_4 n r ≤ √(8 * expDef_4 n r + 4 * expDef_4 n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [convexMeasureDef_468]
  linarith

namespace ConvexMeasureNs1562
variable {R : ConvexMeasureNs2052} (W : ConvexMeasureNs1562 R)

private theorem convex_measure_eventually_lem_64 : 0 ≤ W.matrix_linear_ne_zero_lem_38 := mul_nonneg R.n.cast_nonneg W.val_fld_4552.le

theorem convex_measure_prop_of_exp_abs_lem {𝔭 : CoreArithmeticNs226} (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) {𝔖} (hc : W.ConvexMeasureStruct78 𝔭 𝔖) {r z} (hl : W.IsPrimePrimeEqPred 𝔭 𝔖 r z) {X L Y V : convexMeasureDef_416}
    {val_fld_6270 submoduleZmodSubmoduleDef} (hX : R.ConvexMeasureNs40 X val_fld_6270) (hL : R.ConvexMeasureNs40 L submoduleZmodSubmoduleDef) (hX' : val_fld_6270 ∈ 𝔖) (hL' : submoduleZmodSubmoduleDef ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : convexMeasureDef_58} (hβ : R.ConvexMeasureNs88 β) (h_ne_zero_hyp_1696 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_step_hyp_41426 : R.ConvexMeasureNs834 L (β • X + (𝔭.sumDef_10 ^ r) • Y)) (hb : R.Below Y fun i => Real.exp (z r i) / R.J i)
    (h_eq_hyp_6070 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (val_fld_6270 i) ≤ Real.exp (z 0 i))
    (hV : R.ConvexMeasureNs40 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) CoreArithmeticInjNs2) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 + 8 * r * W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : ConvexMeasureNs1548 R 𝔭 r z X L Y val_fld_6270 submoduleZmodSubmoduleDef β := ⟨hX, hL, hY, hβ, h_ne_zero_hyp_1696, h_step_hyp_41426, hb, h_eq_hyp_6070⟩
  have hi' : R.ConvexMeasureNs492 V ![X, L, Y] := convex_measure_prop_lem_768 (hV.1 ()) d.core_arithmetic_eq_lem_236 fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.matrix_linear_ne_zero_lem_38 + 8 * r * W.diff_deriv_eq_lem 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.convex_measure_eventually_lem_64
    have := W.convex_measure_le_lem_2294 h_step_hyp_14842 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (convex_measure_le_lem_2458 W h_step_hyp_14842 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← convex_measure_eq_lem_2994 W h_step_hyp_14842 (X := X) (convex_measure_prop_lem_512 hV d.core_arithmetic_eq_lem_236 hi' 0 hX) (convex_measure_prop_lem_512 hV' d.core_arithmetic_eq_lem_236 hi'' 0 hX)
    (d.convex_measure_prop_lem_236 hV hi').1]
  exact d.matrix_linear_eq_lem_192 W h_step_hyp_14842 hc hl hV' hi''

def TowerConstants (R : ConvexMeasureNs2052) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstants.convex_measure_mem_lem_12 {𝔖} {z : ℕ → ℝ} (h : TowerConstants R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem convex_measure_eq_lem_6700 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P)
    {z} (hz : TowerConstants R 𝔖 z) (hs : R.ConvexMeasureNs764 z) (r : ℕ) :
    W.IsPrimePrimeEqPred (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i := by
  refine ⟨fun α _ => ⟨hz _, log_eventually_lem hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * IsConvexMeasureEqZeroPred14 R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i) := by
    filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
    rw [← tendsto_exp_eq_lem matrix_eq_zero_lem_168, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi hPi matrix_eq_zero_lem_168
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.matrix_linear_mem_lem_464 hPi matrix_eq_zero_lem_168).2.2.2
  calc R.J i * ((CoreArithmeticNs226.fin P).sumDef_10 i : ℝ) = R.J i * P i := by simp [CoreArithmeticNs226.sumDef_10]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ matrix_eq_zero_lem_168 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem exp_eventually_lem_4 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * IsConvexMeasureEqZeroPred14 R i) := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
  rw [Real.exp_add, Real.exp_nat_mul, tendsto_exp_eq_lem matrix_eq_zero_lem_168, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (exp_le_lem_310 matrix_eq_zero_lem_168) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ matrix_eq_zero_lem_168 two_ne_zero, convex_measure_le_lem_246 matrix_eq_zero_lem_168]

theorem convex_measure_le_lem_1504 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P) {z}
    (hz : TowerConstants R 𝔖 z) {X X₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs40 X z) (h₂ : R.ConvexMeasureNs40 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ expDef_4 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  have hl := W.convex_measure_eq_lem_6700 hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have val_fld_2586 := convex_measure_prop_lem_1372 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, coreArithmeticDef_68 Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, val_fld_2586 i]
  obtain ⟨V, hV, hi⟩ := core_arithmetic_eq_lem_5888 l (hl.1 0 r.zero_le).2
  have h_eq_hyp_6070 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * IsConvexMeasureEqZeroPred14 R i) := by
    filter_upwards [exp_eventually_lem_4 (R := R) z (k := r + 1 - 0) (by omega), ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
    linarith [mul_pos matrix_eq_zero_lem_168 (Real.exp_pos (z i))]
  have d : ConvexMeasureNs1548 R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * IsConvexMeasureEqZeroPred14 R i) X X₂ (coreArithmeticDef_68 Q X X₂) z z 1 := by
    refine ⟨h, h₂, val_fld_2586, abs_eq_lem_138 1, Eventually.of_forall fun _ => one_ne_zero, ?_, convex_measure_prop_of_exp_lem_14 Q h h₂ ?_, ?_⟩
    · have e : (CoreArithmeticNs226.fin P).sumDef_10 ^ r = IsAbelianHeightsLePred24 Q := funext fun i => by simp [CoreArithmeticNs226.sumDef_10, Q]
      rw [one_smul, e]
      exact exp_eventually_lem_6 hc
    · filter_upwards [exp_eventually_lem_4 (R := R) z (k := r + 1 - r) (by omega), ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
      rw [le_div_iff₀ matrix_eq_zero_lem_168]
      linarith
    · simpa using h_eq_hyp_6070
  have core_arithmetic_eq_lem_23628 := W.convex_measure_prop_of_exp_abs_lem (core_arithmetic_eq_lem_7640 hP) hg.1 hl h h₂ hz.convex_measure_mem_lem_12 hz.convex_measure_mem_lem_12 val_fld_2586 d.exp d.ne d.form d.below d.matrix_linear_mem_of_mvpoly_poly_lem_134 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ConvexMeasureNs492 V ![X, X₂, coreArithmeticDef_68 Q X X₂] := convex_measure_prop_lem_768 (hV.1 ()) l hi
  have coreArithmeticDef_800 : R.ConvexMeasureNs52 ![V, X] _ := convex_measure_prop_lem_512 hV l hi' 0 h
  have lin_indep_exists_lem : ConvexMeasureNs1988 R ![V + (1 : convexMeasureDef_58) • X, V] :=
    convex_measure_prop_lem_1202 (.convex_measure_eq_lem_6540 (convex_measure_eq_lem_4558 coreArithmeticDef_800)) d.exp d.ne (d.convex_measure_prop_lem_236 hV hi').1
  rw [one_smul] at lin_indep_exists_lem core_arithmetic_eq_lem_23628
  have clean : W.CoreArithmeticNs130 (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ coreArithmeticDef_800 (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.convex_measure_mem_lem_12⟩) h_eq_hyp_6070
  have hcd : W.diff_deriv_eq_lem (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (convex_measure_eq_zero_lem_338 W lin_indep_exists_lem r 0) _ (convex_measure_eq_zero_lem_338 W lin_indep_exists_lem 1 1)
  rw [hcd, mul_zero, add_zero, ← convex_measure_ne_zero_lem_40 R.n hr, ← Real.sq_sqrt W.convex_measure_eventually_lem_64, ← mul_pow] at core_arithmetic_eq_lem_23628
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (core_arithmetic_le_lem_2896 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 core_arithmetic_eq_lem_23628

private theorem convex_measure_le_lem_2086 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P) {x y}
    (hx : TowerConstants R 𝔖 x) (hy : TowerConstants R 𝔖 y) {X X' Y : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y])
    (h' : R.ConvexMeasureNs52 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.IsAbsEqPred2 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * expDef_4 R.n r + 4 * expDef_4 R.n r ^ 2) * r * √W.matrix_linear_ne_zero_lem_38 := by
  have lin_indep_exists_lem := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have p : tensorLiouvilleDef_126 (W.ζ r X) (W.ζ r Y) = 0 := convex_measure_eq_zero_lem_330 W lin_indep_exists_lem zero_ne_one r r
  have p' : tensorLiouvilleDef_126 (W.ζ r X') (W.ζ r Y) = 0 := convex_measure_eq_zero_lem_330 W (.convex_measure_eq_lem_6540 h') zero_ne_one r r
  have hcd : W.diff_deriv_eq_lem (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.convex_measure_mem_lem_12, hy.convex_measure_mem_lem_12⟩) _ (convex_measure_eq_zero_lem_338 W lin_indep_exists_lem r 0) _ (convex_measure_eq_zero_lem_338 W lin_indep_exists_lem r 1)
  have h4 := convex_measure_le_lem_1996 W (core_arithmetic_eq_lem_7640 hP) (p.trans p'.symm).le (W.convex_measure_le_lem_1504 hP hg hx (h.core_arithmetic_prop_lem_3572 0) (h'.core_arithmetic_prop_lem_3572 0) hr hc)
  rw [hcd, show norm_integral_eq_of_measurable_lem (W.ζ r Y) = _ from W.convex_measure_eq_lem_6328 (h.core_arithmetic_prop_lem_3572 1) r, NNReal.coe_natCast] at h4
  have h0 := core_arithmetic_le_lem_2896 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem convex_measure_le_lem_2970 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P) {x y}
    (hx : TowerConstants R 𝔖 x) (hy : TowerConstants R 𝔖 y) {X Y X₂ Y₂ : convexMeasureDef_416} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y])
    (h₂ : R.ConvexMeasureNs52 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.IsAbsEqPred2 (fun i => P i ^ r) X X₂)
    (hY : R.IsAbsEqPred2 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := convex_measure_exists_of_exp_lem h h₂ _ (exp_eventually_lem_22 hP (h.2.1 0) r) hX
  have s₁ := W.convex_measure_le_lem_2086 hP hg hx hy h c₁ hr e₁
  have s₂ := W.convex_measure_le_lem_2086 hP hg hy hx (convex_measure_eq_lem_4558 c₁) (convex_measure_eq_lem_4558 c₂) hr hY
  have s₃ := W.convex_measure_le_lem_2086 hP hg hx hy c₂ h₂ hr e₂
  rw [ConvexMeasureNs1358.convex_measure_eq_lem_5090 (W.ζ r Y), ConvexMeasureNs1358.convex_measure_eq_lem_5090 (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [convexMeasureDef_468]
  ring

theorem convex_measure_le_of_card_lem_8 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) (hg : W.CoreArithmeticNs3170 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstants R 𝔖 (z α) ∧ 0 < R.matrix_linear_le_lem_4 (z α))
    {Z Z₂ : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs52 Z z) (h₂ : R.ConvexMeasureNs52 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.IsAbsEqPred2 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  have scale : ∀ {Z : σ → convexMeasureDef_416}, ConvexMeasureNs1988 R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun IsConvexMeasureExistsPred82 => by
    rw [← W.convex_measure_eq_lem_2714 IsConvexMeasureExistsPred82]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have lin_indep_exists_lem := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  have h_eq_hyp_2514 := ConvexMeasureNs1988.convex_measure_eq_lem_6540 h₂
  rw [scale lin_indep_exists_lem, scale h_eq_hyp_2514]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((core_arithmetic_le_lem_2896 _ _).trans (convex_measure_le_lem_288 _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.convex_measure_exists_lem_250 lin_indep_exists_lem e, ← W.convex_measure_exists_lem_250 h_eq_hyp_2514 e]
    refine (W.convex_measure_le_lem_1504 hP hg (hz (e ())).1 (h.core_arithmetic_prop_lem_3572 _) (h₂.core_arithmetic_prop_lem_3572 _) hr (hc _)).trans ?_
    gcongr
    exact convex_measure_le_lem_288 _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.ConvexMeasureNs52 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.ConvexMeasureNs52 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.convex_measure_exists_lem_250 lin_indep_exists_lem e, ← W.convex_measure_exists_lem_250 h_eq_hyp_2514 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, convex_measure_eq_lem_3130 W (.convex_measure_eq_lem_6540 c), convex_measure_eq_lem_3130 W (.convex_measure_eq_lem_6540 c₂)]
    exact W.convex_measure_le_lem_2970 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end ConvexMeasureNs1562
theorem tendsto_eq_lem_334 (n : ℕ) : Tendsto (convexMeasureDef_468 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (expDef_4 n) atTop (𝓝 0) := by
    unfold expDef_4
    simpa using inner.sqrt
  unfold convexMeasureDef_468
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end PlacedTensorLiouville.Heights
