module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe452
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart39

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

namespace ConvexMeasureNs1686

variable {n : ℕ} {v : ℤ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {I₀ : Finset CombinatoricsGraphNs16} {L L' : towerBound → ℤ} {η : ℝ}

open ConvexMeasureNs116

omit [W.IsDense] in
private theorem zmod_eq_lem_1002 (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) :
    MatrixLinearNs1134 (fun o => (((MatrixLinearNs1644.E₁ o).val : ℕ) : ZMod (p ^ n))) ∧
      Indep (fun o => (((MatrixLinearNs1644.E₁ o).val : ℕ) : ZMod (p ^ n)))
        (fun o => (h_zmod_hyp_8 o, zmodZmodDef_38 p n (MatrixLinearNs1644.E₁ o), MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) := by
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ fun o => (MatrixLinearNs1644.E₂ o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) := MatrixLinearNs1644.deriv_norm_eventually_lem
  obtain ⟨val_fld_2826, -, hind⟩ := convex_measure_iff_lem_102.1 hU
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (((MatrixLinearNs1644.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmodZmodDef_38 p n (MatrixLinearNs1644.E₁ o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 val_fld_2826 (IsBijCardZmodLtPred p n)
  obtain ⟨h_sum_eq_hyp_28, -, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := convex_measure_iff_lem_102.1 h_step_hyp_18170
  have hY : Indep (fun o => (MatrixLinearNs1644.E₂ o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o))
      (mvpoly_poly_eq_lem_28 (fun o => (((MatrixLinearNs1644.E₁ o).val : ℕ) : ZMod (p ^ n))) fun o => zmodZmodDef_38 p n (MatrixLinearNs1644.E₁ o)) :=
    hind.symm.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => by simp [mvpoly_poly_eq_lem_28, h]
  have h3 := (Indep.convex_measure_eq_lem_18 hY log_height_finrank_eq_zero_of_mvpoly_poly_lem).2
  refine ⟨h_sum_eq_hyp_28, h3.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) fun ω ω' h => ?_⟩
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  simp only [Prod.mk.injEq, h2, h3, h4, and_true]
  rw [← MatrixLinearNs1644.zmod_eq_fld ω, ← MatrixLinearNs1644.zmod_eq_fld ω', h1]

private theorem matrix_linear_eq_of_zmod_lem_174 (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (c : ZMod (p ^ n)) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) (primeZmodDef_20 PolynomialRingsNs2078 n a fun o => h_step_hyp_41600 o + c * h_zmod_hyp_8 o) =
      mass_2 p n a := by
  obtain ⟨h_sum_eq_hyp_28, hI⟩ := zmod_eq_lem_1002 MatrixLinearNs1644
  set Z := fun o => (h_zmod_hyp_8 o, zmodZmodDef_38 p n (MatrixLinearNs1644.E₁ o), MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o) with IsConvexMeasureExistsPred82
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 h_sum_eq_hyp_28 hI fun z => Equiv.addRight ((c - v) * z.1)
  have hL : (fun ω => (Equiv.addRight ((c - v) * (Z ω).1)) (((MatrixLinearNs1644.E₁ ω).val : ℕ) : ZMod (p ^ n))) =
      fun o => h_step_hyp_41600 o + c * h_zmod_hyp_8 o := by
    funext ω
    simp only [Equiv.coe_addRight, IsConvexMeasureExistsPred82, MatrixLinearNs1644.zmod_eq_fld_2 ω]
    ring
  rw [hL] at h_coeff_eq_hyp_48
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => h_step_hyp_41600 o + c * h_zmod_hyp_8 o) Z) := by
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, IsConvexMeasureExistsPred82, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have e1 : h_step_hyp_41600 ω = h_step_hyp_41600 ω' := by rw [h2] at h1; exact add_right_cancel h1
      have e2 : (((MatrixLinearNs1644.E₁ ω).val : ℕ) : ZMod (p ^ n)) = (((MatrixLinearNs1644.E₁ ω').val : ℕ) : ZMod (p ^ n)) := by
        rw [MatrixLinearNs1644.zmod_eq_fld_2, MatrixLinearNs1644.zmod_eq_fld_2, e1, h2]
      simp only [convex_measure_eq_of_zmod_lem_44 e2 h3, h2, h4, h5]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have e1 : h_step_hyp_41600 ω = h_step_hyp_41600 ω' := by
        have a1 := MatrixLinearNs1644.zmod_eq_fld_2 ω
        have a2 := MatrixLinearNs1644.zmod_eq_fld_2 ω'
        rw [h1, a2, h2] at a1
        exact (add_right_cancel a1).symm
      simp only [mvpoly_poly_eq_lem_28, IsConvexMeasureExistsPred82, e1, h1, h2, h3, h4]
  rw [hF]
  exact convex_measure_eq_lem_1614 PolynomialRingsNs2078 ha h_coeff_eq_hyp_48.1 h_coeff_eq_hyp_48.2

private theorem matrix_linear_eq_lem_9602 (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8))
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) (primeZmodDef_20 PolynomialRingsNs2078 n a h_zmod_hyp_8) = mass_2 p n a := by
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₂ fun o => (MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o))) := MatrixLinearNs1644.deriv_norm_eventually_lem
  obtain ⟨-, hY, hind⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨-, -, h2⟩ := convex_measure_iff_lem_102.1 hY
  have hI : Indep h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ fun o => (MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) :=
    (Indep.convex_measure_eq_lem_18 hind h2).2.mono (fun ω ω' h => by rw [← MatrixLinearNs1644.zmod_eq_fld ω, ← MatrixLinearNs1644.zmod_eq_fld ω', h])
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
  have hF : IsMvpolyPolyIdealEqZeroPred12 W (fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 h_zmod_hyp_8 (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ fun o => (MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o))) := by
    apply convex_measure_eq_lem_5488
    · intro ω ω' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [h]
    · intro ω ω' h
      simp only [Prod.mk.injEq] at h
      simp only [mvpoly_poly_eq_lem_28, h]
  rw [hF]
  exact convex_measure_eq_lem_1614 PolynomialRingsNs2078 ha (convex_measure_iff_lem_102.1 h_step_hyp_59994).2.1 hI

theorem core_arithmetic_ne_zero_lem_216 (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) :
    (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂
        primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.IsMvpolyPolyEqPred104 = MatrixLinearNs1644.IsLogNeZeroPred PolynomialRingsNs2078 t lam e om ∧
      (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂
        primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.zmodDef_16 = MatrixLinearNs1644.zmodDef_86 PolynomialRingsNs2078 t lam e om := by
  obtain ⟨-, -, h_mem_hyp_1054, haS⟩ := convex_measure_prop_lem_820 h
  have hpos : ∀ μ ∈ matrix_linear_eq_lem_80 p, 0 < μ := fun μ hμ => by
    rw [hW.1 p] at hμ
    linarith [hμ.1]
  have hi₀ : i₀ ≤ n := by
    have h1 := h.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by
      have := h.polynomial_rings_lt_lem_40
      positivity
    have : (i₀ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have polynomial_rings_lt_lem_106 : ∀ i ≤ n, ∀ μ ∈ matrix_linear_eq_lem_80 p, 1 ≤ polynomial_rings_mem_lem_360 t lam e om n i μ := fun i hi μ hμ => by
    have hc := (convex_measure_lt_lem_294 h (hpos μ hμ) i).2.2.2 hi
    have hy := convex_measure_prop_lem_416 h (hpos μ hμ)
    have hq := (CoreArithmeticNs2462.core_arithmetic_le_lem_2670 hy i).1
    have hω := hy.prop_fld_2124 i
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [CoreArithmeticNs2462.a']
    linarith
  have han : ∀ μ ∈ matrix_linear_eq_lem_80 p, polynomial_rings_mem_lem_360 t lam e om n n μ ≤ 1 := fun μ hμ => by
    have hc := (convex_measure_lt_lem_294 h (hpos μ hμ) n).2.2.2 le_rfl
    have hy := convex_measure_prop_lem_416 h (hpos μ hμ)
    have hT := (CoreArithmeticNs2462.core_arithmetic_eq_zero_lem_694 hy).2 n (Nat.sub_le n 1)
    have hk : CoreArithmeticNs2462.ackermannBound e (polynomial_rings_exists_lem_10 t μ) (absDef_232 lam μ) (coeff_eq_lem_8 om μ) n = 0 := by
      unfold CoreArithmeticNs2462.ackermannBound
      rw [hT]
      split_ifs
      · rfl
      · exact min_eq_left hy.val_fld_5790.le
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]
    simp only [CoreArithmeticNs2462.a', CoreArithmeticNs2462.q, hk, Finset.Ioo_self, Finset.sum_empty, hy.core_arithmetic_eq_zero_lem_84 n hi₀]
    norm_num
  have h_le_hyp_8378 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₂ fun o => (MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o))) := MatrixLinearNs1644.deriv_norm_eventually_lem
  obtain ⟨val_fld_2826, hY, -⟩ := convex_measure_iff_lem_102.1 h_le_hyp_8378
  obtain ⟨val_fld_1674, -, -⟩ := convex_measure_iff_lem_102.1 hY
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp0.ne'⟩
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp0.ne'⟩
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  have hcast : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom hd (ZMod (p ^ n)) x :=
    fun x => by rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  constructor
  · have hU := convex_measure_eq_of_zmod_lem_564 MatrixLinearNs1644.convex_measure_lt_lem_274.1 (v : ZMod (p ^ n))
    exact convex_measure_prop_of_zmod_lem_60 PolynomialRingsNs2078 hW haS h_mem_hyp_1054 polynomial_rings_lt_lem_106 han val_fld_2826 val_fld_1674 MatrixLinearNs1644.zmod_eq_fld_2 MatrixLinearNs1644.zmod_eq_fld hU
  · have hU := convex_measure_eq_of_zmod_lem_564 MatrixLinearNs1644.convex_measure_lt_lem_274.2 ((v + p : ℤ) : ZMod (p ^ n))
    have h_coeff_eq_hyp_48 := MatrixLinearNs1134.wittSubspaceDef_454 h_le_hyp_8378 fun y => Equiv.addRight ((p : ZMod (p ^ (n + 1))) * y.1)
    have hF : MatrixLinearNs1134 fun o => MatrixLinearNs1644.E₁ o + (p : ZMod (p ^ (n + 1))) * MatrixLinearNs1644.E₂ o := by
      have := (convex_measure_iff_lem_102.1 h_coeff_eq_hyp_48).1
      simpa only [mvpoly_poly_eq_lem_28, Equiv.coe_addRight] using this
    have hr : ∀ o, (((MatrixLinearNs1644.E₁ o + (p : ZMod (p ^ (n + 1))) * MatrixLinearNs1644.E₂ o).val : ℕ) : ZMod (p ^ n)) =
        h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o := fun o => by
      rw [hcast, map_add, map_mul, map_natCast, ← hcast, ← hcast, MatrixLinearNs1644.zmod_eq_fld_2, MatrixLinearNs1644.zmod_eq_fld]
      push_cast
      ring
    exact convex_measure_prop_of_zmod_lem_60 PolynomialRingsNs2078 hW haS h_mem_hyp_1054 polynomial_rings_lt_lem_106 han hF val_fld_1674 hr MatrixLinearNs1644.zmod_eq_fld hU


theorem matrix_linear_le_of_log_zmod_lem (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om) (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {M : ℝ} (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : MatrixLinearNs1520 ≤ M) (hη : 0 ≤ η) (s' : OnePoint (ZMod p)) :
    mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n) - 6 * η * M ^ 2 ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') := by
  obtain ⟨hpS, h_mem_hyp_2486, -, -⟩ := convex_measure_prop_lem_1036 h
  set X := fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o) with hX
  set y := zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s' with hy
  have prod_prop_lem := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 W X) (primeZmodDef_20 PolynomialRingsNs2078 n (pS t lam e om n) (absZmodDef_14 h_step_hyp_41600 h_zmod_hyp_8 s'))
    (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_518 t lam e om n) (absZmodDef_26 h_step_hyp_41600 h_zmod_hyp_8 s'))
  have hA : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) (primeZmodDef_20 PolynomialRingsNs2078 n (pS t lam e om n) (absZmodDef_14 h_step_hyp_41600 h_zmod_hyp_8 s')) = mass_2 p n (pS t lam e om n) := by
    rcases s' with _ | s
    · exact matrix_linear_eq_lem_9602 PolynomialRingsNs2078 MatrixLinearNs1644 h_step_hyp_59994 hpS
    · exact matrix_linear_eq_of_zmod_lem_174 PolynomialRingsNs2078 MatrixLinearNs1644 hpS _
  have hB : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_518 t lam e om n) (absZmodDef_26 h_step_hyp_41600 h_zmod_hyp_8 s')) = mass_2 p n (convexMeasureDef_518 t lam e om n) := by
    rcases s' with _ | s
    · have e0 : h_step_hyp_41600 = fun o => h_step_hyp_41600 o + (0 : ZMod (p ^ n)) * h_zmod_hyp_8 o := by
        funext o
        simp
      show tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_518 t lam e om n) h_step_hyp_41600) = _
      have h0 := matrix_linear_eq_of_zmod_lem_174 PolynomialRingsNs2078 MatrixLinearNs1644 h_mem_hyp_2486 0
      rw [← e0] at h0
      exact h0
    · exact matrix_linear_eq_lem_9602 PolynomialRingsNs2078 MatrixLinearNs1644 h_step_hyp_59994 h_mem_hyp_2486
  have h_step_hyp_11366 : mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n) ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W X) y := by
    rw [← hA, ← hB]
    exact prod_prop_lem
  have h_step_hyp_38566 : ∀ i μ, (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (convexMeasureDef_518 t lam e om n i μ : ℝ) ≤ 4 * M := fun i μ => by
    have hb := computable_le_lem_8 h i μ
    constructor <;> linarith [hb.1, hb.2.1]
  have hny : norm_integral_eq_of_measurable_lem y ≤ 6 * M ^ 2 :=
    convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 hW hM hn hnp hpS h_mem_hyp_2486 (fun i μ => (h_step_hyp_38566 i μ).1) (fun i μ => (h_step_hyp_38566 i μ).2)
      (matrix_linear_prop_of_zmod_lem_22 (p := p) h_step_hyp_59994 s').1
  have hd : dist (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ η := by
    rw [dist_comm]
    exact MatrixLinearNs1644.val_fld_1936
  have hab := abs_le_lem_896 y (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
  rw [convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y] at hab
  have mvpoly_poly_tot_deg_le_lem_206 : norm_integral_eq_of_measurable_lem y * dist (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ 6 * M ^ 2 * η :=
    mul_le_mul hny hd dist_nonneg (by positivity)
  have := (abs_le.1 hab).2
  linarith [mvpoly_poly_tot_deg_le_lem_206, this, h_step_hyp_11366]

theorem matrix_linear_le_lem_724 (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.IsMvpolyPolyEqPred104) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + η ∧ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.zmodDef_16) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + η := by
  set X : towerBound → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × MatrixLinearNs1644.ρ × MatrixLinearNs1644.ρ := fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)
    with h_step_hyp_53260
  have hX : Loc X := by
    refine Loc.convex_measure_eq_lem_7476 MatrixLinearNs1644.deriv_norm_eventually_lem.1 fun ω ω' h => ?_
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [h_step_hyp_53260, Prod.mk.injEq, h1, h3, h4, and_true, true_and]
    rw [← MatrixLinearNs1644.zmod_eq_fld ω, ← MatrixLinearNs1644.zmod_eq_fld ω', h2]
  have hp2 : ∀ ω ω', h_zmod_hyp_8 ω = h_zmod_hyp_8 ω' →
      (p : ZMod (p ^ (n + 1))) * MatrixLinearNs1644.E₂ ω = (p : ZMod (p ^ (n + 1))) * MatrixLinearNs1644.E₂ ω' := by
    intro ω ω' h
    rw [← MatrixLinearNs1644.zmod_eq_fld ω, ← MatrixLinearNs1644.zmod_eq_fld ω', ZMod.natCast_eq_natCast_iff] at h
    rw [← ZMod.natCast_zmod_val (MatrixLinearNs1644.E₂ ω), ← ZMod.natCast_zmod_val (MatrixLinearNs1644.E₂ ω')]
    have h' := Nat.ModEq.mul_left' p h
    rw [← pow_succ'] at h'
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have key : ∀ {Δ : Type} (Z : towerBound → Δ), IsConvexMeasureEqPred184 Z X → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + η := by
    intro Δ Z IsConvexMeasureExistsPred82
    have h_step_hyp_45868 : Loc Z := Loc.convex_measure_eq_lem_7476 hX IsConvexMeasureExistsPred82
    have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) := by
      have hsq : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ^ 2 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) ^ 2 := by
        rw [convex_measure_eq_lem_5852 h_step_hyp_45868, convex_measure_eq_lem_5852 hX]
        exact log_card_sum_le_lem_82 hX IsConvexMeasureExistsPred82
      exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W X) ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + η := by
      have ht := dist_triangle (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) 0
      have hn : dist (IsMvpolyPolyIdealEqZeroPred12 W X) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ η := by
        rw [dist_comm]
        exact MatrixLinearNs1644.val_fld_1936
      unfold norm_integral_eq_of_measurable_lem
      linarith
    linarith
  refine ⟨key _ fun ω ω' h => ?_, key _ fun ω ω' h => ?_⟩
  · simp only [h_step_hyp_53260, Prod.mk.injEq] at h
    simp only [ConvexMeasureNs1686.IsMvpolyPolyEqPred104, h.1, h.2.2.1]
  · simp only [h_step_hyp_53260, Prod.mk.injEq] at h
    simp only [ConvexMeasureNs1686.zmodDef_16, h.1, h.2.2.2, hp2 ω ω' h.2.1]

end ConvexMeasureNs1686

theorem zmod_eq_lem_272 {n : ℕ} (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (v : ℤ) :
    ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) h_zmod_hyp_8 := by
  refine ⟨!![1, (v : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two_of], ?_, ?_, 1, fun ω => ?_⟩
  · funext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  · funext ω
    simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  · simp only [Units.val_one, one_mul, absZmodDef_14]
    simp only [zmodZmodDef_58, pow_zero, Nat.div_one]
    rcases n with _ | n
    · have h0 : ∀ x : ZMod (p ^ 0), x.val = 0 := fun x => by
        have := ZMod.val_lt x
        simp only [pow_zero] at this
        omega
      rw [h0, h0]
    · have hd : p ∣ p ^ (n + 1) := dvd_pow_self p (Nat.succ_ne_zero n)
      rw [← ZMod.cast_eq_val, ← ZMod.cast_eq_val]
      have hc : ∀ x : ZMod (p ^ (n + 1)), (ZMod.cast x : ZMod p) = ZMod.castHom hd (ZMod p) x := fun x => rfl
      rw [hc, hc, map_add, map_add, map_mul, map_mul, map_intCast, map_natCast, ZMod.natCast_zmod_val]

theorem zmod_eq_lem_350 {n : ℕ} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {om : ℕ → ℝ → ℝ≥0}
    (hom : ConvexMeasureNs1910 n om) (v : ℤ) :
    primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8 =
      primeZmodDef_20 PolynomialRingsNs2078 n om h_step_hyp_41600 ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8 := by
  have hs := zmod_eq_lem_432 PolynomialRingsNs2078 hom hom 0 (fun m μ _ => by simp) 1 (v : ZMod (p ^ n)) h_step_hyp_59994
  have he : (fun ω => ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * h_step_hyp_41600 ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (v : ZMod (p ^ n)) * h_zmod_hyp_8 ω) =
      fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o := by
    funext ω
    simp
  rw [he] at hs
  exact hs

end AnalyticZeroFree
