module

public import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1822Part2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
open CoreArithmeticNs3666 CoreArithmeticNs3634
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {n : ℕ} {η l : ℝ}

theorem core_arithmetic_eq_of_zmod_lem_158 (x y : ConvexMeasureNs1340 W n) {α : ℝ} (hα : 0 ≤ α) (E : towerBound → ZMod (p ^ n)) :
    primeDef_64 α (x E) (y E) = coreArithmeticDef_1216 x y α.toNNReal E := by
  rw [primeDef_64, coreArithmeticDef_1216, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem zmod_exists_lem_20 (x y : ConvexMeasureNs1340 W n) : coreArithmeticDef_1216 x y 1 = y := funext fun E => by simp [coreArithmeticDef_1216]

theorem core_arithmetic_le_lem_1182 {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ∃ E' : towerBound → ZMod (p ^ n), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := by
  obtain ⟨E', h_exp_le_hyp_114, hind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ n)) hE.1
  exact ⟨E', convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, hind.symm⟩⟩

variable [W.IsDense] {D : ConvexMeasureNs90 W}

theorem core_arithmetic_eq_lem_18658 (D : ConvexMeasureNs90 W) (hp : 3 ≤ p) : ConvexMeasureExactNs2 (0 : W.M.F) := by
  simpa using D.convex_measure_prop_lem_1822 hp
    (convex_measure_eq_lem_5760 (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem convex_measure_eq_lem_6354 {x y : ConvexMeasureNs1340 W n} (hx : ConvexMeasureStruct116 x) (hy : Eqv y) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : ℤ) :
    norm_integral_eq_of_measurable_lem (x (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = norm_integral_eq_of_measurable_lem (x E₁) ^ 2 + norm_integral_eq_of_measurable_lem (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE s)
  have key := (convex_measure_eq_lem_7626 hind (hx.coreArithmeticDef_824 _ hL) (fun q _ => (convex_measure_eq_zero_lem_578 q).le)
    (by simpa using hx.coreArithmeticDef_824 _ hL) (hx.eqv.polynomial_rings_exists_lem hL) (closed_abs_eq_lem_2 _).1.zero (hy.polynomial_rings_exists_lem h₂)
    (closed_abs_eq_lem_2 _).1.zero).1
  have e := core_arithmetic_eq_lem_25186 hx.eqv hL (convex_measure_iff_lem_102.1 hE).1
  simp only [convex_measure_eq_lem_2852, norm_integral_eq_of_measurable_lem] at key e ⊢; rw [key, e]

variable (T : CoreArithmeticNs106 D n η l) {j : ℕ}

theorem abs_eq_of_zmod_lem_2 (hp : 3 ≤ p) (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureExactNs2 (T.G j E) := by
  obtain ⟨E', h_exp_le_hyp_114⟩ := core_arithmetic_le_lem_1182 hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [coreArithmeticDef_1216] using (T.convex_measure_prop_lem_1822 j h 0 zero_le_one E E' h_exp_le_hyp_114).1
  · cases j with
    | zero => rw [T.convex_measure_eq_zero_lem_32]; exact core_arithmetic_eq_lem_18658 D hp
    | succ m => simpa [zmod_exists_lem_20] using (T.convex_measure_prop_lem_1822 m m.lt_succ_self 1 le_rfl E E' h_exp_le_hyp_114).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem core_arithmetic_le_of_zmod_lem_14 (h : ConvexMeasureNs1122 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) : ConvexMeasureExactNs2 (primeDef_64 α (T.G j E) (T.G (j + 1) E)) ∧
      norm_integral_eq_of_measurable_lem (primeDef_64 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * absDef_16 η ∧
      dist (primeDef_64 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * absDef_16 η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.convex_measure_eq_lem_6164 j hj _ ha _ ha E hE
  have m1 := T.convex_measure_eq_lem_6164 j hj _ ha 1 le_rfl E hE
  have o := T.convex_measure_eq_lem_6164 j hj 1 le_rfl 1 le_rfl E hE
  rw [zmod_exists_lem_20] at m1 o
  rw [core_arithmetic_eq_of_zmod_lem_158 _ _ hα.1, abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.convex_measure_prop_lem_1822 j hj _ ha E _ (core_arithmetic_le_lem_1182 hE).choose_spec).1, ?_, by push_cast; ring⟩
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by linarith [h.core_arithmetic_le_lem_3084.1, h.val_fld_3528]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) polynomial_rings_lt_lem_158, mul_nonneg (sub_nonneg.2 hα.2) polynomial_rings_lt_lem_158]

variable {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
include hE

omit [W.IsDense] in
theorem core_arithmetic_prop_lem_3838 (hp : 7 ≤ p) {r : ConvexMeasureNs1340 W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) x 6
    ConvexMeasureConeNs14 u ∧ core_arithmetic_prop_lem_2 W (convexMeasureDef_858 η l) u = T.q j (mvpolyPolyDef_42 E₁ E₂ 6) ⊞₂ convexMeasureDef_912 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : towerBound → Δ) (y : Fin 3 → W.M.F), Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z → (∀ v, ConvexMeasureConeNs2 Z (y v)) →
      IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ IsConvexMeasureExistsPred82 p (fun v => (convexMeasureDef_106 v : ℤ)) y 6 := by
  intro x u
  have complex_analytic_ne_zero_lem_6 : coreArithmeticDef_22 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [coreArithmeticDef_22]
  have convexMeasureDef_476 : CombinatoricsGraphNs282 r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.convex_measure_eq_of_zmod_lem_124 j hj, T.prop_fld_660 j hj]
  have h_eq_hyp_620 := (convexMeasureDef_476.smul l.toNNReal).core_arithmetic_eq_of_zmod_lem_110 hE
  have hu : u = zmodDef_6 p (zmodDef_28 p) (convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal r) (ConvexMeasureNs1340.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← complex_analytic_ne_zero_lem_6, ← combinatorics_graph_eq_lem_990]; exact combinatorics_graph_eq_of_zmod_lem_4 (fun i => h_eq_hyp_620 _) 6
  obtain ⟨split, coreArithmeticDef_824, h_eq_hyp_4572⟩ := T.convex_measure_prop_lem_1452 j hj r hr E₁ E₂ hE
  have h_eq_hyp_4352 := (show CombinatoricsGraphNs282 (T.q j) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j)) from T.prop_fld_2078 j hj).core_arithmetic_eq_of_zmod_lem_110 hE 6
  rw [complex_analytic_ne_zero_lem_6] at h_eq_hyp_4352
  refine ⟨hu ▸ coreArithmeticDef_824, by rw [hu]; exact h_eq_hyp_4572.trans h_eq_hyp_4352, fun {Δ} Z y IsConvexMeasureExistsPred82 hy => ?_⟩
  have inj := inj_eq_lem_146 (inj_zmod_lt_lem (p := p) hp)
  let w := Function.extend (fun i => coreArithmeticDef_22 p (convexMeasureDef_106 i : ℤ)) y 0
  have fix : ∀ t ∈ zmodDef_28 p, ConvexMeasureConeNs2 Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (closed_abs_eq_lem_2 Z).1.zero]
  rw [combinatorics_graph_eq_of_zmod_lem_4 (w := fun t => convexMeasureDef_462 (ConvexMeasureNs1340.mul l.toNNReal r) (ConvexMeasureNs1340.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (h_eq_hyp_620 _) (inj.extend_apply y 0 i)),
    combinatorics_graph_eq_of_zmod_lem_4 (w := w) (fun i => inj.extend_apply y 0 i), combinatorics_graph_eq_lem_990, complex_analytic_ne_zero_lem_6, split Z w _ _ IsConvexMeasureExistsPred82 fix, hu]

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem core_arithmetic_prop_of_exp_lem_12 (h : ConvexMeasureNs1122 p η l) {α : ℝ} (hα : 2 * Real.exp (absDef_16 η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      zmodDef_76 η l • (primeDef_64 α (T.G j (mvpolyPolyDef_42 E₁ E₂ (c v))) (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * norm_integral_eq_of_measurable_lem (x v)) ^ 2 - norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p c x s) ^ 2 ≤ 2 * k * lo η l * (polynomial_rings_prop_lem_12 η l - lo η l)) ∧
    dist (((k : ℝ≥0) * zmodDef_76 η l)⁻¹ • IsConvexMeasureExistsPred82 p c x s)
      (primeDef_64 (α - 1 / k) (T.G j (mvpolyPolyDef_42 E₁ E₂ s)) (T.G (j + 1) (mvpolyPolyDef_42 E₁ E₂ s)) ⊞₂
        primeDef_64 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * absDef_16 η) / k := by
  intro x
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eq_hyp_7096 : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (absDef_16 η), h.core_arithmetic_le_lem_3084.1, h.val_fld_3528])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans h_eq_hyp_7096
  have h_eq_hyp_9322 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := card_zmod_eq_lem_24 hc
  obtain ⟨n1, -, d1⟩ := T.convex_measure_prop_of_exp_card_lem_6 j hj _ ha (convexMeasureDef_14 p c) E₁ E₂ (coreArithmeticDef_22 p s) hE
    (by rw [card, h_eq_hyp_9322]; exact (div_le_iff₀' kpos).1 hα)
  have sh : CombinatoricsGraphNs282 (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.convex_measure_eq_lem_5984 j hj _ ha
  have convexMeasureDef_152 : ∀ i, zmodDef_76 η l • convexMeasureDef_462 (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (coreArithmeticDef_22 p (c i)) =
      x i := fun i => by rw [sh.core_arithmetic_eq_of_zmod_lem_110 hE, ← core_arithmetic_eq_of_zmod_lem_158 _ _ α0]
  have m1 := (T.convex_measure_prop_lem_406 j hj _ ha).1
  have h_eq_hyp_7748 := T.convex_measure_le_lem_3974 j hj.le
  rw [combinatorics_graph_eq_of_zmod_lem_4
    (w := fun t => zmodDef_76 η l • convexMeasureDef_462 (coreArithmeticDef_1216 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) convexMeasureDef_152]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [zmodDef_76] at *
    rw [n1, ← convexMeasureDef_152 v, convex_measure_eq_lem_6884, convex_measure_eq_lem_6884, mul_pow, mul_pow, mul_pow, sh.core_arithmetic_eq_of_zmod_lem_110 hE, sh.core_arithmetic_eq_of_zmod_lem_110 hE,
      convex_measure_eq_lem_6354 m1 h_eq_hyp_7748.eqv hE, convex_measure_eq_lem_6354 m1 h_eq_hyp_7748.eqv hE, h_eq_hyp_9322]
    have b : 0 ≤ lo η l ∧ lo η l ≤ polynomial_rings_prop_lem_12 η l := by
      unfold lo polynomial_rings_prop_lem_12; constructor <;> nlinarith [h.sqrtNormIntegralDef, h.val_fld_3528, h.val_fld_1200]
    have : 0 ≤ lo η l * (polynomial_rings_prop_lem_12 η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, h_eq_hyp_9322, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have log_sum_prod_exists_lem := T.convex_measure_prop_lem_406 j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have abs_mem_lem_350 := CombinatoricsGraphNs282.trans (fun L L' => T.convex_measure_eq_lem_5984 j hj _ hsub L L')
      (T.convex_measure_prop_lem_406 j hj _ hsub).1.eqv h_eq_hyp_7748 log_sum_prod_exists_lem.1.eqv log_sum_prod_exists_lem.2.2
    rwa [abs_mem_lem_350.core_arithmetic_eq_of_zmod_lem_110 hE, sub, inv, ← core_arithmetic_eq_of_zmod_lem_158 _ _ (sub_nonneg.2 h_eq_hyp_7096),
      ← core_arithmetic_eq_of_zmod_lem_158 _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem core_arithmetic_le_lem_6334 (s : ℤ) :
    dist (IsConvexMeasureExistsPred82 p c (fun v => T.q j (mvpolyPolyDef_42 E₁ E₂ (c v)) ⊞₂ convexMeasureDef_912 η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (mvpolyPolyDef_42 E₁ E₂ s) ⊞₂ convexMeasureDef_912 η l • T.G j E₂)) ≤ 7 * l * √(absDef_16 η) := by
  have sh : CombinatoricsGraphNs282 (T.q j) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j)) := T.prop_fld_2078 j hj
  have card := card_zmod_eq_lem_24 hc
  have key := T.convex_measure_prop_of_card_zmod_lem_12 j hj (convexMeasureDef_14 p c) E₁ E₂ (coreArithmeticDef_22 p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.core_arithmetic_eq_of_zmod_lem_110 hE] at key
  rwa [combinatorics_graph_eq_of_zmod_lem_4 (w := convexMeasureDef_462 (T.q j) (ConvexMeasureNs1340.mul (PolynomialRingsNs1156 η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (mvpolyPolyDef_42 E₁ E₂ (c v)) ⊞₂ convexMeasureDef_912 η l • T.G j E₂) (fun i => sh.core_arithmetic_eq_of_zmod_lem_110 hE (c i)) s]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200
