module

public import Proofs.CoreArithmetic.CoreArithmeticNs3556CoreArithmeticEq

@[expose] public section

open Polynomial
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556

variable {k : Type} [Field k] {ι : Type}

structure CoreArithmeticStepNs2 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  derivDef_58 : x.natDegree ≤ D
  matrix_exists_lem_224 : y.natDegree ≤ D
  matrix_det_eq_lem_252 : ∀ v ∈ N, PolynomialRingsNs2168 (b v) D (m v) (convexMeasureDef_430 (l v) x y)

def coreArithmeticDef_1610 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem abs_eq_lem_1316 (l : OnePoint k) (c x y : k[X]) : convexMeasureDef_430 l (c * x) (c * y) = c * convexMeasureDef_430 l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem core_arithmetic_eq_lem_23834 (l : OnePoint k) (x y x' y' : k[X]) :
    convexMeasureDef_430 l (x - x') (y - y') = convexMeasureDef_430 l x y - convexMeasureDef_430 l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem nat_deg_le_lem_64 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (convexMeasureDef_430 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem nat_deg_le_lem_28 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (coreArithmeticDef_1610 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem core_arithmetic_eq_lem_76 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = coreArithmeticDef_1610 l x y * convexMeasureDef_430 l x' y' - convexMeasureDef_430 l x y * coreArithmeticDef_1610 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem nat_deg_iff_lem_14 {n : ι → ℕ} : IsNatDegEqZeroPred n N b l D x y ↔ CoreArithmeticStepNs2 (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v core_arithmetic_eq_lem_15176 => (polynomial_rings_iff_lem_258 (nat_deg_le_lem_64 _ h.1 h.2.1)).2 (h.2.2 v core_arithmetic_eq_lem_15176)⟩,
    fun h => ⟨h.derivDef_58, h.matrix_exists_lem_224, fun v core_arithmetic_eq_lem_15176 => (polynomial_rings_iff_lem_258 (nat_deg_le_lem_64 _ h.derivDef_58 h.matrix_exists_lem_224)).1 (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)⟩⟩

theorem CoreArithmeticStepNs2.matrixDef_2 (h : CoreArithmeticStepNs2 m N b l D x y) (v : ι) : (convexMeasureDef_430 (l v) x y).natDegree ≤ D := nat_deg_le_lem_64 _ h.derivDef_58 h.matrix_exists_lem_224

theorem CoreArithmeticStepNs2.mul {m' : ι → ℕ} (h : CoreArithmeticStepNs2 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, PolynomialRingsNs2168 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    CoreArithmeticStepNs2 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.derivDef_58), natDegree_mul_le.trans (add_le_add hc h.matrix_exists_lem_224), fun v core_arithmetic_eq_lem_15176 => by
    rw [abs_eq_lem_1316]
    exact (PolynomialRingsNs2168.mul hc (h.matrixDef_2 v) (he v core_arithmetic_eq_lem_15176) (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)).mono (hm v core_arithmetic_eq_lem_15176)⟩

theorem CoreArithmeticStepNs2.nat_deg_eq_lem (h : CoreArithmeticStepNs2 m N b l D x y) (a : k) : CoreArithmeticStepNs2 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.derivDef_58, (natDegree_C_mul_le _ _).trans h.matrix_exists_lem_224, fun v core_arithmetic_eq_lem_15176 => by
    rw [abs_eq_lem_1316]
    exact (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176).nat_deg_eq_lem a⟩

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_12 (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D x' y') : CoreArithmeticStepNs2 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.derivDef_58 h'.derivDef_58), (natDegree_sub_le _ _).trans (max_le h.matrix_exists_lem_224 h'.matrix_exists_lem_224),
    fun v core_arithmetic_eq_lem_15176 => by
      rw [core_arithmetic_eq_lem_23834]
      exact (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)⟩

theorem CoreArithmeticStepNs2.nat_deg_sum_exists_lem_2 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = prodDef_8 m N b * r := by
  refine nat_deg_sum_exists_lem_4 m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.derivDef_58 h'.matrix_exists_lem_224)) (natDegree_mul_le.trans (add_le_add h.matrix_exists_lem_224 h'.derivDef_58))))
    fun v core_arithmetic_eq_lem_15176 => ?_
  rw [core_arithmetic_eq_lem_76 (l v)]
  refine PolynomialRingsNs2168.core_arithmetic_prop_lem_12 ?_ ?_
  · simpa using PolynomialRingsNs2168.mul (nat_deg_le_lem_28 (l v) h.derivDef_58 h.matrix_exists_lem_224) (h'.matrixDef_2 v) (core_arithmetic_eq_lem_15982 _ _ _) (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)
  · exact PolynomialRingsNs2168.mul (m' := 0) (h.matrixDef_2 v) (nat_deg_le_lem_28 (l v) h'.derivDef_58 h'.matrix_exists_lem_224) (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) (core_arithmetic_eq_lem_15982 _ _ _)

theorem CoreArithmeticStepNs2.log_card_sum_le_lem_2 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.nat_deg_sum_exists_lem_2 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_18 (h : CoreArithmeticStepNs2 m N b l D x y) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs2168 (b v) D (m v + 1) (convexMeasureDef_430 (l v) x y)) :
    CoreArithmeticStepNs2 (m + Pi.single v 1) N b l D x y :=
  ⟨h.derivDef_58, h.matrix_exists_lem_224, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using core_arithmetic_eq_lem_15176
    · simpa [e] using h.matrix_det_eq_lem_252 w hw⟩

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_942 (h : CoreArithmeticStepNs2 m N b l D x y) (v : ι) :
    CoreArithmeticStepNs2 (m + Pi.single v 1) N b l (1 + D) (matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) * x) (matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) * y) := by
  refine h.mul (nat_deg_abs_le_lem_12 (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using nat_deg_iff_lem_20 (b w) 1
  · simpa [e] using core_arithmetic_eq_lem_15982 _ _ _

theorem CoreArithmeticStepNs2.matrix_linear_eq_lem_192 (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (core_arithmetic_eq_lem_15176 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ CoreArithmeticStepNs2 (m + Pi.single v 1) N b l E z w ∧
      CoreArithmeticStepNs2 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (nat_deg_abs_le_lem_20 _).ne_zero hd
  by_cases hx : PolynomialRingsNs2168 (b v) D (m v + 1) (convexMeasureDef_430 (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.core_arithmetic_prop_lem_18 hx, h'.core_arithmetic_prop_lem_942 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : CoreArithmeticStepNs2 m N b l (e + D) (coreArithmeticDef_996 (b v) e * x) (coreArithmeticDef_996 (b v) e * y) :=
      h.mul (nat_deg_abs_le_lem_8 _ _) (e := 0) (fun w _ => core_arithmetic_eq_lem_15982 _ _ _) fun w _ => by simp
    have hu' : ¬ PolynomialRingsNs2168 (b v) (e + D) (m v + 1) (convexMeasureDef_430 (l v) (coreArithmeticDef_996 (b v) e * x) (coreArithmeticDef_996 (b v) e * y)) := by
      rwa [abs_eq_lem_1316, PolynomialRingsNs2168, core_arithmetic_eq_of_nat_deg_lem_12 _ (nat_deg_abs_le_lem_8 _ _) (h.matrixDef_2 v), coprime_abs_ne_lem, one_mul]
    obtain ⟨a, ha⟩ := (hu.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_16 (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) hu'
    rw [← abs_eq_lem_1316, ← core_arithmetic_eq_lem_23834] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.core_arithmetic_prop_lem_942 v, (h'.core_arithmetic_prop_lem_12 (hu.nat_deg_eq_lem a)).core_arithmetic_prop_lem_18 ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem CoreArithmeticStepNs2.order (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ CoreArithmeticStepNs2 m N b l E z w ∧ CoreArithmeticStepNs2 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem core_arithmetic_le_lem_1182 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ CoreArithmeticStepNs2 m N b l D x y ∧ CoreArithmeticStepNs2 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v core_arithmetic_eq_lem_15176 => ?_⟩, ⟨by simp, by simp, fun v core_arithmetic_eq_lem_15176 => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v core_arithmetic_eq_lem_15176]
      exact core_arithmetic_eq_lem_15982 _ _ _
  | succ s ih =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', core_arithmetic_eq_lem_15176] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', tac_step_4⟩ := h.matrix_linear_eq_lem_192 h' hD hd core_arithmetic_eq_lem_15176
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' tac_step_4
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem sum_exists_lem (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ CoreArithmeticStepNs2 m N b l D x y ∧ CoreArithmeticStepNs2 m N b l D' x' y' ∧
      x * y' - y * x' = prodDef_8 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := core_arithmetic_le_lem_1182 m N b l
  obtain ⟨e, r, he, hr, diff_det_eq_of_matrix_lem_6⟩ := h.nat_deg_sum_exists_lem_2 hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [diff_det_eq_of_matrix_lem_6, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.nat_deg_eq_lem _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = prodDef_8 m N b * C (c * c⁻¹) := by rw [diff_det_eq_of_matrix_lem_6, C_mul]; ring
    _ = prodDef_8 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556
