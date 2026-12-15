module
public import Proofs.CoreArithmetic.CoreArithmeticNs3556CoreArithmeticEqPart2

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

private theorem core_arithmetic_eq_lem_3882 (f g : k[X]) : convexMeasureDef_430 OnePoint.infty f g = f := rfl
private theorem core_arithmetic_eq_lem_12176 (c : k) (f g : k[X]) : convexMeasureDef_430 (c : OnePoint k) f g = g - C c * f := rfl

theorem abs_eq_lem_1316 (l : OnePoint k) (c x y : k[X]) : convexMeasureDef_430 l (c * x) (c * y) = c * convexMeasureDef_430 l x y := by
  induction l using OnePoint.rec <;> simp [core_arithmetic_eq_lem_3882, core_arithmetic_eq_lem_12176]
  ring

theorem core_arithmetic_eq_lem_23834 (l : OnePoint k) (x y x' y' : k[X]) :
    convexMeasureDef_430 l (x - x') (y - y') = convexMeasureDef_430 l x y - convexMeasureDef_430 l x' y' := by
  induction l using OnePoint.rec <;> simp [core_arithmetic_eq_lem_3882, core_arithmetic_eq_lem_12176]
  ring

theorem nat_deg_le_lem_64 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (convexMeasureDef_430 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [core_arithmetic_eq_lem_3882] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem nat_deg_le_lem_28 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (coreArithmeticDef_1610 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [coreArithmeticDef_1610]

theorem core_arithmetic_eq_lem_76 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = coreArithmeticDef_1610 l x y * convexMeasureDef_430 l x' y' - convexMeasureDef_430 l x y * coreArithmeticDef_1610 l x' y' := by
  induction l using OnePoint.rec <;> simp [core_arithmetic_eq_lem_3882, core_arithmetic_eq_lem_12176, coreArithmeticDef_1610] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem nat_deg_iff_lem_14 {n : ι → ℕ} : IsNatDegEqZeroPred n N b l D x y ↔ CoreArithmeticStepNs2 (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v core_arithmetic_eq_lem_15176 => (polynomial_rings_iff_lem_258 (nat_deg_le_lem_64 _ hx hy)).2 (h v core_arithmetic_eq_lem_15176)⟩,
    fun h => ⟨h.derivDef_58, h.matrix_exists_lem_224, fun v core_arithmetic_eq_lem_15176 => (polynomial_rings_iff_lem_258 (nat_deg_le_lem_64 _ h.derivDef_58 h.matrix_exists_lem_224)).1 (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)⟩⟩

theorem CoreArithmeticStepNs2.matrixDef_2 (h : CoreArithmeticStepNs2 m N b l D x y) (v : ι) : (convexMeasureDef_430 (l v) x y).natDegree ≤ D :=
  nat_deg_le_lem_64 _ h.derivDef_58 h.matrix_exists_lem_224

theorem CoreArithmeticStepNs2.mul {m' : ι → ℕ} (h : CoreArithmeticStepNs2 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, PolynomialRingsNs2168 (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    CoreArithmeticStepNs2 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.derivDef_58, natDegree_mul_le_of_le hc h.matrix_exists_lem_224, fun v core_arithmetic_eq_lem_15176 => by
    rw [abs_eq_lem_1316]
    exact (PolynomialRingsNs2168.mul hc (h.matrixDef_2 v) (he v core_arithmetic_eq_lem_15176) (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)).mono (hm v core_arithmetic_eq_lem_15176)⟩

theorem CoreArithmeticStepNs2.nat_deg_eq_lem (h : CoreArithmeticStepNs2 m N b l D x y) (a : k) : CoreArithmeticStepNs2 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.derivDef_58, (natDegree_C_mul_le _ _).trans h.matrix_exists_lem_224, fun v core_arithmetic_eq_lem_15176 => by
    rw [abs_eq_lem_1316]
    exact PolynomialRingsNs2168.nat_deg_eq_lem a (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)⟩

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_12 (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D x' y') : CoreArithmeticStepNs2 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.derivDef_58 h'.derivDef_58), (natDegree_sub_le _ _).trans (max_le h.matrix_exists_lem_224 h'.matrix_exists_lem_224),
    fun v core_arithmetic_eq_lem_15176 => by rw [core_arithmetic_eq_lem_23834]; exact PolynomialRingsNs2168.core_arithmetic_prop_lem_12 (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)⟩

theorem CoreArithmeticStepNs2.nat_deg_sum_exists_lem_2 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = prodDef_8 m N b * r := by
  refine nat_deg_sum_exists_lem_4 m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.derivDef_58 h'.matrix_exists_lem_224) (natDegree_mul_le_of_le h.matrix_exists_lem_224 h'.derivDef_58))) fun v core_arithmetic_eq_lem_15176 => ?_
  rw [core_arithmetic_eq_lem_76 (l v) x y x' y']
  exact PolynomialRingsNs2168.core_arithmetic_prop_lem_12 ((PolynomialRingsNs2168.mul (nat_deg_le_lem_28 _ h.derivDef_58 h.matrix_exists_lem_224) (h'.matrixDef_2 v) (core_arithmetic_eq_lem_15982 _ _ _) (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176)).mono (by omega))
    ((PolynomialRingsNs2168.mul (h.matrixDef_2 v) (nat_deg_le_lem_28 _ h'.derivDef_58 h'.matrix_exists_lem_224) (h.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) (core_arithmetic_eq_lem_15982 _ _ _)).mono (by omega))

theorem CoreArithmeticStepNs2.log_card_sum_le_lem_2 (hb : Set.InjOn b N) (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.nat_deg_sum_exists_lem_2 hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_18 (h : CoreArithmeticStepNs2 m N b l D x y) (core_arithmetic_eq_lem_15176 : PolynomialRingsNs2168 (b v) D (m v + 1) (convexMeasureDef_430 (l v) x y)) :
    CoreArithmeticStepNs2 (m + Pi.single v 1) N b l D x y :=
  ⟨h.derivDef_58, h.matrix_exists_lem_224, fun w hw => by
    rcases eq_or_ne w v with rfl | coeff_ne_zero_of_val_lem
    · simpa using core_arithmetic_eq_lem_15176
    · simpa [coeff_ne_zero_of_val_lem] using h.matrix_det_eq_lem_252 w hw⟩

theorem CoreArithmeticStepNs2.core_arithmetic_prop_lem_942 (h : CoreArithmeticStepNs2 m N b l D x y) (v : ι) :
    CoreArithmeticStepNs2 (m + Pi.single v 1) N b l (1 + D) (matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) * x) (matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) * y) :=
  h.mul (nat_deg_abs_le_lem_12 _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | coeff_ne_zero_of_val_lem
    · simpa using nat_deg_iff_lem_20 (b w) 1
    · simpa [coeff_ne_zero_of_val_lem] using core_arithmetic_eq_lem_15982 (b w) 1 (matrix_linear_prop_of_mvpoly_poly_lem_16 (b v))) fun w _ => (add_comm (m w) _).le

theorem CoreArithmeticStepNs2.matrix_linear_eq_lem_192 (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (core_arithmetic_eq_lem_15176 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ CoreArithmeticStepNs2 (m + Pi.single v 1) N b l E z w ∧
      CoreArithmeticStepNs2 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : matrix_linear_prop_of_mvpoly_poly_lem_16 (b v) ≠ 0 := (nat_deg_abs_le_lem_20 _).ne_zero
  by_cases hp : PolynomialRingsNs2168 (b v) D (m v + 1) (convexMeasureDef_430 (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.core_arithmetic_prop_lem_18 hp, h'.core_arithmetic_prop_lem_942 v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (nat_deg_abs_le_lem_8 (b v) e) (fun _ _ => core_arithmetic_eq_lem_15982 _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ PolynomialRingsNs2168 (b v) (e + D) (m v + 1) (convexMeasureDef_430 (l v) (coreArithmeticDef_996 (b v) e * x) (coreArithmeticDef_996 (b v) e * y)) := by
    rwa [PolynomialRingsNs2168, abs_eq_lem_1316, core_arithmetic_eq_of_nat_deg_lem_12 _ (nat_deg_abs_le_lem_8 _ _) (h.matrixDef_2 v), coprime_abs_ne_lem, one_mul]
  obtain ⟨a, ha⟩ := PolynomialRingsNs2168.core_arithmetic_prop_lem_16 (hu.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) (h'.matrix_det_eq_lem_252 v core_arithmetic_eq_lem_15176) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.core_arithmetic_prop_lem_942 v, (h'.core_arithmetic_prop_lem_12 (hu.nat_deg_eq_lem a)).core_arithmetic_prop_lem_18 ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [core_arithmetic_eq_lem_23834, abs_eq_lem_1316]

end Step

theorem CoreArithmeticStepNs2.order (h : CoreArithmeticStepNs2 m N b l D x y) (h' : CoreArithmeticStepNs2 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ CoreArithmeticStepNs2 m N b l E z w ∧ CoreArithmeticStepNs2 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem core_arithmetic_le_lem_1182 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ CoreArithmeticStepNs2 m N b l D x y ∧ CoreArithmeticStepNs2 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : CoreArithmeticStepNs2 m N b l 0 x y :=
      ⟨hx, hy, fun v core_arithmetic_eq_lem_15176 => by rw [Finset.sum_eq_zero_iff.1 hs v core_arithmetic_eq_lem_15176]; exact core_arithmetic_eq_lem_15982 _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', core_arithmetic_eq_lem_15176, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', h_diff_hyp_86⟩ := h.matrix_linear_eq_lem_192 h' hD hd core_arithmetic_eq_lem_15176
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' h_diff_hyp_86
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem sum_exists_lem (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ CoreArithmeticStepNs2 m N b l D x y ∧ CoreArithmeticStepNs2 m N b l D' x' y' ∧
      x * y' - y * x' = prodDef_8 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := core_arithmetic_le_lem_1182 m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.nat_deg_sum_exists_lem_2 hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.nat_deg_eq_lem (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + prodDef_8 m N b * hC⟩

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3556
