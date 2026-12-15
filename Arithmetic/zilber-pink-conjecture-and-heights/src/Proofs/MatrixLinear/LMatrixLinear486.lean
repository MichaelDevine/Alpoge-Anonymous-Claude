import Proofs.MatrixLinear.LCoreArithmeticNs1650

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def matrixLinearDef_486 (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | MatrixLinearNs2128 L y b ∧ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def absDef_232 (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem cont_det_mem_lem {R : Type} [RCLike R] : Continuous (ad L R) := (matrixDef_478 L R).continuous_of_finiteDimensional
theorem det_iff_lem_14 (m : b ∈ matrixLinearDef_486 L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem cont_iff_lem (m : b ∈ matrixLinearDef_486 L y) : y' = absDef_232 L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, absDef_232, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_iff_lem_14 m)],
    fun e => by rw [absDef_232, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_iff_lem_14 m), one_mulVec]⟩
theorem cont_eq_lem_312 (m : b ∈ matrixLinearDef_486 L y) : ContinuousAt (absDef_232 L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (det_iff_lem_14 m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convex_eq_lem_12 : Convex ℝ (matrixLinearDef_486 L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [MatrixLinearNs2128, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ matrix_linear_nonempty_lem_12 L)
include h
theorem matrix_linear_mem_lem_954 : 0 ∈ matrixLinearDef_486 L y ∧ y = absDef_232 L y 0 := by
  have : 0 ∈ matrixLinearDef_486 L y := ⟨by simp [MatrixLinearNs2128], by simpa [sum_eq_zero_lem_176] using matrix_linear_eq_lem_5762 h⟩
  exact ⟨this, (cont_iff_lem this).2 (by simp [sum_eq_zero_lem_176])⟩
theorem matrix_linear_le_lem_42 {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos d))
theorem matrix_linear_exists_lem_150 (p : MatrixLinearNs2128 L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ matrixLinearDef_486 L y ∧ ∃ Y, MatrixLinearNs2128 L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = CoreArithmeticNs1650 L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (matrix_linear_le_lem_42 h s (c.matrix_linear_lt_lem_158 a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (det_eq_lem_278 (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ matrixLinearDef_486 L y := ⟨p, o.matrix_linear_eq_of_abs_lem_16 h _ lt⟩
  exact ⟨m, _, matrix_linear_eq_lem_6326 h _, ((cont_iff_lem m).2 e).trans ((cont_iff_lem m).2 (o.sum_eq_lem_20 h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.complexAnalyticDef_2 h _ _⟩
theorem matrix_linear_exists_lem_1332 (m : b ∈ matrixLinearDef_486 L y) : ∃ Y, MatrixLinearNs2128 L y Y ∧ absDef_232 L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (matrix_linear_exists_lem_150 h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((cont_iff_lem m).1 rfl)).2
theorem matrix_linear_exists_lem_802 (p : MatrixLinearNs2128 L y Y) : ∃ b ∈ matrixLinearDef_486 L y, exp (ad L ℝ Y) *ᵥ y = absDef_232 L y b := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = CoreArithmeticNs1650 L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ matrixLinearDef_486 L y := ⟨matrix_linear_eq_lem_6326 h _, o.matrix_linear_eq_of_abs_lem_16 h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (cont_iff_lem m).2 (o.sum_eq_lem_20 h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem compact_closed_abs_le_lem : IsCompact {b | MatrixLinearNs2128 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a m
    have := matrix_linear_le_lem_42 h s k d
    have := matrix_linear_le_lem_42 h s (p.norm_le_of_matrix_abs_lem_2 h k) fun q => d (by rw [← coeff_abs_eq_zero_lem h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, matrix_linear_eq_lem_12614]
variable (L) in
def MatrixLinearNs1090 (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (MatrixLinearNs2128 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem closed_eq_of_compact_lem {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (MatrixLinearNs1090 L y W) := by
  have := isCompact_iff_compactSpace.1 ((compact_closed_abs_le_lem h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | MatrixLinearNs2128 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixMatrixDef_250 L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem det_ne_zero_lem_88 : MatrixLinearNs1090 L y {y} = absDef_232 L y '' matrixLinearDef_486 L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (matrix_linear_exists_lem_150 h p.1 p.2 e).1, ((cont_iff_lem (matrix_linear_exists_lem_150 h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (cont_iff_lem m).1 e.symm⟩⟩
theorem statement_type_bridge (k : z ∈ matrix_linear_nonempty_lem_12 L) (t : matrixDef_210 L z = matrixDef_210 L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := matrix_linear_eq_lem_4996 (L := L) y z
  rw [matrix_linear_eq_zero_lem_332 h (t ▸ matrix_eq_lem_2460), sum_eq_zero_lem_176] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (matrix_linear_eq_lem_5762 h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, mulVec_sub (matrixDef_210 L y), matrix_eq_lem_2460, ← t, matrix_eq_lem_2460, dotProduct_neg, star_trivial, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_7996,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem closed_eq_lem_2 : matrix_linear_prop_of_mvpoly_poly_lem_2 L y = absDef_232 L y '' matrixLinearDef_486 L y ∧ IsClosed (matrix_linear_prop_of_mvpoly_poly_lem_2 L y) := by
  suffices matrix_linear_prop_of_mvpoly_poly_lem_2 L y = absDef_232 L y '' matrixLinearDef_486 L y from ⟨this, this ▸ det_ne_zero_lem_88 h ▸ closed_eq_of_compact_lem h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convex_eq_lem_12.isPreconnected.image _ fun b m => (cont_eq_lem_312 m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (matrix_linear_mem_lem_954 h).1, (matrix_linear_mem_lem_954 h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := matrix_linear_exists_lem_1332 h m
      exact e ▸ p.matrix_linear_exists_lem_1366 h))
  let W := {z | matrixDef_210 L z = matrixDef_210 L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := matrix_linear_exists_lem_198 (matrix_linear_eq_lem_5762 h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold matrixDef_210; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [matrixMatrixDef_250, neg_mulVec, ← mulVec_mulVec, ← show matrixDef_210 L z = matrixDef_210 L y from m.1, matrix_eq_lem_2460, dotProduct_neg, matrix_linear_eq_lem_12614, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have sum_eq_lem_1946 : ∀ x ∈ absDef_232 L y '' matrixLinearDef_486 L y, x ∉ MatrixLinearNs1090 L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : matrixDef_210 L z = matrixDef_210 L y := t
    obtain ⟨Y, q, r, -⟩ := matrix_linear_exists_lem_1332 h m
    obtain ⟨-, Y', q', r', -⟩ := matrix_linear_exists_lem_150 (y := z) ⟨c, show (matrixMatrixDef_250 L z).PosDef by rw [matrixMatrixDef_250, t]; exact h.2⟩ (by rw [MatrixLinearNs2128, t]; exact p.1)
      (by rw [matrixMatrixDef_250, t]; exact p.2) e
    obtain rfl := matrix_linear_eq_lem_6750 h q (by rw [MatrixLinearNs2128, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (det_ne_zero_lem_88 h ▸ closed_eq_of_compact_lem h isCompact_singleton) (closed_eq_of_compact_lem h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      sum_eq_lem_1946 x m.2.1 m.2.2)).resolve_right fun s => sum_eq_lem_1946 y ⟨0, (matrix_linear_mem_lem_954 h).1, (matrix_linear_mem_lem_954 h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := matrix_linear_le_lem_378 h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := matrix_linear_exists_lem_802 k (Y := Y) (by rw [MatrixLinearNs2128, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [MatrixLinearNs2128, ← t]; exact q.1, by rw [matrixMatrixDef_250, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (cont_iff_lem q).1 e⟩
  · obtain rfl := statement_type_bridge h k t d
    exact .inl ⟨b, q, e.symm⟩

end PureShimura.L
