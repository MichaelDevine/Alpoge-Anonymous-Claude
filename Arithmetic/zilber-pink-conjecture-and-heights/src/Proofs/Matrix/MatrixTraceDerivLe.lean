import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixSubmoduleLinearMapMem4
import Proofs.Matrix.MatrixComplexFilter8
import Proofs.Matrix.MatrixDetTrace37
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.AuxNs2770
open Matrix Filter Topology aux_sym_6671.L NormedSpace
variable {n : ℕ} {L : MatrixSumStruct n} {x y Y Y' : Fin n → ℝ} {Q T : aux_sym_5046 n ℝ} {s t : ℝ}
theorem aux_sym_8424 (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.aux_sym_7358 a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem aux_sym_9373 (c : aux_sym_6941 Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem eventually_nhds_of_continuous_lem_3 {X : Type} [TopologicalSpace X] {M : X → aux_sym_5046 n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : aux_sym_3583 n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem exp_eq_lem_71 (h : y ∈ aux_sym_8060 L) (v : aux_sym_3583 n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = aux_sym_2332 L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [aux_sym_8511, aux_sym_2332, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((aux_sym_10665.G.exp_lem_50 A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (aux_sym_10665.G.exp_lem_50 A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (aux_sym_10665.G.exp_lem_50 A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def aux_sym_7581 (x y : aux_sym_3583 n ℝ) : ℝ := (aux_sym_2332 L x * aux_sym_2332 L y).trace
variable (L) in
def aux_decl_218 (y Y : aux_sym_3583 n ℝ) : aux_sym_3583 n ℝ := exp (ad L ℝ Y) *ᵥ y
def aux_sym_2758 (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem aux_eq_lem_4171 (s t : ℝ) : aux_sym_2758 s * aux_sym_2758 t = aux_sym_2758 (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold aux_sym_2758
  ring_nf)
theorem aux_lem_1161 : aux_decl_218 L y 0 = y := by rw [aux_decl_218, aux_eq_zero_lem_1359, NormedSpace.exp_zero, one_mulVec]
theorem aux_eq_lem_1033 : aux_sym_7581 L x y = aux_sym_7581 L y x := trace_mul_comm _ _
theorem aux_lem_23029 (p : aux_sym_8204 L y Y) (t : ℝ) : aux_sym_8204 L y (t • Y) := by rw [aux_sym_8204, mulVec_smul, p, smul_neg]
theorem aux_sym_154 (h : x ∈ aux_sym_8060 L) : aux_sym_9137 L x * (aux_sym_2332 L x * aux_sym_2332 L y) = aux_sym_9137 L y := by
  rw [aux_sym_9137, aux_sym_9137, neg_mul, mul_assoc, ← mul_assoc (aux_sym_2332 L x), aux_eq_lem_5418 h.1, one_mul]
variable (h : y ∈ aux_sym_8060 L) (p : aux_sym_8204 L y Y)
include h
theorem aux_eq_lem_15267 : aux_sym_7581 L y y = n := by rw [aux_sym_7581, aux_eq_lem_5418 h.1, trace_one, Fintype.card_fin]
include p
theorem aux_sym_3431 (c : aux_sym_6941 (aux_sym_9137 L y) (ad L ℝ Y)) (t : ℝ) : aux_sym_2332 L (aux_decl_218 L y (t • Y)) = aux_sym_2332 L y * c.F (aux_sym_2758 t) := by
  have := (aux_lem_23029 p t).aux_sym_273 h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, aux_sym_8511, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (aux_sym_2332 L _), ← aux_eq_lem_5418 h.1, mul_assoc, aux_decl_218, this]
  exact congrArg (fun f => aux_sym_2332 L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem aux_sym_522 (c : aux_sym_6941 (aux_sym_9137 L y) (ad L ℝ Y)) (s t : ℝ) : aux_sym_7581 L (aux_decl_218 L y (s • Y)) (aux_decl_218 L y (t • Y)) = (c.F (aux_sym_2758 (t - s))).trace := by
  rw [aux_sym_7581, aux_sym_3431 h p c t, show aux_sym_2758 t = aux_sym_2758 s * aux_sym_2758 (t - s) by rw [aux_eq_lem_4171, add_sub_cancel], map_mul, ← mul_assoc (aux_sym_2332 L y),
    ← aux_sym_3431 h p, ← mul_assoc, show aux_sym_2332 L (aux_decl_218 L y (s • Y)) * _ = 1 from aux_eq_lem_5418 ((aux_lem_23029 p s).exp_mem_lem_19 h).1, one_mul]
theorem conv (hx : x ∈ aux_sym_8060 L) {r : ℝ} (a : aux_sym_7581 L x y < r) (b : aux_sym_7581 L x (aux_decl_218 L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    aux_sym_7581 L x (aux_decl_218 L y (t • Y)) < r := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (aux_sym_2332 L x * aux_sym_2332 L y * c.F f).trace := fun f hf => aux_sym_8424 (aux_lem_13689 hx) (by
    convert (aux_lem_13689 h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (aux_sym_9137 L y), ← map_mul, ← mul_assoc, aux_sym_154 hx]
    exact congrArg (fun f => aux_sym_9137 L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • aux_sym_2758 1 - aux_sym_2758 t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← aux_sym_3431 h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem aux_le_lem_3807 (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    aux_sym_7581 L y (aux_decl_218 L y (s • Y)) * aux_sym_7581 L (aux_decl_218 L y (s • Y)) (aux_decl_218 L y Y) ≤ n * aux_sym_7581 L y (aux_decl_218 L y Y) := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (aux_sym_2758 t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := aux_sym_9373 c (u := aux_sym_2758 (s - 0)) (v := aux_sym_2758 (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [aux_eq_lem_4171, show s - 0 + (1 - s) = 1 - 0 by ring, ← aux_sym_522 h p, ← aux_sym_522 h p, ← aux_sym_522 h p, zero_smul, one_smul, aux_lem_1161] at this
theorem low : n + Y ⬝ᵥ aux_sym_9137 L y *ᵥ Y ≤ aux_sym_7581 L y (aux_decl_218 L y Y) := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (aux_sym_2758 (1 - 0) + aux_sym_2758 (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← aux_sym_522 h p c, zero_smul, one_smul, aux_lem_1161, ← trace_eq_lem_82] at this
  rw [aux_eq_lem_1033 (y := y)] at this
  rw [aux_sym_9137, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : aux_sym_8204 L y Y') (e : aux_decl_218 L y Y = aux_decl_218 L y Y') : Y = Y' := by
  obtain ⟨d⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (T := aux_sym_2332 L y * aux_sym_2332 L (aux_decl_218 L y Y)) (by
    rw [← show (aux_sym_9137 L y)ᵀ = aux_sym_9137 L y from (aux_lem_13689 h).1, ← transpose_mul, aux_sym_154 h, show (aux_sym_9137 L y)ᵀ = aux_sym_9137 L y from (aux_lem_13689 h).1, aux_sym_154 h]
    exact (aux_lem_13689 (p.exp_mem_lem_19 h)).1)
  have k : ∀ Z, aux_sym_8204 L y Z → aux_decl_218 L y Y = aux_decl_218 L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (q.sym h)
    have := aux_sym_3431 h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v aux_sym_6589 => ?_
    rw [d.aux_sym_387 (a := aux_sym_2758 1 a) (by rw [e, this, ← mul_assoc, aux_eq_lem_5418 h.1, one_mul, c.aux_sym_387 aux_sym_6589]), aux_sym_2758, Real.log_exp, aux_sym_8511,
      smul_mulVec, aux_sym_6589, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (aux_injective_lem_139 h ((k Y p rfl).symm.trans (k Y' p' e)))
end aux_sym_6671.aux_sym_2962.AuxNs2770
