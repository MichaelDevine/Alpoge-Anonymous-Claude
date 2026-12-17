import Proofs.Matrix.MatrixSubmoduleLinearMap31

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : MatrixSumStruct n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def aux_sym_3452 (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | aux_sym_8204 L y b ∧ (aux_sym_9137 L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def aux_sym_4184 (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem continuous_lem_83 {R : Type} [RCLike R] : Continuous (ad L R) := (aux_sym_5248 L R).continuous_of_finiteDimensional
theorem det_lem_37 (m : b ∈ aux_sym_3452 L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem aux_iff_lem_883 (m : b ∈ aux_sym_3452 L y) : y' = aux_sym_4184 L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, aux_sym_4184, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (det_lem_37 m)],
    fun e => by rw [aux_sym_4184, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_lem_37 m), one_mulVec]⟩
theorem continuous_lem_189 (m : b ∈ aux_sym_3452 L y) : ContinuousAt (aux_sym_4184 L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (det_lem_37 m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convex_lem_10 : Convex ℝ (aux_sym_3452 L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [aux_sym_8204, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, aux_sym_5935, aux_sym_8511, aux_sym_8511]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ aux_sym_8060 L)
include h
theorem aux_lem_11511 : 0 ∈ aux_sym_3452 L y ∧ y = aux_sym_4184 L y 0 := by
  have : 0 ∈ aux_sym_3452 L y := ⟨by simp [aux_sym_8204], by simpa [aux_eq_zero_lem_1359] using aux_lem_13689 h⟩
  exact ⟨this, (aux_iff_lem_883 this).2 (by simp [aux_eq_zero_lem_1359])⟩
theorem aux_lem_507 {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((aux_lem_13689 h).dotProduct_mulVec_pos d))
theorem exp_eq_zero_lem_2 (p : aux_sym_8204 L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ aux_sym_3452 L y ∧ ∃ Y, aux_sym_8204 L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = aux_sym_4240 L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (aux_lem_507 h s (c.aux_eq_lem_5794 a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (aux_sym_8482 (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ aux_sym_3452 L y := ⟨p, o.aux_sym_9349 h _ lt⟩
  exact ⟨m, _, aux_lem_14953 h _, ((aux_iff_lem_883 m).2 e).trans ((aux_iff_lem_883 m).2 (o.aux_sym_110 h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.aux_sym_260 h _ _⟩
theorem exp_eq_zero_lem_11 (m : b ∈ aux_sym_3452 L y) : ∃ Y, aux_sym_8204 L y Y ∧ aux_sym_4184 L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (exp_eq_zero_lem_2 h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((aux_iff_lem_883 m).1 rfl)).2
theorem exp_eq_lem_62 (p : aux_sym_8204 L y Y) : ∃ b ∈ aux_sym_3452 L y, exp (ad L ℝ Y) *ᵥ y = aux_sym_4184 L y b := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = aux_sym_4240 L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ aux_sym_3452 L y := ⟨aux_lem_14953 h _, o.aux_sym_9349 h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (aux_iff_lem_883 m).2 (o.aux_sym_110 h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem compact_le_lem_2 : IsCompact {b | aux_sym_8204 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine aux_sym_1588 (aux_lem_13689 h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.aux_sym_7358 a m
    have := aux_lem_507 h s k d
    have := aux_lem_507 h s (p.aux_sym_7358 h k) fun q => d (by rw [← aux_decl_268 h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [aux_sym_9137, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, trace_eq_lem_82]
variable (L) in
def aux_sym_4230 (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (aux_sym_8204 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem of_compact_lem {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (aux_sym_4230 L y W) := by
  have := isCompact_iff_compactSpace.1 ((compact_le_lem_2 h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | aux_sym_8204 L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (aux_sym_9137 L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem aux_eq_lem_8454 : aux_sym_4230 L y {y} = aux_sym_4184 L y '' aux_sym_3452 L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (exp_eq_zero_lem_2 h p.1 p.2 e).1, ((aux_iff_lem_883 (exp_eq_zero_lem_2 h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (aux_iff_lem_883 m).1 e.symm⟩⟩
theorem aux_sym_1626 (k : z ∈ aux_sym_8060 L) (t : aux_sym_2332 L z = aux_sym_2332 L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := aux_eq_lem_5927 (L := L) y z
  rw [aux_eq_zero_lem_480 h (t ▸ aux_eq_lem_13542), aux_eq_zero_lem_1359] at c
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
  have r := (aux_lem_13689 h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [aux_sym_9137, neg_mulVec, ← mulVec_mulVec, mulVec_sub (aux_sym_2332 L y), aux_eq_lem_13542, ← t, aux_eq_lem_13542, dotProduct_neg, star_trivial, trace_eq_lem_82, aux_sym_6328,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem aux_lem_2630 : aux_sym_94 L y = aux_sym_4184 L y '' aux_sym_3452 L y ∧ IsClosed (aux_sym_94 L y) := by
  suffices aux_sym_94 L y = aux_sym_4184 L y '' aux_sym_3452 L y from ⟨this, this ▸ aux_eq_lem_8454 h ▸ of_compact_lem h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convex_lem_10.isPreconnected.image _ fun b m => (continuous_lem_189 m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (aux_lem_11511 h).1, (aux_lem_11511 h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := exp_eq_zero_lem_11 h m
      exact e ▸ p.exp_mem_lem_19 h))
  let W := {z | aux_sym_2332 L z = aux_sym_2332 L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := aux_sym_1588 (aux_lem_13689 h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold aux_sym_2332; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [aux_sym_9137, neg_mulVec, ← mulVec_mulVec, ← show aux_sym_2332 L z = aux_sym_2332 L y from m.1, aux_eq_lem_13542, dotProduct_neg, trace_eq_lem_82, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have aux_sym_8253 : ∀ x ∈ aux_sym_4184 L y '' aux_sym_3452 L y, x ∉ aux_sym_4230 L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : aux_sym_2332 L z = aux_sym_2332 L y := t
    obtain ⟨Y, q, r, -⟩ := exp_eq_zero_lem_11 h m
    obtain ⟨-, Y', q', r', -⟩ := exp_eq_zero_lem_2 (y := z) ⟨c, show (aux_sym_9137 L z).PosDef by rw [aux_sym_9137, t]; exact h.2⟩ (by rw [aux_sym_8204, t]; exact p.1)
      (by rw [aux_sym_9137, t]; exact p.2) e
    obtain rfl := eq_of_exp_lem_6 h q (by rw [aux_sym_8204, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (aux_eq_lem_8454 h ▸ of_compact_lem h isCompact_singleton) (of_compact_lem h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      aux_sym_8253 x m.2.1 m.2.2)).resolve_right fun s => aux_sym_8253 y ⟨0, (aux_lem_11511 h).1, (aux_lem_11511 h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := aux_sym_1814 h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := exp_eq_lem_62 k (Y := Y) (by rw [aux_sym_8204, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [aux_sym_8204, ← t]; exact q.1, by rw [aux_sym_9137, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (aux_iff_lem_883 q).1 e⟩
  · obtain rfl := aux_sym_1626 h k t d
    exact .inl ⟨b, q, e.symm⟩

end aux_sym_6671.L
