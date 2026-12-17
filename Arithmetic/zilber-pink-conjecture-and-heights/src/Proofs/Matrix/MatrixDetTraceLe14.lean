import Proofs.Matrix.MatrixDetSubmoduleNeZero19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix Finset aux_sym_8460 aux_sym_5898
open L (aux_sym_10576 aux_eq_lem_10312 aux_eq_lem_5927 aux_eq_lem_14178 aux_sym_8511 aux_eq_lem_3627 aux_eq_lem_8861)

theorem aux_sym_10411 {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (aux_sym_3583 n K)} {R : AuxNs2394 L T} {e p : aux_sym_5046 n K}
  {s x y : aux_sym_3583 n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def aux_sym_225 (v : Val K) (y : aux_sym_3583 n K) : ℝ := ⨆ i, v.ν (y i)
theorem aux_lem_20005 : 0 ≤ aux_sym_225 v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem aux_lem_25313 : AuxNs34 v (aux_sym_225 v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem aux_lem_18451 (h : AuxNs34 v r y) (p : 0 ≤ r) : aux_sym_225 v y ≤ r := Real.iSup_le h p
theorem aux_eq_lem_9953 (c : K) : aux_sym_225 v (c • y) = v.ν c * aux_sym_225 v y := by
  simp only [aux_sym_225, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem aux_lem_9971 (h : y ≠ 0) : 0 < aux_sym_225 v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (aux_lem_25313 i)
theorem aux_le_lem_5463 : aux_sym_225 v (ad L K x *ᵥ y) ≤ aux_sym_225 v x * aux_sym_225 v y := aux_lem_18451 (aux_sym_8736.aux_sym_317 (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact aux_le_lem_93 _ aux_lem_20005 fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (AuxNs5756.of_matrix_lem_373 (L.c k) i j)).trans (aux_lem_25313 k))) aux_lem_25313 aux_lem_20005 aux_lem_20005) (mul_nonneg aux_lem_20005 aux_lem_20005)
theorem aux_lem_15299 (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : aux_sym_225 v x * aux_sym_225 v y ≤ r := by
  rw [aux_sym_225, Real.iSup_mul_of_nonneg aux_lem_20005]
  exact Real.iSup_le (fun j => by rw [aux_sym_225, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem aux_sym_7446 (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ aux_sym_225 v s := le_of_mul_le_mul_right (by
  rw [← aux_eq_lem_9953, ← ((R.aux_sym_7358 s m).2 k).1]; exact aux_le_lem_5463) (aux_lem_9971 (R.aux_sym_3763 k).1)
theorem sum_mem_of_finset_lem_63 {ι : Type} (S : Finset ι) {f : ι → aux_sym_3583 n K} (p : 0 ≤ r) (h : ∀ i ∈ S, AuxNs34 v r (f i)) : AuxNs34 v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact aux_le_lem_93 _ p fun i m => h i m j
theorem sum_lem_266 (b : ∀ k, aux_sym_8736 v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : AuxNs34 v t y) : AuxNs34 v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  aux_lem_18774 (aux_sym_5843 h (le_mul_of_one_le_left q p)) (sum_mem_of_finset_lem_63 _ (by positivity) fun k _ => (b k).aux_sym_317 h (by positivity) q)
theorem aux_sym_9338 (m : g ∈ G L K) (x y : aux_sym_3583 n K) : (g.1 *ᵥ x) ⬝ᵥ aux_sym_9261 L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ aux_sym_9261 L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (aux_sym_4990.aux_iff_lem_718.1 m).1.aux_sym_9261 g.mul_inv]
def aux_sym_1158 (W : Submodule K (aux_sym_3583 n K)) (p : aux_sym_5046 n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem aux_sym_1158.aux_sym_4629 (h : aux_sym_1158 W p) (m : g ∈ AuxNs4327 L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := aux_eq_lem_4159 fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := aux_eq_lem_4159 fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), aux_sym_1850]
  rw [(aux_sym_4990.aux_iff_lem_718.1 m.1).1.aux_eq_lem_13733 g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem aux_sym_1158.aux_sym_1028 (h : aux_sym_1158 W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    aux_eq_lem_4159 fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [aux_eq_lem_5927, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem aux_sym_8905 (k : Fin R.m) (a b : aux_sym_3583 n K) : (R.π (R.aux_sym_6568 k) *ᵥ a) ⬝ᵥ aux_sym_9261 L K *ᵥ b = a ⬝ᵥ aux_sym_9261 L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← aux_eq_lem_404, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem aux_le_lem_9685 (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (aux_lem_99 (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => aux_eq_zero_lem_968 R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem aux_sym_1099 (d : (aux_sym_9261 L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ aux_sym_9261 L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ aux_sym_9261 L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine aux_sym_208 R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => aux_mem_lem_1498 (not_lt.1 fun l => o (z _ fun x => ?_)) (aux_decl_409 R m (q k))
  · have := a _ (aux_mem_lem_1498 le_rfl (aux_sym_6643 R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (aux_eq_lem_14943 R)).sum_comp, sum_congr rfl fun k _ => aux_sym_8905 k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := aux_eq_lem_3924 R (R.aux_sym_6568 k) x
    rw [← aux_sym_8905, ← w]
    exact a _ (Submodule.smul_mem _ _ (aux_mem_lem_1498 (j := -u k) (by omega) (aux_decl_409 R m (by rw [((R.aux_sym_7358 s m).2 k).2, q, Int.cast_neg]))))
def aux_sym_2730 (R : AuxNs2394 L T) (k : Fin R.m) : K := R.z (R.aux_sym_6568 k) ⬝ᵥ aux_sym_9261 L K *ᵥ R.z k
omit [CharZero K] in
theorem aux_sym_5653 (k : Fin R.m) (y : aux_sym_3583 n K) : R.c k ⬝ᵥ aux_sym_9261 L K *ᵥ y = R.z (R.aux_sym_6568 k) ⬝ᵥ aux_sym_9261 L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [AuxNs2394.c, aux_eq_lem_8861, aux_eq_lem_10312, mulVec_neg, dotProduct_neg, neg_neg]
theorem trace_eq_lem_9 (k : Fin R.m) (y : aux_sym_3583 n K) : R.c k ⬝ᵥ aux_sym_9261 L K *ᵥ y = aux_sym_2730 R k * (ad L K y * R.π k).trace := by
  have : aux_sym_2730 R k • R.π k = vecMulVec (R.z k) (R.z (R.aux_sym_6568 k) ᵥ* aux_sym_9261 L K) := aux_eq_lem_4159 fun w => by
    obtain ⟨c, q⟩ := aux_eq_lem_3924 R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.aux_sym_3763 (R.aux_sym_6568 k)).2.1, aux_sym_8905, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, aux_sym_2730]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, aux_sym_5653]
theorem aux_decl_275 (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((aux_sym_105 R k).symm.trans (a _ (aux_sym_10075 R k)))
theorem aux_eq_lem_9042 (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← aux_sym_10311, ← aux_sym_10311, ← aux_sym_10311, a _ (aux_sym_10075 R j)])
variable (h : aux_sym_10496 R e)
include h
theorem aux_sym_10496.aux_sym_8971 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.aux_sym_6568 β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.aux_sym_6568 k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.aux_sym_6568 β)
  · exact .inr (.inl ⟨rfl, by rw [(aux_sym_10665 β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.aux_sym_6568 β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, aux_eq_lem_14943])⟩)
theorem aux_sym_10496.aux_sym_341 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := aux_eq_lem_9042 a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.aux_sym_8971 w δ
  · exact (aux_decl_275 fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.aux_sym_8971 w k
  any_goals omega
  exact (aux_decl_275 fun s m => by rw [a s m, ((R.aux_sym_7358 s m).2 β).2, neg_add_cancel]).elim
theorem aux_sym_10496.aux_decl_63 (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (aux_sym_10665 β β).2, (R.co β).2.1] at a; omega
  have := h.aux_sym_341 w d
  omega
theorem aux_sym_10496.aux_decl_166 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.aux_sym_6568 β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.aux_sym_6568 β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [aux_sym_7980, h.aux_decl_63 (k := k) (h.aux_sym_6568 β w).1 (by rw [(aux_sym_10665 β k).1, h.aux_sym_341 w a]; norm_num), mulVec_zero, add_zero, aux_eq_lem_10312 (R.z _), aux_eq_lem_14178, neg_mulVec,
      ((R.aux_sym_7358 _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.aux_sym_341 w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [aux_sym_7980, ((R.aux_sym_7358 s t).2 k).1, ((R.aux_sym_7358 s t).2 β).1, aux_sym_8511, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.aux_sym_3763 k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := aux_sym_5312 R fun s t => ⟨_, c s t⟩
  · exact (aux_decl_275 fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.aux_sym_7358 s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.aux_sym_7358 s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem aux_sym_10496.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.aux_sym_110 w (aux_sym_10075 R k) (aux_sym_10311 R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.aux_sym_110 w' (aux_sym_10075 R β) (aux_sym_10311 R β)))
  have m := (aux_le_lem_1437 w).1
  have m' := (aux_le_lem_1437 w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.aux_sym_8971 w k
  · rfl
  · rw [(aux_sym_10665 β β).1, (aux_sym_10665 β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.aux_sym_6568 k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem aux_sym_10496.aux_sym_2730 (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : aux_sym_2730 R β = aux_sym_2730 R k :=
  h.aux_sym_64 (AuxNs188.aux_sym_2730 R · = AuxNs188.aux_sym_2730 R k) w' rfl (fun β γ a b p q => h.aux_decl_63 a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := aux_eq_lem_3627 (L := L) (R.c β) (R.c γ)
    rw [aux_sym_5653, aux_sym_5653, ((R.aux_sym_7358 _ (aux_sym_10075 R γ)).2 β).1, ((R.aux_sym_7358 _ (aux_sym_10075 R β)).2 γ).1, aux_sym_10311, aux_sym_10311, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem aux_sym_10496.aux_sym_6061 {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.aux_sym_6568 k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.aux_sym_6568 k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.aux_sym_8801 w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← aux_sym_10311, a j _ (aux_sym_10075 R k), aux_sym_10311, aux_sym_105]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.aux_sym_8971 w j
      exacts [by omega, o m, u1 _ _ j (h.aux_sym_6568 k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.aux_sym_7358 s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.aux_sym_6568 k) fun s t => by rw [a k s t, ((R.aux_sym_7358 s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.aux_sym_6568 k w).1 (by rwa [aux_eq_lem_14943])).1
  rwa [sum_congr rfl fun β _ => (aux_sym_10665 k β).2, sum_neg_distrib, neg_nonneg] at this
end aux_sym_6671.aux_sym_6929.AuxNs188
