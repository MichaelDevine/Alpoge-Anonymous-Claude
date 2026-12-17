import Proofs.NumberField.NumberFieldMatrixSubmoduleLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix Finset aux_sym_8460 aux_sym_5898
open L (aux_eq_lem_10312 aux_eq_lem_5927 aux_sym_8511 aux_eq_zero_lem_1359 aux_sym_5248)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {T : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T) {e : aux_sym_5046 n K} {s y : aux_sym_3583 n K} {i : ℤ}
  {k β : Fin R.m}

theorem aux_sym_7980 (a b c : aux_sym_3583 n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [aux_eq_lem_5927, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem aux_sym_6643 (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := aux_iff_lem_1556.2 (by rw [(R.aux_sym_7358 s t).1 y m, Int.cast_zero, zero_smul])
theorem aux_decl_409 (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := aux_iff_lem_1556.2 (h ▸ ((R.aux_sym_7358 s t).2 k).1)
theorem aux_sym_1289 (t : s ∈ T) {c : ℕ} : aux_sym_9732 L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.aux_sym_3763 k).1 ((R.aux_sym_3763 k).2.1.symm.trans (aux_sym_4990.aux_lem_27012 z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => aux_eq_zero_lem_968 R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => aux_sym_208 R _ (le_biSup (wt L s) (i := 0) (by simp) (aux_sym_6643 R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (aux_decl_409 R t b)⟩
theorem aux_sym_2728 (h : aux_sym_10453 L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ aux_sym_5248 L K)) inf_le_left fun b y m => by
    rw [aux_eq_lem_10312, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem aux_sym_1028 (h : aux_sym_10453 L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem aux_sym_10075 (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem aux_sym_10311 (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure aux_sym_10496 (e : aux_sym_5046 n K) : Prop where
  aux_sym_10448 : aux_sym_10453 L e
  sl : R.aux_sym_9112 e
  aux_sym_3994 : aux_sym_10607 R e
  aux_sym_6568 : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.aux_sym_6568 k) = R.z (R.aux_sym_6568 k) ∧ aux_sym_9732 L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.aux_sym_6568 k → |R.A k j| ≤ 1
open Classical in
def H (e : aux_sym_5046 n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : aux_sym_5046 n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem aux_sym_9827 : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem card_le_lem_3 : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (aux_sym_5898.card R))
theorem aux_le_lem_1437 (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, aux_sym_9827.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ card_le_lem_3)⟩
variable [CharZero K] (h : aux_sym_10496 R e)
theorem aux_sym_10665 (k j : Fin R.m) : R.A (R.aux_sym_6568 k) j = -R.A k j ∧ R.A j (R.aux_sym_6568 k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← aux_sym_10311, ← aux_sym_10311, AuxNs2394.c, aux_eq_lem_14943, aux_eq_lem_10312, map_neg, AuxNs2394.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← aux_sym_10311, ← aux_sym_10311, ((R.aux_sym_7358 _ (aux_sym_10075 R j)).2 k).2])⟩
include h
theorem aux_sym_10496.aux_sym_638 (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.aux_sym_3994.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := aux_eq_lem_3924 R k y
  rw [← w, mulVec_mulVec, aux_decl_178 R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, aux_eq_lem_708 R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem aux_sym_10496.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (aux_sym_3129 : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) aux_sym_3129 ((aux_iff_lem_1556.1 m).symm.trans
      ((R.aux_sym_7358 s t).1 y (aux_sym_208 R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.aux_sym_638 w o, fun s t i j m q => by_contra fun z => o (aux_eq_zero_lem_968 R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem aux_sym_10496.aux_decl_338 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.aux_sym_10448.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [aux_eq_lem_10312, ((R.aux_sym_7358 _ (h.aux_sym_3994.1 s t)).2 k).1, aux_eq_lem_10312 (R.z k), ((R.aux_sym_7358 s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.aux_sym_3763 k).1 this
omit [CharZero K] in
theorem aux_sym_10496.aux_sym_65 (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := aux_eq_lem_4159 fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact aux_sym_41 R h.aux_sym_3994 (LinearMap.ker (ad L K s).mulVecLin) (R.aux_sym_7358 s t).1
    (fun k w => ((R.aux_sym_7358 s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem aux_sym_10496.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.aux_sym_6568 β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [aux_sym_7980, ((R.aux_sym_7358 s t).2 k).1, ((R.aux_sym_7358 s t).2 β).1, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.aux_sym_7358 s t).1 _
      (aux_sym_208 R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.aux_sym_7358 s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((aux_decl_77 R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.aux_sym_638 (aux_sym_1028 h.aux_sym_10448 w w') z⟩
theorem aux_sym_10496.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.aux_sym_6568 β := fun q => by rw [q, (aux_sym_10665 β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.aux_sym_3763 k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.aux_sym_7358 _ (aux_sym_10075 R β)).2 k).1, aux_sym_10311, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.aux_sym_6568 β)) *ᵥ R.z k = -R.z k := by rw [aux_sym_7980, o, mulVec_zero, add_zero, ← c, AuxNs2394.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.aux_sym_6568 β w).1 d fun q => by rw [q, aux_eq_lem_14943, (R.co β).2.1] at a; omega)
  rw [aux_sym_7980, b, ← AuxNs2394.c, aux_sym_7980, c, ((R.aux_sym_7358 _ (aux_sym_10075 R β)).2 _).1, ((R.aux_sym_7358 _ (aux_sym_10075 R β)).2 _).2, aux_sym_105, aux_sym_8511, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.aux_sym_6568 β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem aux_sym_10496.aux_sym_8801 (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.aux_sym_6568 k, fun s t => by rw [((R.aux_sym_7358 s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.aux_sym_6568 k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.aux_sym_6568 β)
  · exact ⟨β, fun s t => by rw [((R.aux_sym_7358 s t).2 β).2, (aux_sym_10665 β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.aux_sym_6568 β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.aux_sym_6568 β w).1 (by rw [(aux_sym_10665 β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.aux_sym_7358 s t).2 β).2]; push_cast; ring, q.2⟩
theorem aux_sym_10496.aux_sym_110 (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.aux_sym_8801 w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← aux_sym_10311, a j _ (aux_sym_10075 R β), aux_sym_10311, aux_sym_105]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => aux_sym_9827.2 (b j (aux_sym_9827.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem aux_sym_10496.aux_sym_64 (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, aux_eq_lem_10312 y, neg_eq_zero]
  obtain v | v := h.aux_sym_10448.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, aux_sym_1028 h.aux_sym_10448 (by rw [mulVec_mulVec, h.aux_sym_10448.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.aux_sym_10448.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [aux_sym_7980, z β p, aux_eq_zero_lem_1359, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [aux_eq_lem_10312, aux_eq_lem_10312 _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine aux_sym_41 R h.aux_sym_3994 (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [aux_eq_lem_10312 _ s, ((R.aux_sym_7358 s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.aux_sym_3763 k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [aux_eq_lem_10312, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, aux_sym_1028 h.aux_sym_10448 w' (h.aux_sym_6568 β w').1⟩).2 β ⟨w', o⟩
    rw [((R.aux_sym_7358 _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((aux_sym_105 R β).symm.trans z)) (R.aux_sym_3763 β).1
theorem aux_sym_10496.aux_sym_3459 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.aux_sym_64 (β := β) (fun j => j = k ∨ j = R.aux_sym_6568 k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← aux_eq_lem_14943 R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, aux_eq_lem_14943]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (aux_sym_2728 h.aux_sym_10448
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.aux_sym_10448.1]) (h.aux_sym_65 t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.aux_sym_7358 x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem aux_sym_10496.top {μ a : aux_sym_3583 n K} (t : μ ∈ T) (z : aux_sym_9732 L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (aux_sym_1289 R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (aux_sym_2728 h.aux_sym_10448 (by rw [mulVec_mulVec, h.aux_sym_10448.1]) (h.aux_sym_65 (h.aux_sym_3994.1 μ t) fun k p => by
        rw [h.aux_decl_338 p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (aux_sym_10075 R β)), by
    rw [mulVec_sub, mulVec_smul, AuxNs2394.c, aux_sym_1028 h.aux_sym_10448 w (h.aux_sym_6568 β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.aux_sym_8801 w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, aux_sym_10311, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.aux_sym_110 w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (aux_le_lem_1437 w).1)
  nlinarith
theorem aux_sym_10496.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    aux_sym_9732 L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (aux_le_lem_1437 (aux_sym_9827.1 m)).1 (aux_le_lem_1437 (aux_sym_9827.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (aux_sym_10075 R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, aux_sym_10311, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, AuxNs2394.c, aux_sym_1028 h.aux_sym_10448 (aux_sym_9827.1 m) (h.aux_sym_6568 β (aux_sym_9827.1 m)).1], (aux_sym_1289 R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (aux_le_lem_1437 p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact card_le_lem_3
  · rw [← h.aux_sym_110 p g a, mul_assoc, ← h.aux_sym_110 p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.aux_sym_110 (aux_sym_9827.1 m) (aux_sym_10075 R k) (aux_sym_10311 R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem aux_sym_94 (aux_sym_8633 : aux_sym_4436) : AuxNs3028 := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d aux_sym_10448 sl t z o ta a0 aux_sym_10896 aux_sym_3384 => by
  have := (aux_sym_8633 n n L L K T R e e e d d ⟨aux_sym_10448, aux_sym_10448, aux_sym_10448.1, rfl, fun a => (aux_sym_10448.2.2.1 _ (by rw [mulVec_mulVec, aux_sym_10448.1])).symm⟩ sl).2.2
  have h : aux_sym_10496 R e := ⟨aux_sym_10448, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * aux_sym_9261 L K = aux_sym_9261 L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨aux_sym_10448.1, aux_sym_10448.2.1, fun a w => ⟨aux_sym_10448.2.2.1 a w, aux_sym_2728 aux_sym_10448 w⟩⟩
  choose v _ q using (aux_sym_1289 R ta).1 aux_sym_3384
  obtain ⟨x, aux_sym_4382, u, ex, aux_sym_7971, ⟨k, w, h_step_15322⟩, aux_sym_3558⟩ := h.top t z o ta q
  have aux_sym_6568 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.aux_sym_6568 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.aux_sym_7358 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, aux_sym_3389, aux_sym_8407⟩ := A
    have m := aux_decl_409 R ta (aux_sym_3389 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨aux_sym_10896, b, b, h.aux_sym_65 (sub_mem aux_sym_4382 (h.aux_sym_3994.1 x aux_sym_4382)) fun k p => by rw [map_sub, h.aux_decl_338 p aux_sym_4382, sub_self], a0,
      (R.aux_sym_3763 β).1⟩, ⟨aux_sym_3384, (aux_sym_1289 R aux_sym_4382).2 fun k => ⟨_, (aux_sym_7971 k).1.trans (by norm_num), (aux_sym_7971 k).2⟩, aux_sym_6643 R ta aux_sym_4382, m, m⟩,
      fun y i j p p1 p2 aux_sym_3129 i0 => ?_, fun _ => aux_decl_409 R aux_sym_4382 (aux_sym_8407 ▸ (aux_sym_7971 β).2), False.elim⟩, ⟨ta, aux_sym_4382, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, aux_sym_10896, a0, aux_sym_3384⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => aux_mem_lem_1498 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 aux_sym_3129 i0
    rw [f a ta i _ p1 (q k), f x aux_sym_4382 j _ p2 (aux_sym_7971 k).2]
    exact ⟨(aux_sym_7971 k).1, fun _ => aux_sym_3558 k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b aux_sym_3389 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, aux_sym_3389, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.aux_sym_6568 β b).1, by rw [aux_sym_6568 a ta v q, aux_sym_3389, neg_zero], (aux_sym_6568 x aux_sym_4382 u (fun k => (aux_sym_7971 k).2) β).trans z⟩
    have := abs_le.1 (aux_sym_7971 β).1
    omega
  obtain ⟨β, b, aux_sym_3389⟩ := h.aux_sym_3459 w aux_sym_4382 aux_sym_7971
  obtain ⟨g, tg, eg, aux_sym_7740, h_step_26317⟩ := h.mul aux_sym_4382 aux_sym_7971
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have aux_sym_6713 : g ≠ 0 := fun z => mul_ne_zero N.ne' h_step_15322 (Int.cast_eq_zero.1 ((h_step_26317 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.aux_sym_6568 β b
  have aux_sym_8407 : u (R.aux_sym_6568 β) = 0 := by rw [aux_sym_6568 x aux_sym_4382 u fun k => (aux_sym_7971 k).2, aux_sym_3389, neg_zero]
  have aux_sym_4538 : e *ᵥ R.c β = R.c β := aux_sym_1028 aux_sym_10448 b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => aux_decl_409 R tg (by rw [h_step_26317 k w, z, mul_zero])
  replace aux_sym_7740 := aux_sym_4990.aux_lem_25887 aux_sym_7740 hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [aux_sym_4538, sub_self, aux_eq_zero_lem_1359, zero_mul], aux_sym_6713, (R.aux_sym_3763 β).1⟩,
    ⟨aux_sym_7740, b'.2.1, aux_sym_6643 R tg (aux_sym_10075 R β), z0 β b aux_sym_3389, z0 _ b'.1 aux_sym_8407⟩, fun y i j p p1 p2 aux_sym_3129 i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨aux_sym_4538, aux_decl_409 R (aux_sym_10075 R β) ((R.co β).2.1 ▸ aux_sym_10311 R β β), aux_decl_409 R (aux_sym_10075 R β) (by
      rw [aux_sym_10311, (aux_sym_10665 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 aux_sym_3129 => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, aux_sym_10075 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr aux_sym_4538⟩, tg, eg, aux_sym_6713, aux_sym_7740⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 aux_sym_3129 i0
    rw [f g tg i _ p1 (h_step_26317 k w)] at i0
    rw [f _ (aux_sym_10075 R β) j _ p2 (aux_sym_10311 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, aux_sym_3389, mul_zero])) fun r => i0 (by rw [r, aux_sym_8407, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 aux_sym_3129 i0
    rw [f g tg i _ p1 (h_step_26317 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (aux_sym_7971 k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (aux_eq_zero_lem_968 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => aux_sym_208 R _ (aux_sym_6643 R tg (R.dec y).1) fun k o => z0 k (h.aux_sym_638 p o) (B k (h.aux_sym_638 p o) ((f k o).trans z)),
      fun l => aux_sym_208 R _ (aux_mem_lem_1498 le_rfl (aux_sym_6643 R tg (R.dec y).1)) fun k o => aux_mem_lem_1498 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.aux_sym_638 p o) z).le)
          (nonpos_of_mul_nonneg_right (aux_sym_3558 k (h.aux_sym_638 p o))))) (aux_decl_409 R tg (h_step_26317 k (h.aux_sym_638 p o)))⟩⟩
end aux_sym_6671.aux_sym_6929.AuxNs188
