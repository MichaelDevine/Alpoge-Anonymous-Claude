import Proofs.Matrix.MatrixDetTraceLe14

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs188
open Matrix Finset aux_sym_8460 aux_sym_5898
open L (aux_sym_10576 aux_eq_lem_10312 aux_sym_8511 aux_eq_lem_3627)
open LinearMap (range)
variable {n n' : ℕ} {L : MatrixSumStruct n} (L' : MatrixSumStruct n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (aux_sym_3583 n K)} (R : AuxNs2394 L T)
  (e : aux_sym_5046 n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : aux_sym_3583 n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure aux_sym_11009 : Prop where
  hy : aux_sym_10496 R e
  aux_sym_6886 : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  aux_sym_10007 : R.aux_sym_9917 v e ψ B ∧ R.aux_sym_9917 v e e B ∧ R.AuxStruct77 v ψ B ∧ ∀ k, aux_sym_8736 v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * aux_sym_225 v (R.z k) < aux_sym_225 v (ψ *ᵥ R.z k) → S ^ 3 * aux_sym_225 v (R.z k) ≤ aux_sym_225 v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * aux_sym_225 v (R.z k) < aux_sym_225 v (ψ *ᵥ R.z k)
def aux_sym_1895 : aux_sym_3583 n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (aux_sym_3583 n K) := range e.mulVecLin ⊓ lo L (aux_sym_1895 v R ψ S) 0
variable {L' v R e ψ B S}
theorem aux_decl_286 : k ∈ U v R ψ S ↔ S * aux_sym_225 v (R.z k) < aux_sym_225 v (ψ *ᵥ R.z k) := by simp [U]
theorem aux_sym_6784 : aux_sym_1895 v R ψ S ∈ T := sum_mem fun β _ => aux_sym_10075 R β
theorem aux_sym_7835 (k : Fin R.m) : R.α k (aux_sym_1895 v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [aux_sym_1895, map_sum, aux_sym_10311, Int.cast_sum]
theorem aux_decl_318 : aux_sym_9732 L (n * n) (aux_sym_1895 v R ψ S) := (aux_sym_1289 R aux_sym_6784).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (aux_sym_5898.card R)))), aux_sym_7835 k⟩
theorem aux_sym_6617 (h : aux_sym_10453 L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem aux_mem_lem_1118 (h : aux_sym_10453 L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (aux_sym_6617 h).2 (aux_sym_1028 (y := w) h ((aux_sym_6617 h).1 a.1) ((aux_sym_6617 h).1 m))
  ⟨this, fun w m => ⟨this w m.1, aux_mem_lem_2635 a.2 m.2⟩⟩
variable [CharZero K]
theorem aux_sym_7594 (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ aux_sym_1895 v R ψ S = aux_sym_1895 v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [eq_of_matrix_lem_783, aux_eq_lem_10227]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.aux_sym_7358 s m).2 k).1, aux_sym_4990.aux_eq_lem_15398]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.aux_sym_3763 k).1 (aux_sym_4990.aux_sym_3596 σ (z.trans (aux_sym_4990.aux_decl_40 σ).symm))
  choose τ l w using fun k => (aux_sym_5312 R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.aux_sym_3763 k).1 ((R.aux_sym_3763 k).2.1.symm.trans ((R.aux_sym_3763 k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.aux_sym_7358 _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : aux_sym_3583 n K), aux_sym_225 v (σ ∘ y) = aux_sym_225 v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ aux_sym_1895 v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [aux_sym_1895]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [aux_decl_286, aux_decl_286, ← m, ← m (ψ *ᵥ R.z k), eq_of_matrix_lem_783, p, ← w, mulVec_smul, aux_eq_lem_9953, aux_eq_lem_9953, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.aux_sym_6568 k) * l k) • R.c (τ k) := by
      rw [AuxNs2394.c, b, ← w, ← w, R.inj (τ (R.aux_sym_6568 k)) (R.aux_sym_6568 (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.aux_sym_7358 _ m).2 _).2, c k s m', ((R.aux_sym_7358 s m').2 k).2, map_neg], mulVec_smul, aux_sym_8511, smul_mulVec, smul_smul, AuxNs2394.c]
    have := c k _ (aux_sym_10075 R k)
    rw [q, map_smul, aux_sym_105, aux_sym_105, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : aux_sym_11009 L' v R e ψ B S)
include h
theorem aux_sym_11009.aux_sym_6061 : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨aux_sym_10729, aux_sym_2288, aux_sym_7296⟩ := h.nu
  have S1 := aux_sym_10729.trans_lt aux_sym_2288
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.aux_sym_3994.2 k).resolve_right fun z => (aux_decl_286.1 m).not_ge (aux_lem_18451 (by
    rw [← h.aux_sym_6886.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) aux_lem_20005)) (mul_nonneg (by positivity) aux_lem_20005))
  refine ⟨a, fun k => h.hy.aux_sym_6061 (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (aux_decl_286.1 m)) (aux_decl_286.1 m').le (mul_nonneg (by positivity) aux_lem_20005) aux_lem_20005).trans
      (aux_lem_15299 (h.aux_sym_10007.1.1 k (a k m)) (by positivity))
    have q := aux_sym_7296.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (aux_sym_105 R k)).ge.trans (aux_sym_7446 (aux_sym_10075 R k) k)).trans aux_le_lem_5463) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.aux_decl_166 w q
    have a1 : v.ν l * aux_sym_225 v (ψ *ᵥ R.z δ) ≤ S * aux_sym_225 v (R.z β) * (S * aux_sym_225 v (R.z k)) := by
      rw [← aux_eq_lem_9953, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.aux_sym_6886.2, ← mulVec_mulVec, w]
      exact aux_le_lem_5463.trans (mul_le_mul (not_lt.1 (mt aux_decl_286.2 b)) (not_lt.1 (mt aux_decl_286.2 c)) aux_lem_20005 (mul_nonneg (by positivity) aux_lem_20005))
    have a2 : aux_sym_225 v (R.z k) ≤ v.ν l * (aux_sym_225 v (R.z (R.aux_sym_6568 β)) * aux_sym_225 v (R.z δ)) := by
      rw [p', aux_eq_lem_9953]; exact mul_le_mul_of_nonneg_left aux_le_lem_5463 (v.ν.nonneg l)
    have a3 := aux_lem_15299 (h.aux_sym_10007.2.1.1 β w) (by positivity)
    rw [w, (h.hy.aux_sym_6568 β w).1] at a3
    have aux_sym_6438 : 0 < S ^ 2 * (v.ν l * aux_sym_225 v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.aux_sym_3763 k).1 (by
      rw [p', z, zero_smul])) (aux_lem_9971 (R.aux_sym_3763 δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (aux_decl_286.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (aux_lem_20005 (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt aux_sym_2288) aux_sym_6438
    nlinarith
theorem aux_sym_11009.aux_decl_338 : e *ᵥ aux_sym_1895 v R ψ S = aux_sym_1895 v R ψ S := by
  rw [aux_sym_1895, mulVec_sum]; exact sum_congr rfl fun β m => aux_sym_1028 h.hy.aux_sym_10448 (h.aux_sym_6061.1 β m) (h.hy.aux_sym_6568 β (h.aux_sym_6061.1 β m)).1
theorem aux_sym_11009.aux_decl_421 (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.aux_sym_6061.2 k (h.aux_sym_6061.1 k w)).1 w).not_ge (aux_le_lem_9685 aux_sym_6784 aux_sym_7835 m.2 o)
theorem aux_sym_11009.aux_decl_188 : aux_sym_1158 (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => aux_sym_208 R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.aux_sym_3763 k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, aux_mem_lem_1498 le_rfl (aux_sym_6643 R aux_sym_6784 (h.hy.aux_sym_3994.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.aux_sym_3763 k).2.2.1 j q, (R.aux_sym_3763 k).2.1, h.aux_sym_6061.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.aux_sym_3763 k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.aux_sym_3994.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, aux_mem_lem_1498 (not_lt.1 (mt (h.aux_sym_6061.2 k w).2 m)) (aux_decl_409 R aux_sym_6784 (aux_sym_7835 k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.aux_decl_421 m), sub_zero, (aux_sym_6617 h.hy.aux_sym_10448).1 m.1]⟩
omit [CharZero K] in
theorem aux_sym_11009.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : AuxNs34 v s y) : AuxNs34 v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨aux_sym_10729, aux_sym_2288, -⟩ := h.nu
  have S1 := aux_sym_10729.trans_lt aux_sym_2288
  have := h.aux_sym_10007.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (aux_sym_7446 (R.dec y).1 k).trans
    (aux_lem_18451 (sum_lem_266 h.aux_sym_10007.2.2.2 aux_sym_10729 p a) (by positivity))
  rw [mulVec_mulVec, h.aux_sym_6886.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (aux_sym_5843 this (by gcongr)).add (sum_mem_of_finset_lem_63 _ (by positivity) fun k _ => aux_sym_5843 aux_lem_25313 ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact aux_lem_18451 (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := aux_lem_18451 ((h.aux_sym_10007.2.2.2 k).aux_sym_317 a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := aux_eq_lem_3924 R k y
  rw [← q, aux_eq_lem_9953] at this
  rw [← q, mulVec_smul, aux_eq_lem_9953]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt aux_decl_286.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem aux_sym_11009.aux_sym_3679 (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → AuxNs34 v s y → AuxNs34 v (S * (B * s)) (ψ *ᵥ y)) :
    aux_sym_7087 v ((B / S) ^ 2) Q (lo L (aux_sym_1895 v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨aux_sym_10729, aux_sym_2288, -⟩ := h.nu
  have S1 := aux_sym_10729.trans_lt aux_sym_2288
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 aux_sym_2288) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → AuxNs34 v s y → AuxNs34 v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (aux_sym_6617 h.hy.aux_sym_10448).1 (l m), sub_sub_cancel, sum_mulVec]
    refine sum_mem_of_finset_lem_63 _ (by positivity) fun k w => aux_sym_5843 aux_lem_25313 (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := aux_lem_18451 (h.aux_sym_10007.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := aux_eq_lem_3924 R k y
    rw [← t, mulVec_smul, aux_eq_lem_9953] at this
    rw [← t, aux_eq_lem_9953, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (aux_decl_286.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.aux_decl_188.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.aux_decl_188.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using aux_lem_18774 q (aux_sym_5843 (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ aux_lem_20005 aux_lem_25313
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (aux_lem_9971 o) r).not_ge (aux_lem_18451 this (mul_nonneg (sq_nonneg _) aux_lem_20005))
theorem aux_sym_11009.aux_decl_336 (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, aux_sym_1895 v R ψ S ⬝ᵥ aux_sym_9261 L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ AuxNs4327 L (range e.mulVecLin), g ∈ AuxNs4327 L (P v R e ψ S) → aux_sym_1895 v R ψ S ⬝ᵥ aux_sym_9261 L K *ᵥ g.1 *ᵥ x = aux_sym_1895 v R ψ S ⬝ᵥ aux_sym_9261 L K *ᵥ x := by
  have t : ∀ y, aux_sym_1895 v R ψ S ⬝ᵥ aux_sym_9261 L K *ᵥ y = aux_sym_2730 R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, aux_sym_1895, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [trace_eq_lem_9, h.hy.aux_sym_2730 (h.aux_sym_6061.1 β w) (h.aux_sym_6061.1 k m)]
  have j : aux_sym_1158 (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (aux_sym_6617 h.hy.aux_sym_10448).1⟩
  have b := aux_mem_lem_1118 h.hy.aux_sym_10448 a
  exact ⟨fun y w => by rw [t, j.aux_sym_1028 b.1 (aux_mem_lem_1118 h.hy.aux_sym_10448 w).1, h.aux_decl_188.aux_sym_1028 b.2 (aux_mem_lem_1118 h.hy.aux_sym_10448 w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.aux_sym_4629 p b.1, h.aux_decl_188.aux_sym_4629 q b.2]⟩
theorem aux_sym_11009.aux_sym_8427 (d : (aux_sym_9261 L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ aux_sym_9261 L K *ᵥ x = 0) :
    y ∈ lo L (- -aux_sym_1895 v R ψ S) (-1) := (neg_neg (aux_sym_1895 v R ψ S)).symm ▸ aux_sym_1099 d aux_sym_6784 aux_sym_7835 fun x w => by
  rw [← (aux_sym_6617 h.hy.aux_sym_10448).1 m, mulVec_mulVec, ← h.hy.aux_sym_10448.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, aux_eq_lem_3627]
  exact a _ ⟨⟨x, rfl⟩, aux_lem_13674 (h.hy.aux_sym_10448.2.2.1 _ h.aux_decl_338).symm w⟩
theorem aux_sym_11009.aux_sym_5862 (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ aux_sym_9261 L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ aux_sym_9261 L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := aux_eq_lem_3924 R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.aux_sym_638 ((aux_sym_6617 h.hy.aux_sym_10448).1 m) o⟩
  rw [← (Function.Involutive.bijective (aux_eq_lem_14943 R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (aux_sym_8905 k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := aux_eq_lem_3924 R k x
  have b := h.hy.aux_sym_638 ((aux_sym_6617 h.hy.aux_sym_10448).1 w.1) o
  have := a (R.c k) ⟨⟨_, aux_sym_1028 h.hy.aux_sym_10448 b (h.hy.aux_sym_6568 k b).1⟩, aux_mem_lem_1498 le_rfl (aux_sym_6643 R aux_sym_6784 (aux_sym_10075 R k))⟩ _
    ⟨⟨_, b⟩, aux_mem_lem_1498 (aux_le_lem_9685 aux_sym_6784 aux_sym_7835 w.2 o) (aux_decl_409 R aux_sym_6784 (aux_sym_7835 k))⟩
  rw [((R.aux_sym_7358 _ (aux_sym_10075 R k)).2 k).1, aux_sym_105, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem aux_lem_1206 {c : ℕ} {r r' : ℝ} (p : aux_sym_3254 L v c Q x r g) (l : r ≤ r') : aux_sym_3254 L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, aux_sym_5843 t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem aux_lem_19809 (aux_sym_8633 : aux_sym_4436) (aux_sym_10007 : aux_sym_7279) (fa : aux_sym_4146) (un : auxDef_14023) (aux_sym_2719 : auxDef_9297) : linearMapDef_97 := by
  intro n n'
  obtain ⟨c₀, aux_sym_10007⟩ := aux_sym_10007 n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, aux_sym_10007⟩ := aux_sym_10007 c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, aux_sym_2719⟩ := aux_sym_2719 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨aux_sym_3389, d, ok⟩ := aux_sym_8407 pd.ok.1
  replace ok := ok C₃
  have aux_sym_5718 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ aux_sym_3389 C₃.succ_ne_zero
  have aux_sym_10347 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ aux_sym_3389 C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have aux_sym_10729 := aux_sym_3389.trans aux_sym_5718
  have aux_sym_9569 : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ aux_sym_10729
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have AuxStruct50 : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ aux_sym_10729).trans_lt AuxStruct50).le
  obtain ⟨k, kl, gp⟩ := aux_sym_10411 (Sum.elim (fun k => aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k)) fun k => aux_sym_225 v (ψ *ᵥ R'.z k) / aux_sym_225 v (R'.z k)) s1
  have aux_sym_9301 : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := aux_sym_5898.card R; have := aux_sym_5898.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have aux_sym_8567 : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace AuxStruct50 := AuxStruct50.trans_le aux_sym_8567
  have aux_sym_2288 : B < S := (le_self_pow₀ aux_sym_10729 (by omega)).trans_lt AuxStruct50
  have S1 := aux_sym_10729.trans_lt aux_sym_2288
  have aux_sym_10448 := pd.aux_sym_6886.1.1
  have G : ∀ T T' (R : AuxNs2394 L T) (R' : AuxNs2394 L T'), aux_sym_6279 L' R v R' c b e e' ψ → (∀ k, S < aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k) →
      S ^ 3 ≤ aux_sym_225 v (ψ *ᵥ R.z k) / aux_sym_225 v (R.z k)) → aux_sym_11009 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (aux_sym_8633 n n' L L' K T R e e' ψ d (aux_sym_8407 pd.ok.2).2.1 pd.aux_sym_6886.1 pd.aux_sym_6886.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.aux_sym_9917 v e φ (b ^ C₃) → R.aux_sym_9917 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans aux_sym_10347, fun s t r p q => aux_sym_5843 (a.2 s t r p q) (by gcongr)⟩
    have := aux_sym_10007 L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨aux_sym_10448, pd.aux_sym_6886.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.aux_sym_6886.1.2.2.1, pd.aux_sym_6886.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => aux_sym_5843 (pd.aux_sym_2926.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => aux_lem_9735 (pd.aux_sym_2926.2.2.1 k) aux_sym_5718⟩, ⟨aux_sym_10729, aux_sym_2288, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (aux_lem_9971 (R.aux_sym_3763 k).1)).1 (gp k ((lt_div_iff₀ (aux_lem_9971 (R.aux_sym_3763 k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (aux_sym_4990.aux_sym_3266 ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.aux_sym_6886.1, pd.aux_sym_6886.2.2, pd.aux_sym_6886.2.1⟩, pd.aux_sym_2926.1, pd.aux_sym_2926.2.1, pd.aux_sym_2926.2.2.2.1, pd.aux_sym_2926.2.2.1, pd.aux_sym_2926.2.2.2.2.2,
    pd.aux_sym_2926.2.2.2.2.1⟩ fun k => gp (.inr k)
  have aux_sym_3384 : aux_sym_9732 L c (aux_sym_1895 v R ψ S) := aux_sym_4990.aux_lem_25887 aux_decl_318 (by omega)
  have la := aux_sym_5843 ((aux_sym_10007 L L' K T T' R R' v b e e' ψ pd).2.2 _ aux_sym_6784 aux_sym_3384) aux_sym_10347
  have la' := aux_sym_5843 la (le_self_pow₀ aux_sym_10729 (Nat.succ_ne_zero 1))
  replace aux_sym_2719 := (aux_sym_2719 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (aux_sym_6617 aux_sym_10448).2 (aux_sym_1028 aux_sym_10448 ((aux_sym_6617 aux_sym_10448).1 p) ((aux_sym_6617 aux_sym_10448).1 q))
  have aux_sym_9279 := (aux_sym_6617 aux_sym_10448).2 h.aux_decl_338
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have aux_sym_9080 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (aux_sym_9569 (by omega)).trans AuxStruct50.le
  have aux_sym_4540 := (un n L K v _ ((aux_sym_8407 ok).2.2 1) _ _ S⁻¹ aux_sym_3384 la' sub aux_sym_9279 (by positivity) (r1.le.trans (one_le_pow₀ aux_sym_10729))).2
  have aux_sym_9513 := (un n L K v _ ((aux_sym_8407 ok).2.2 1) _ _ _ (aux_lem_30676 aux_sym_3384) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem aux_sym_9279)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} aux_sym_3384 la sub aux_sym_9279 (sq_nonneg _) (aux_sym_9080.trans_lt r1) rfl
  clear aux_sym_10007 un G gp aux_sym_8633
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (aux_sym_9301.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, aux_sym_3254 L v c (range e.mulVecLin) (aux_sym_1895 v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → AuxNs34 v s y → AuxNs34 v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((aux_lem_9735 (aux_sym_4540 u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((aux_sym_9569 (by omega)).trans AuxStruct50.le))
      (by positivity))).add aux_lem_25994).aux_sym_317 t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → AuxNs34 v s y →
      AuxNs34 v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ AuxNs4327 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ AuxNs34 v B (u.1 *ᵥ aux_sym_1895 v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, AuxNs34 v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ aux_sym_1895 v R ψ S - a') ⬝ᵥ aux_sym_9261 L K *ᵥ y = 0) →
        ∃ u u', aux_sym_3254 L v c (range e.mulVecLin) (aux_sym_1895 v R ψ S) S⁻¹ u ∧ aux_sym_3254 L v c (range e.mulVecLin) (-aux_sym_1895 v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ aux_sym_1895 v R ψ S := fun Q a1 a2 a3 aux_sym_6438 => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.aux_sym_3679 a1 a3).1, aux_sym_6438⟩
    replace p := aux_lem_1206 p aux_sym_9080
    have p' := (aux_sym_4540 u p).2.2.1
    have t : u ∈ AuxNs4327 L (range e.mulVecLin) := ⟨aux_sym_2719 (aux_sym_4540 u p).1, fun y m => (aux_sym_4540 u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (aux_sym_4540 _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : aux_sym_1895 v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem aux_sym_9279 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := aux_sym_9513 _ ⟨m', h.aux_sym_8427 d m' fun x o => by
      rw [← aux_sym_9338 t.1, mulVec_sub, aux_sym_6371]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (aux_lem_18774 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, aux_lem_1206 p' ?_, by rw [aux_sym_255, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, aux_sym_6371]⟩
    rw [← pow_mul, ← pow_add]
    exact aux_sym_9569 ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear aux_sym_4540 aux_sym_9513 fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.aux_decl_421 m)
  refine ⟨aux_sym_1895 v R ψ S, S⁻¹, ⟨aux_sym_6784, fun z => ((h.aux_sym_6061.2 β (h.aux_sym_6061.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((aux_sym_7835 β).symm.trans (by
    rw [z, map_zero]))), h.aux_decl_338, aux_sym_3384, fun σ i _ => aux_sym_7594 σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 aux_sym_8567 _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ aux_sym_10729)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (aux_mem_lem_1118 aux_sym_10448 a).2) (fun y m s => h'.low (h'.aux_decl_421 m))
      (h'.aux_sym_3679 inf_le_left lw).2
    have h_step_20920 : u.1 *ᵥ aux_sym_1895 v R ψ S ∈ range e.mulVecLin := t.2.1 _ aux_sym_9279
    have := h'.aux_sym_5862 h_step_20920 fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (aux_sym_4990.aux_iff_lem_718.1 t.1).1.aux_sym_1028]
      exact (aux_sym_9338 t.1 _ _).trans ((h.aux_decl_336 m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem h_step_20920 this.1) (sum_lem_266 h'.aux_sym_10007.2.2.2 aux_sym_10729 (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have h_step_43406 : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (aux_sym_6617 aux_sym_10448).2 (by
    rw [mulVec_mulVec, aux_sym_4990.aux_iff_lem_1168.1 (is.1 m).2, ← mulVec_mulVec, (aux_sym_6617 aux_sym_10448).1 p])
  have aux_sym_1876 : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact h_step_43406 g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (aux_mem_lem_1118 aux_sym_10448 a).2 y a', (aux_sym_4990.aux_iff_lem_718.1 aux_sym_1876).1.aux_sym_1028 x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (aux_sym_1850 g y ▸ (aux_lem_7195 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (aux_sym_1850 g)) _).finrank_eq.le
  refine f _ (h_step_43406 g o _ aux_sym_9279) (aux_lem_7195 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [aux_sym_255, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, aux_sym_1850]
  rw [mulVecLin_apply, sub_dotProduct, aux_sym_9338 aux_sym_1876, ← aux_sym_6371 u (g.1 *ᵥ y), aux_sym_9338 t.1, ← aux_sym_255, sub_eq_zero]
  exact (h.aux_decl_336 m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨aux_sym_1876, h_step_43406 g o, h_step_43406 _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) aux_sym_1876, c u g q.ge, c g u q.le⟩
end aux_sym_6671.aux_sym_6929.AuxNs188
