import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix57

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem aux_decl_242 {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem aux_sym_6544 (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def aux_sym_1749 (v u : aux_sym_8101 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem aux_lem_29952 : aux_sym_1749 A col v u * aux_sym_1749 A col v u = 1 := aux_sym_6544 _
theorem aux_eq_lem_2108 : aux_sym_178 A ϖ col (u + v) m = aux_sym_178 A ϖ col u m * aux_sym_178 A ϖ col v m := by
  simp only [aux_sym_178, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem aux_sym_9152.aux_sym_191 (h : aux_sym_9152 A I v) : aux_sym_9152 A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem aux_sym_9152.mono {I' : Finset (Fin r)} (h : aux_sym_9152 A I v) (l : I ⊆ I') : aux_sym_9152 A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem aux_sym_9152.ex (h : aux_sym_9152 A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem aux_sym_9152.aux_sym_9748 (h : aux_sym_9152 A I v) : aux_sym_9748 I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem aux_eq_lem_4078 : aux_sym_9748 I (u + v) = aux_sym_9748 I u + aux_sym_9748 I v := sum_add_distrib
theorem aux_mem_lem_1690 (h : aux_sym_9152 A I v) : aux_sym_3073 A ϖ s col v ∈ aux_decl_370 A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def aux_sym_774 (v : aux_sym_8101 r) : aux_sym_9930 s := aux_sym_92 fun p => v ⬝ᵥ wt A ϖ p
theorem complex_eq_lem_616 : aux_sym_774 A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [aux_sym_774, aux_sym_92]
theorem aux_mem_lem_2361 (h : ∀ i ∉ I, v i = 0) : aux_sym_774 A ϖ s v ∈ aux_decl_370 A ϖ s col I := by
  rw [show aux_sym_774 A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [aux_sym_774, aux_sym_92, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem aux_le_lem_8213 {P : Submodule ℂ (aux_sym_9930 s)} (a : ∀ v, aux_sym_9152 A I v → aux_sym_3073 A ϖ s col v ∈ P) (b : ∀ i ∈ I, aux_sym_774 A ϖ s (Pi.single i 1) ∈ P) :
    aux_decl_370 A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem complex_eq_lem_616.symm (b i h)])
theorem aux_decl_278 {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * aux_sym_3073 A ϖ s col v = aux_sym_3073 A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, aux_sym_3073, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem aux_sym_4726 {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    aux_sym_92 d * aux_sym_3073 A ϖ s col v - aux_sym_3073 A ϖ s col v * aux_sym_92 d = (c : ℂ) • aux_sym_3073 A ϖ s col v := by
  rw [aux_sym_92, aux_decl_278 (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace aux_sym_10804
variable (w : aux_sym_10804 A ϖ s col)
include w
theorem aux_sym_10539 (v : aux_sym_8101 r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem aux_sym_7769 (u v : aux_sym_8101 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.aux_sym_10539, dotProduct_comm]
theorem aux_sym_4203 (m v : aux_sym_8101 r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.aux_sym_10539 v, sub_sub]
theorem aux_decl_190 (v : aux_sym_8101 r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.aux_sym_7769, single_dotProduct]
theorem aux_decl_338 (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem aux_sym_273 (u v : aux_sym_8101 r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.aux_sym_7769 v u]; ring
theorem aux_lem_14189 (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    aux_sym_9152 A I (v + Pi.single i c) := ⟨by rwa [w.aux_sym_273, w.aux_decl_190, w.aux_decl_190, w.aux_decl_338], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem aux_lem_3710 (a : i ∈ I) : aux_sym_9152 A I (Pi.single i 1) := by simpa using w.aux_lem_14189 (v := 0) (c := 1) a (by simp) (by simp)
theorem aux_sym_294 {P : aux_sym_8101 r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.aux_sym_9054 m a fun e => c (e ▸ z)
  have k := e ▸ w.aux_sym_8801 m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.aux_sym_4203, Pi.sub_apply, w.aux_decl_338, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem aux_lem_28 (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.aux_sym_294 (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.aux_sym_10539, Pi.sub_apply] at e
    rw [w.aux_sym_273, w.aux_decl_190, w.aux_decl_190, w.aux_decl_338, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.aux_sym_273, add_dotProduct, w.aux_sym_7769 m v] at this
  rw [wt, w.aux_sym_10539, dotProduct_sub]
  linarith [k _ a]
theorem aux_lem_23682 {P : aux_sym_8101 r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, aux_sym_9152 A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : aux_sym_9152 A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, aux_sym_10146⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.aux_sym_273, w.aux_decl_190, w.aux_decl_190, w.aux_decl_338, a.1] at this
  have t := w.aux_lem_14189 (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using aux_sym_10146⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.aux_decl_338]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using aux_sym_10146.le, by simp [q]]
theorem aux_sym_8093 (h : aux_sym_9152 A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.aux_sym_2926 m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.aux_sym_8801 m b i⟩
  refine w.aux_lem_23682 (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.aux_sym_4203, dotProduct_sub, w.aux_decl_190, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.aux_sym_4203, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : aux_sym_9152 A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.aux_lem_28 a b; rw [h.1] at this; omega, (w.aux_sym_8093 h m a).2⟩,
    by have := (w.aux_sym_8093 h.aux_sym_191 m a).1; rw [neg_dotProduct] at this; omega, (w.aux_sym_8093 h m a).1⟩
theorem aux_eq_lem_12904 : aux_sym_178 A ϖ col v (m + u) = aux_sym_178 A ϖ col v m * aux_sym_1749 A col v u := by
  rw [aux_sym_178, aux_sym_178, aux_sym_1749, ← zpow_add₀ (by norm_num)]
  exact aux_decl_242 ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.aux_sym_4203, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem aux_eq_lem_8647 : aux_sym_1749 A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * aux_sym_1749 A col v u := by
  rw [aux_sym_1749, aux_sym_1749, ← zpow_add₀ (by norm_num)]
  refine aux_decl_242 ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem aux_sym_7814 (p q : s) : (aux_sym_3073 A ϖ s col u * aux_sym_3073 A ϖ s col v) p q =
    if p.1 + u ∈ s then aux_sym_1749 A col v u * aux_sym_3073 A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [aux_sym_3073, mt Subtype.ext n]) (by simp)]
    simp only [aux_sym_3073, of_apply, if_true, add_assoc, w.aux_eq_lem_12904, aux_eq_lem_2108]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [aux_sym_3073, ne_of_mem_of_not_mem k.2 a]
theorem aux_sym_1028 (a : aux_sym_9152 A I u) (b : aux_sym_9152 A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : aux_sym_3073 A ϖ s col u * aux_sym_3073 A ϖ s col v - aux_sym_3073 A ϖ s col v * aux_sym_3073 A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then aux_sym_1749 A col v u else 0) • aux_sym_3073 A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.aux_lem_28 p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := w.up b p.2
    rw [w.aux_sym_273, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.aux_sym_7814, a1, aux_sym_8407, add_comm v u, w.aux_eq_lem_8647 (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.aux_sym_7814, add_comm v u]
    simp [aux_sym_3073, e]
theorem aux_sym_1042 : (aux_sym_3073 A ϖ s col v)ᵀ = aux_sym_1749 A col (-v) v • aux_sym_3073 A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [aux_sym_3073, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.aux_eq_lem_12904, mul_left_comm, aux_lem_29952, mul_one]
    exact aux_decl_242 ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem aux_eq_zero_lem_1554 (h : aux_sym_9152 A I v) : aux_sym_3073 A ϖ s col v * (aux_sym_3073 A ϖ s col v)ᵀ = aux_decl_188 {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (aux_sym_3073 A ϖ s col v)ᵀ * aux_sym_3073 A ϖ s col v = aux_decl_188 {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ aux_sym_3073 A ϖ s col v * aux_sym_3073 A ϖ s col v = 0 := by
  have z : aux_sym_3073 A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [aux_sym_3073, aux_sym_178, one_apply, eq_comm]
  have k : aux_sym_1749 A col v (-v) = aux_sym_1749 A col (-v) v := by simp [aux_sym_1749, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.aux_sym_1042, w.aux_sym_7814, z, (w.up h q.2).1, aux_decl_188, e, aux_lem_29952]
  · by_cases e : p = q <;> simp [w.aux_sym_1042, w.aux_sym_7814, z, (w.up h.aux_sym_191 q.2).1, aux_decl_188, e, aux_lem_29952, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.aux_lem_28 p.2 (e ▸ q.2)
      rw [w.aux_sym_273, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.aux_sym_7814]
    simp [aux_sym_3073, this]
theorem aux_eq_lem_10340 (h : aux_sym_9152 A I v) : aux_sym_3073 A ϖ s col v * (aux_sym_3073 A ϖ s col v)ᵀ - (aux_sym_3073 A ϖ s col v)ᵀ * aux_sym_3073 A ϖ s col v = aux_sym_774 A ϖ s v := by
  rw [(w.aux_eq_zero_lem_1554 h).1, (w.aux_eq_zero_lem_1554 h).2.1, aux_decl_188, aux_decl_188, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem aux_sym_7695 : aux_sym_774 A ϖ s u * aux_sym_3073 A ϖ s col v - aux_sym_3073 A ϖ s col v * aux_sym_774 A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • aux_sym_3073 A ϖ s col v :=
  aux_sym_4726 fun p q e => by rw [e, w.aux_sym_4203, dotProduct_sub, sub_add_cancel]
theorem aux_mem_lem_2144 (h : aux_sym_9152 A I v) : (aux_sym_3073 A ϖ s col v)ᵀ ∈ aux_decl_370 A ϖ s col I := w.aux_sym_1042 ▸ Submodule.smul_mem _ _ (aux_mem_lem_1690 h.aux_sym_191)
theorem aux_eq_lem_2063 (p q : s) : aux_sym_3073 A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.aux_lem_3710 (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [aux_sym_178, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem aux_sym_8751 (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.aux_sym_8801 m b i)
      simp [w.aux_sym_4203, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.aux_sym_2926 m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.aux_sym_8801 m a i, by rw [w.aux_sym_4203, Pi.sub_apply, w.aux_decl_338]; omega⟩]
theorem aux_ne_zero_lem_262 (i : Fin r) : aux_sym_3073 A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.aux_sym_8751 i
  exact one_ne_zero (((w.aux_eq_lem_2063 _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.aux_sym_8801 m a i⟩))
end aux_sym_10804

end aux_sym_6671.aux_sym_5183
