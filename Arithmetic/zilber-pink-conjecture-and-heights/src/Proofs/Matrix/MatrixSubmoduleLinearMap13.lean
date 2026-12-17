import Proofs.Matrix.MatrixDetTraceEq3
import Proofs.Polynomial.PolyMatrixTraceDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.L
open Matrix Finset
variable {n : ℕ} {L : MatrixSumStruct n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def aux_sym_9137 (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(aux_sym_9261 L ℝ * aux_sym_2332 L y)
variable (L) in
def aux_sym_8204 (y H : Fin n → ℝ) : Prop := aux_sym_2332 L y *ᵥ H = -H
theorem aux_eq_lem_9069 (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [aux_sym_211, a, c, aux_sym_8511, smul_mulVec, mulVec_smul, add_smul]
theorem aux_sym_8482 {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem aux_iff_lem_1984 : aux_sym_8204 L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [aux_sym_8204, aux_sym_2332, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ aux_sym_8060 L)
include h
theorem aux_lem_13689 : (aux_sym_9137 L y).PosDef := h.2
theorem aux_decl_268 (v : Fin n → ℝ) : aux_sym_2332 L y *ᵥ aux_sym_2332 L y *ᵥ v = v := by rw [mulVec_mulVec, aux_eq_lem_5418 h.1, one_mulVec]
theorem aux_eq_lem_3989 : (aux_sym_2332 L y)ᵀ * aux_sym_9261 L ℝ = aux_sym_9261 L ℝ * aux_sym_2332 L y := by
  linear_combination (norm := noncomm_ring) (aux_lem_19859 h.1).aux_sym_9261 (aux_eq_lem_5418 h.1) * aux_sym_2332 L y - (aux_sym_2332 L y)ᵀ * aux_sym_9261 L ℝ * aux_eq_lem_5418 h.1
theorem aux_eq_zero_lem_480 (e : aux_sym_2332 L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := aux_sym_8482 (by rw [← neg_mulVec, ← aux_eq_lem_15868 h.1, ← mulVec_mulVec, e])
theorem aux_lem_13238 (w : Fin n → ℝ) : aux_sym_8204 L y (ad L ℝ y *ᵥ w) := by rw [aux_sym_8204, mulVec_mulVec, aux_eq_lem_10332 h.1, neg_mulVec]
theorem aux_sym_8204.aux_sym_19 (p : aux_sym_8204 L y H) : aux_sym_2332 L y * ad L ℝ H = -(ad L ℝ H * aux_sym_2332 L y) := by rw [aux_lem_19859 h.1, p, aux_eq_lem_14178, neg_mul]
theorem aux_sym_8204.sym (p : aux_sym_8204 L y H) : (ad L ℝ H)ᵀ * aux_sym_9137 L y = aux_sym_9137 L y * ad L ℝ H := by
  rw [aux_sym_9137]
  linear_combination (norm := noncomm_ring) aux_sym_9261 L ℝ * p.aux_sym_19 h - aux_eq_lem_351 (L := L) H * aux_sym_2332 L y
theorem aux_sym_8204.aux_sym_7358 (p : aux_sym_8204 L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ aux_sym_2332 L y *ᵥ v = -m • aux_sym_2332 L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.aux_sym_19 h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem aux_sym_8204.le (p : aux_sym_8204 L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ aux_sym_5248 L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', aux_sym_8407, aux_sym_6691⟩, rfl⟩
      exact ⟨_, add_le_add a1 aux_sym_8407, aux_eq_lem_9069 a2 aux_sym_6691⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.aux_sym_1688 a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.aux_eq_lem_14386 (p.aux_sym_7358 h e)
  nth_rw 1 [aux_sym_2332] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.aux_sym_1688 e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← aux_decl_268 h v, ← r, mulVec_zero])

omit h
variable (L) in
def aux_decl_24 (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ aux_sym_2332 L y *ᵥ e
variable (L) in
structure aux_sym_9333 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  aux_sym_1126 : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ aux_sym_2332 L y *ᵥ e j = 0)
  aux_sym_5108 : ∀ i, ad L ℝ (y - ∑ j, (e j + aux_sym_2332 L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ aux_sym_2332 L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem aux_lem_27353 (e : Fin n → ℝ) : aux_sym_8204 L y (aux_decl_24 L y e) := by
  rw [aux_sym_8204, aux_decl_24, mulVec_smul, (aux_lem_19859 h.1).aux_sym_1028, aux_decl_268 h, aux_eq_lem_10312, smul_neg]

theorem spec (p : aux_sym_8204 L y H) (c : aux_sym_6941 (aux_sym_9137 L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    aux_sym_9333 L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • aux_decl_24 L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, aux_sym_5952⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [aux_sym_5952]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => aux_sym_5952 a ▸ c.aux_eq_lem_5794 a y
  have f2 : ∀ a, aux_sym_2332 L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.aux_sym_8248 c (φ := Neg.neg) (fun _ _ _ e => p.aux_sym_7358 h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, aux_eq_lem_13542, Function.comp_def, neg_inj] at this
    rw [← aux_sym_5952, ← aux_sym_5952]; exact this.symm
  have aux_sym_9157 : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.aux_sym_8248 c (φ := (β + ·)) (fun _ _ _ e' => aux_eq_lem_9069 e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← aux_sym_5952]; exact this
  have aux_sym_1305 : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← aux_sym_5952, c.aux_eq_zero_lem_605 m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (aux_eq_zero_lem_480 h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [aux_eq_lem_10312 y, aux_sym_5935, add_mulVec, mulVec_neg, mulVec_add, aux_sym_9157 _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, aux_eq_lem_10312 (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, aux_sym_1305 _ m, aux_eq_zero_lem_1359, zero_mulVec]
  have aux_sym_2362 : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.sum_eq_lem_80 y, mulVec_sum]
    simp only [aux_sym_5952]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [aux_sym_1305 _ m, mulVec_zero]
  have aux_sym_6272 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = aux_decl_24 L y (J a) := fun a => by
    rw [aux_decl_24, f2, mulVec_sub, aux_eq_lem_10312 y, aux_eq_lem_10312 y, aux_sym_2362, aux_sym_2362, neg_neg a, aux_eq_lem_10312 (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.sum_eq_lem_80 y), mulVec_sum]
    · simp only [aux_sym_5952, c.aux_sym_387 (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (aux_sym_1305 a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (aux_sym_1305 _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have aux_sym_6886 : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (aux_sym_6886 i) (aux_sym_6886 j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (aux_sym_6886 i).ne')
  · have k := aux_sym_9157 (aux_decl_24 L y (J i)) 0 i (by rw [aux_decl_24, f2, mulVec_smul, aux_eq_lem_9069 (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [aux_eq_lem_10312, ← aux_sym_6272, aux_iff_lem_1984.1 (show aux_sym_8204 L y (J i - J (-i)) by rw [aux_sym_8204, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.aux_eq_lem_14386 (f1 _), c.aux_sym_1688 (f1 _) (by linarith [aux_sym_6886 i] : -i.1 < i.1).ne, sub_zero, sub_zero, aux_sym_6272, aux_decl_24, aux_sym_8511, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, aux_eq_lem_10312 H, mulVec_neg, aux_iff_lem_1984.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, aux_sym_6272] at this
    exact this

end aux_sym_6671.L
