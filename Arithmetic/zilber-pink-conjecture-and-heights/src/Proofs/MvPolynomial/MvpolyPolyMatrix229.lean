import Proofs.Matrix.MatrixDetFinrank20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.W.aux_sym_7376
open MvPolynomial Matrix Pointwise
open aux_sym_9078.F (aux_sym_4014)

abbrev AuxNs4330 := Submodule aux_sym_4014 ℂ
def V {κ : Type} (t : κ → ℂ) : AuxNs4330 := Submodule.span aux_sym_4014 (insert 1 (Set.range t))
def aux_sym_251 (z : ℂ) : AuxNs4330 := Submodule.span aux_sym_4014 {z}
theorem aux_lem_33047 (z w : ℂ) : aux_sym_251 (z * w) = aux_sym_251 z * aux_sym_251 w := by
  rw [aux_sym_251, aux_sym_251, aux_sym_251, Submodule.span_mul_span, Set.singleton_mul_singleton]
theorem aux_sym_2810 {z : ℂ} {U : AuxNs4330} : aux_sym_251 z ≤ U ↔ z ∈ U := by
  exact Submodule.span_singleton_le_iff_mem _ _
theorem aux_lem_6570 (z : ℂ) (n : ℕ) : aux_sym_251 (z ^ n) = aux_sym_251 z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; rfl
  | succ n ih => rw [pow_succ, pow_succ, aux_lem_33047, ih]
theorem aux_sym_9569 {U : AuxNs4330} (h : 1 ∈ U) {a b : ℕ} (hab : a ≤ b) : U ^ a ≤ U ^ b := by
  exact pow_le_pow_right' (Submodule.one_le.2 h) hab
theorem aux_lem_523 {κ : Type} (t : κ → ℂ) : 1 ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert _ _)
theorem aux_lem_14903 {κ : Type} (t : κ → ℂ) (i : κ) : t i ∈ V t := by
  exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
theorem prod_mem_lem {ι : Type} (U : AuxNs4330) (s : Finset ι) (f : ι → ℂ) (d : ι → ℕ) (h : ∀ i ∈ s, f i ∈ U ^ d i) :
    ∏ i ∈ s, f i ∈ U ^ ∑ i ∈ s, d i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : AuxNs4330))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add]
    exact Submodule.mul_mem_mul (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aux_lem_40 {κ : Type} (t : κ → ℂ) (D : ℕ) (p : MvPolynomial κ ℂ) (h : p.totalDegree ≤ D) (hc : ∀ μ, p.coeff μ ∈ aux_sym_4014) :
    eval t p ∈ V t ^ D := by
  rw [eval_eq]
  refine Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ (⟨_, hc μ⟩ : aux_sym_4014) ?_
  exact aux_sym_9569 (aux_lem_523 t) ((le_totalDegree hμ).trans h)
    (prod_mem_lem _ _ _ μ fun i _ => Submodule.pow_mem_pow _ (aux_lem_14903 t i) _)
theorem aux_lem_528 {κ : Type} (t : κ → ℂ) (D : ℕ) (c : ℂ) (h : c ∈ V t ^ D) :
    ∃ p : MvPolynomial κ aux_sym_4014, p.totalDegree ≤ D ∧ aeval t p = c := by
  let T : ℕ → AuxNs4330 := fun D => (restrictTotalDegree κ aux_sym_4014 D).map (aeval t : MvPolynomial κ aux_sym_4014 →ₐ[aux_sym_4014] ℂ).toLinearMap
  have h1 : V t ≤ T 1 := Submodule.span_le.2 (by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    · exact ⟨X i, (mem_restrictTotalDegree _ _ _).2 (by simp), aeval_X t i⟩)
  have h2 : ∀ D, V t ^ D ≤ T D := fun D => by
    induction D with
    | zero => rw [pow_zero, Submodule.one_le]; exact ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval t)⟩
    | succ D ih =>
      rw [pow_succ, Submodule.mul_le]
      intro m hm n hn
      obtain ⟨p, hp, rfl⟩ := ih hm
      obtain ⟨q, hq, rfl⟩ := h1 hn
      exact ⟨p * q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul p q).trans (add_le_add
        ((mem_restrictTotalDegree _ _ _).1 hp) ((mem_restrictTotalDegree _ _ _).1 hq))), map_mul (aeval t) p q⟩
  obtain ⟨p, hp, e⟩ := h2 D h
  exact ⟨p, (mem_restrictTotalDegree _ _ _).1 hp, e⟩

def polyComplexCoeffDef_4 (W : AuxNs4330) (Q : ℕ) (f : ℂ) : Prop := ∃ G : Polynomial ℂ, G ≠ 0 ∧ G.natDegree ≤ Q ∧ (∀ m, G.coeff m ∈ W) ∧ G.eval f = 0
theorem aux_iff_lem_145 {κ : Type} (t : κ → ℂ) (Q : ℕ) (f : ℂ) : aux_sym_9152 Q t f ↔ polyComplexCoeffDef_4 (V t ^ Q) Q f := by
  constructor
  · rintro ⟨R, h0, h1, h2, h3⟩
    exact ⟨R.map (eval t), h0, Polynomial.natDegree_map_le.trans h1,
      fun m => by rw [Polynomial.coeff_map]; exact aux_lem_40 t Q _ (h2 m).1 (h2 m).2, by rw [Polynomial.eval_map, h3]⟩
  · rintro ⟨G, h0, h1, h2, h3⟩
    choose p hp he using fun m => aux_lem_528 t Q _ (h2 m)
    let R : Polynomial (MvPolynomial κ ℂ) := ∑ m ∈ Finset.range (Q + 1), Polynomial.monomial m (map aux_sym_4014.subtype (p m))
    have hc : ∀ m, R.coeff m = if m ∈ Finset.range (Q + 1) then map aux_sym_4014.subtype (p m) else 0 := fun m => by
      simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
    have hR : R.map (eval t) = G := Polynomial.ext fun m => by
      rw [Polynomial.coeff_map, hc]
      split_ifs with h
      · rw [eval_map]; exact he m
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]
    refine ⟨R, hR ▸ h0, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [hc, if_neg (by simp; omega)],
      fun m => ?_, by rw [← Polynomial.eval_map, hR, h3]⟩
    rw [hc]
    split_ifs
    · exact ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hp m), fun μ => by rw [coeff_map]; exact (_ : aux_sym_4014).2⟩
    · exact ⟨by simp, fun μ => by simp⟩

theorem aux_sym_302 {W : AuxNs4330} {Q : ℕ} {f : ℂ} (h : polyComplexCoeffDef_4 W Q f) : ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ∧ s.card ≤ Q ∧ 1 ∈ s ∧
    aux_sym_251 (l * f) * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ W * Submodule.span aux_sym_4014 (s : Set ℂ) := by
  classical
  obtain ⟨G, h0, h1, h2, h3⟩ := h
  have hn : 0 < G.natDegree := Polynomial.natDegree_pos_of_eval₂_root h0 (RingHom.id ℂ) h3 fun _ h => h
  have hm : ∀ j < G.natDegree, f ^ j ∈ Submodule.span aux_sym_4014 (((Finset.range G.natDegree).image (f ^ ·) : Finset ℂ) : Set ℂ) :=
    fun j hj => Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩))
  refine ⟨G.leadingCoeff, (Finset.range G.natDegree).image (f ^ ·), Polynomial.leadingCoeff_ne_zero.2 h0, h2 _,
    Finset.card_image_le.trans (by simpa using h1), Finset.mem_image.2 ⟨0, Finset.mem_range.2 hn, pow_zero f⟩, ?_⟩
  rw [aux_sym_251, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, rfl, u, hu, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  have hj' := Finset.mem_range.1 hj
  show G.leadingCoeff * f * f ^ j ∈ _
  rw [mul_assoc, ← pow_succ']
  by_cases h : j + 1 < G.natDegree
  · exact Submodule.mul_mem_mul (h2 _) (hm _ h)
  · rw [show j + 1 = G.natDegree by omega]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h3
    rw [Polynomial.leadingCoeff, eq_neg_of_add_eq_zero_right h3]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm' => Submodule.mul_mem_mul (h2 _) (hm _ (Finset.mem_range.1 hm')))

theorem aux_decl_413 {W : AuxNs4330} {Q : ℕ} {ι : Type} (x : ι → ℂ) (h : ∀ i, polyComplexCoeffDef_4 W Q (x i)) (T : Finset ι) :
    ∃ (l : ℂ) (s : Finset ℂ), l ≠ 0 ∧ l ∈ W ^ T.card ∧ s.card ≤ Q ^ T.card ∧ 1 ∈ s ∧ ∀ i ∈ T,
    aux_sym_251 (l * x i) * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ W ^ T.card * Submodule.span aux_sym_4014 (s : Set ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, {1}, one_ne_zero, by simpa using Submodule.one_le.1 (le_refl (1 : AuxNs4330)), by simp, by simp, by simp⟩
  | insert i T hi ih =>
    obtain ⟨l, s, a0, a1, a2, a3, aux_sym_6438⟩ := ih
    obtain ⟨l', s', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_302 (h i)
    rw [Finset.card_insert_of_notMem hi, pow_succ, pow_succ]
    refine ⟨l * l', s * s', mul_ne_zero a0 aux_sym_3389, Submodule.mul_mem_mul a1 aux_sym_8407, Finset.card_mul_le.trans (Nat.mul_le_mul a2 aux_sym_6691),
      by simpa using Finset.mul_mem_mul a3 aux_sym_5404, fun j hj => ?_⟩
    rw [Finset.coe_mul, ← Submodule.span_mul_span, mul_mul_mul_comm (W ^ _)]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [mul_assoc l, aux_lem_33047, mul_mul_mul_comm]
      exact mul_le_mul' (mul_le_mul' (aux_sym_2810.2 a1) le_rfl) aux_sym_9087
    · rw [mul_right_comm l, aux_lem_33047, mul_mul_mul_comm]
      exact mul_le_mul' (aux_sym_6438 j hj) (mul_le_mul' (aux_sym_2810.2 aux_sym_8407) le_rfl)

theorem aux_decl_214 {A W U : AuxNs4330} (h : A * U ≤ W * U) (n : ℕ) : A ^ n * U ≤ W ^ n * U := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc A ^ (n + 1) * U = A * (A ^ n * U) := by ring
      _ ≤ A * (W ^ n * U) := mul_le_mul' le_rfl ih
      _ = W ^ n * (A * U) := by ring
      _ ≤ W ^ n * (W * U) := mul_le_mul' le_rfl h
      _ = _ := by ring

theorem aux_decl_456 (W : AuxNs4330) (s : Finset ℂ) (z : ℂ) (h : z ∈ W * Submodule.span aux_sym_4014 (s : Set ℂ)) :
    ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u := by
  refine Submodule.mul_induction_on (C := fun z => ∃ c : ℂ → ℂ, (∀ u, c u ∈ W) ∧ z = ∑ u ∈ s, c u * u) h ?_ ?_
  · intro m hm n hn
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.1 hn
    exact ⟨fun u => g u • m, fun u => W.smul_mem _ hm, by simp [Finset.mul_sum]⟩
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun u => W.add_mem (hc u) (hc' u), by simp [add_mul, Finset.sum_add_distrib]⟩

theorem fin {W : AuxNs4330} (h1 : 1 ∈ W) (l f : ℂ) (s : Finset ℂ) (aux_sym_7933 : l ≠ 0) (s1 : 1 ∈ s)
    (ha : aux_sym_251 l * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ W * Submodule.span aux_sym_4014 (s : Set ℂ))
    (hb : aux_sym_251 (l * f) * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ W * Submodule.span aux_sym_4014 (s : Set ℂ)) :
    polyComplexCoeffDef_4 (W ^ (s.card * s.card)) s.card f := by
  classical
  have hm : ∀ m : Fin (s.card + 1), l ^ s.card * f ^ (m : ℕ) ∈ W ^ s.card * Submodule.span aux_sym_4014 (s : Set ℂ) := fun m => by
    refine aux_decl_214 (A := aux_sym_251 l ⊔ aux_sym_251 (l * f)) (by rw [Submodule.sup_mul]; exact sup_le ha hb) _ ?_
    rw [← mul_one (l ^ _ * _)]
    refine Submodule.mul_mem_mul ?_ (Submodule.subset_span s1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 m.2)
    generalize (m : ℕ) = j at hd
    rw [hd, pow_add, pow_add, mul_right_comm, ← mul_pow]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (aux_sym_2810.1 le_sup_right) _) (Submodule.pow_mem_pow _ (aux_sym_2810.1 le_sup_left) _)
  choose c hc he using fun m => aux_decl_456 _ _ _ (hm m)
  let a : s → Fin (s.card + 1) → ℂ := fun u m => c m u
  obtain ⟨r, I, hr, hk⟩ := aux_sym_3091.aux_decl_801 a
  have hr' : r ≤ s.card := hr.trans ((finrank_range_le_card a).trans (by simp))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of a).mulVecLin) (by simp))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 x0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := aux_sym_3091.aux_sym_357 (hk x fun u => congrFun hx u) hj
  have aux_sym_10539 : ∀ m, v m ∈ W ^ (s.card * s.card) := fun m => by
    rcases v2 m with e | ⟨J, q, e⟩ <;> rw [e]
    · exact zero_mem _
    · have : aux_sym_3091.aux_sym_6281 a I J ∈ W ^ (s.card * s.card) := by
        rw [aux_sym_3091.aux_sym_6281, det_apply]
        refine Submodule.sum_mem _ fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (aux_sym_9569 h1 ?_ (prod_mem_lem W _ _ (fun _ => s.card) fun i _ => hc _ _)) _
        simpa using Nat.mul_le_mul_right _ hr'
      rcases neg_one_pow_eq_or ℂ q with h | h <;> simpa [h] using this
  have co : ∀ m : Fin (s.card + 1), (Polynomial.ofFn (s.card + 1) v).coeff m = v m := fun m =>
    Polynomial.ofFn_coeff_eq_val_of_lt v m.2
  refine ⟨Polynomial.ofFn (s.card + 1) v, fun h => v0 (by rw [← co, h]; rfl),
    Nat.lt_succ_iff.1 (Polynomial.ofFn_natDegree_lt (by omega) v), fun m => ?_, ?_⟩
  · by_cases h : m < s.card + 1
    · exact (co ⟨m, h⟩).symm ▸ aux_sym_10539 _
    · rw [Polynomial.ofFn_coeff_eq_zero_of_ge v (not_lt.1 h)]; exact zero_mem _
  · rw [Polynomial.eval_eq_sum_range' (Polynomial.ofFn_natDegree_lt (by omega) v), Finset.sum_range]
    refine mul_left_cancel₀ (pow_ne_zero s.card aux_sym_7933) ?_
    simp only [co, Finset.mul_sum, mul_left_comm (l ^ _), he, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := congrArg (· * u) (v1 ⟨u, hu⟩)
    simp only [dotProduct, Finset.sum_mul, zero_mul, a] at this
    exact Eq.trans (Finset.sum_congr rfl fun m _ => by ring) this

theorem aux_lem_9958 : complexDef_306 := by
  classical
  refine fun e => ⟨3 * e + 4, fun κ t x Q f hx hf => ?_⟩
  obtain ⟨l, s, a0, a1, a2, a3, aux_sym_6438⟩ := aux_decl_413 x (fun i => (aux_iff_lem_145 t Q _).1 (hx i)) Finset.univ
  obtain ⟨l', s', aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_sym_302 ((aux_iff_lem_145 x Q f).1 hf)
  rw [Finset.card_univ, Fintype.card_fin] at a1 a2 aux_sym_6438
  have h1 : aux_sym_251 l * V x * Submodule.span aux_sym_4014 (s : Set ℂ) ≤ (V t ^ Q) ^ e * Submodule.span aux_sym_4014 (s : Set ℂ) := by
    rw [← Submodule.le_div_iff_mul_le, aux_sym_251, V, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, u, rfl | ⟨i, rfl⟩, rfl⟩ <;> refine aux_sym_2810.1 (Submodule.le_div_iff_mul_le.2 ?_)
    · exact mul_le_mul' (aux_sym_2810.2 (by simpa using a1)) le_rfl
    · exact aux_sym_6438 i (Finset.mem_univ _)
  have h2 : ∀ z, aux_sym_251 z * Submodule.span aux_sym_4014 (s' : Set ℂ) ≤ V x ^ Q * Submodule.span aux_sym_4014 (s' : Set ℂ) →
      aux_sym_251 (l ^ Q * z) * Submodule.span aux_sym_4014 ((s * s' : Finset ℂ) : Set ℂ) ≤
        ((V t ^ Q) ^ e) ^ Q * Submodule.span aux_sym_4014 ((s * s' : Finset ℂ) : Set ℂ) := fun z hz => by
    rw [Finset.coe_mul, ← Submodule.span_mul_span, aux_lem_33047, aux_lem_6570, mul_mul_mul_comm, ← mul_assoc (_ ^ Q)]
    refine (mul_le_mul' le_rfl hz).trans ?_
    rw [← mul_assoc, mul_right_comm (aux_sym_251 l ^ Q), ← mul_pow]
    exact mul_le_mul' (aux_decl_214 h1 Q) le_rfl
  have aux_sym_9003 : (1 : ℂ) ∈ ((V t ^ Q) ^ e) ^ Q := by
    rw [← pow_mul, ← pow_mul]; simpa using Submodule.pow_mem_pow _ (aux_lem_523 t) (Q * (e * Q))
  obtain ⟨G, aux_sym_6713, g1, g2, aux_sym_8244⟩ := fin aux_sym_9003 (l ^ Q * l') f (s * s') (mul_ne_zero (pow_ne_zero _ a0) aux_sym_3389)
    (by simpa using Finset.mul_mem_mul a3 aux_sym_5404) (h2 _ (mul_le_mul' (aux_sym_2810.2 aux_sym_8407) le_rfl)) (by rw [mul_assoc]; exact h2 _ aux_sym_9087)
  have n1 : (s * s').card ≤ (Q + 2) ^ (e + 1) := Finset.card_mul_le.trans (by
    rw [pow_succ]; exact Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_left (by omega) _)) (by omega))
  have aux_sym_6544 : e ≤ (Q + 2) ^ e := (Nat.lt_pow_self (by omega)).le
  refine (aux_iff_lem_145 t _ f).2 ⟨G, aux_sym_6713, g1.trans (n1.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun m => ?_, aux_sym_8244⟩
  have aux_sym_10718 := g2 m
  rw [← pow_mul, ← pow_mul, ← pow_mul] at aux_sym_10718
  refine aux_sym_9569 (aux_lem_523 t) ?_ aux_sym_10718
  calc _ ≤ (Q + 2) * ((Q + 2) ^ e * ((Q + 2) * ((Q + 2) ^ (e + 1) * (Q + 2) ^ (e + 1)))) := by gcongr <;> omega
    _ = _ := by ring

end aux_sym_6671.W.aux_sym_7376
