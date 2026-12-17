module

public import Proofs.Finset.LogFinsetCard39

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_le_lem_848 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem aux_eq_lem_290 {a b : Fin n → A} (h : aux_sym_4293 (fun x => x) a = aux_sym_4293 (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  exact ⟨_, Equiv.ofFiberEquiv_map fun l => Fintype.equivOfCardEq
    (by simpa [Fintype.card_subtype, aux_sym_4293] using (congrFun h l).symm)⟩

omit [Fintype A] [Fintype B] in
theorem aux_eq_lem_12276 {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B}
    {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : aux_sym_4293 c a l = aux_sym_4293 c' b l' := by
  unfold aux_sym_4293; congr 1; ext k; simp [h]

omit [Fintype A] in
theorem aux_eq_lem_6420 {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    aux_sym_4293 c (fun k => a (σ k)) = aux_sym_4293 c a := by
  funext l; unfold aux_sym_4293; exact card_equiv σ (by simp)

theorem sum_eq_lem_363 (a : Fin n → A) : ∑ l, aux_sym_4293 (fun x => x) a l = n := by
  have := sum_eq_lem_473 (fun x => x) a fun _ => (1 : ℝ)
  simp at this; exact_mod_cast this.symm

def aux_sym_9001 (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ :=
  aux_sym_4293 (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_eq_lem_356 (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * aux_sym_9001 r i a b := by
  simpa [aux_sym_9001, Fintype.sum_prod_type] using
    sum_eq_lem_473 (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2

omit [Fintype A] [Fintype B] in
theorem aux_iff_lem_435 {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    aux_sym_9001 r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [aux_sym_9001, aux_sym_4293, filter_eq_empty_iff]

omit [Fintype A] in
theorem sum_eq_lem_28 (r : Fin n → A) (i : Fin n → B) (a : A) :
    ∑ b, aux_sym_9001 r i a b = aux_sym_4293 (fun x => x) r a := by
  classical
  simp only [aux_sym_9001, aux_sym_4293]
  rw [card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  congr 1; ext k; simp

omit [Fintype B] in
theorem sum_eq_lem_30 (r : Fin n → A) (i : Fin n → B) (b : B) :
    ∑ a, aux_sym_9001 r i a b = aux_sym_4293 (fun x => x) i b := by
  rw [← sum_eq_lem_28 i r b]
  exact sum_congr rfl fun a _ => aux_eq_lem_12276 fun k => by simp [and_comm]

omit [Fintype A] in
theorem sum_prod_le_of_finset_lem_6 (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1)
    (r : Fin n → A) (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 :=
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def logSumDef_17 (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem log_sum_lem_5 (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : logSumDef_17 w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b -
      ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [logSumDef_17, mul_sub, mul_sum]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have hm : (n : ℝ) * Real.negMulLog ((∑ b, π a b : ℕ) / n) =
      ∑ b, -Real.log ((∑ b, π a b : ℕ) / n) * π a b := by
    rw [← mul_sum, Real.negMulLog]; push_cast; field_simp
  rw [hm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases Nat.eq_zero_or_pos (π a b) with h | h
  · simp [h]
  have hm0 : ((∑ b, π a b : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (h.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ b))).ne'
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [Real.negMulLog, Real.log_div hp hn', Real.log_div hm0 hn', Real.log_div hp hm0]
  field_simp; ring

theorem exp_sum_le_of_finset_lem_7 (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ)
    (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, aux_sym_9001 r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (logSumDef_17 w n π) := by
  have key : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (logSumDef_17 w n π) *
      ∏ k, (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun i hi => by
    have hpos : ∀ k, 0 < (π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ) := fun k => by
      have h0 : 0 < π (r k) (i k) := Nat.pos_of_ne_zero fun h =>
        aux_iff_lem_435.1 ((congrFun₂ (hπ i hi) _ _).trans h) k rfl rfl
      exact div_pos (by exact_mod_cast h0)
        (by exact_mod_cast h0.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
    have hl : ∑ k, Real.log (w (r k) (i k)) = logSumDef_17 w n π +
        ∑ k, Real.log ((π (r k) (i k) : ℝ) / ((∑ b, π (r k) b : ℕ) : ℝ)) := by
      rw [log_sum_lem_5 w hn, sum_eq_lem_356 r i fun a b => Real.log (w a b),
        sum_eq_lem_356 r i fun a b => Real.log ((π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)), hπ i hi]
      ring
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← Real.exp_sum, hl, Real.exp_add,
      Real.exp_sum]
    exact congrArg _ (prod_congr rfl fun k _ => Real.exp_log (hpos k))
  rw [sum_congr rfl key, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (sum_prod_le_of_finset_lem_6
    (fun a b => (π a b : ℝ) / ((∑ b, π a b : ℕ) : ℝ)) (fun a b => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]; exact div_self_le_one _

theorem exp_sum_le_of_finset_lem_2 (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B))
    (hν : ∀ u ∈ W, aux_sym_4293 (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp [(Real.exp_pos _).le]
  have hs : ∑ b, ν b = n := by rw [← hν u hu]; exact sum_eq_lem_363 u
  have := exp_sum_le_of_finset_lem_7 (fun (_ : Unit) (_ : B) => (1 : ℝ)) hn (fun _ => ()) (fun _ b => ν b) W
    (fun i hi => by
      ext ⟨⟩ b; rw [← congrFun (hν i hi) b]; simpa using sum_eq_lem_30 (fun _ => ()) i b)
    fun _ _ _ => one_pos
  simpa [logSumDef_17, hs, hn.ne'] using this

theorem card_sum_le_of_finset_lem_11 (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with aux_sym_9001 r i' = aux_sym_9001 r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨aux_sym_9001 r i a b, aux_lt_lem_1087 ..⟩
  rw [← sum_fiberwise W cl f]
  refine (sum_le_sum fun c _ => (?_ : _ ≤ M)).trans ?_
  · by_cases he : ∃ i ∈ W, cl i = c
    · obtain ⟨i, h_step_35240, rfl⟩ := he
      refine (sum_congr (filter_congr fun i' _ => ?_) fun _ _ => rfl).trans_le (h i h_step_35240)
      exact ⟨fun e => funext₂ fun a b => congrArg Fin.val (congrFun₂ e a b),
        fun e => funext₂ fun a b => Fin.ext (congrFun₂ e a b)⟩
    · exact (sum_eq_zero fun i hi => (he ⟨i, mem_filter.1 hi⟩).elim).trans_le hM
  · simp [Fintype.card_fun, ← pow_mul, mul_comm]

end aux_sym_4249.AuxNs65.AuxNs4959
