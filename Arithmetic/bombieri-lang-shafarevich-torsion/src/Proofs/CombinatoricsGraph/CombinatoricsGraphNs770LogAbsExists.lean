module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCountCardLeMvpoly

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}

theorem log_abs_exists_lem_2 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

omit [Fintype A] in
theorem combinatorics_graph_eq_lem_54 {a b : Fin n → A} (h : card_le_of_mvpoly_poly_lem_20 (fun x => x) a = card_le_of_mvpoly_poly_lem_20 (fun x => x) b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, a (σ k) = b k := by
  classical
  have hc (l : A) : Fintype.card {k // b k = l} = Fintype.card {k // a k = l} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    convert (congrFun h l).symm using 1 <;> simp only [card_le_of_mvpoly_poly_lem_20]
  exact ⟨Equiv.ofFiberEquiv fun l => Fintype.equivOfCardEq (hc l), fun k => Equiv.ofFiberEquiv_map _ k⟩

omit [Fintype A] [Fintype B] in
theorem combinatorics_graph_eq_lem_4646 {L L' : Type} {c : A → L} {c' : B → L'} {a : Fin n → A} {b : Fin n → B} {l : L} {l' : L'}
    (h : ∀ k, c (a k) = l ↔ c' (b k) = l') : card_le_of_mvpoly_poly_lem_20 c a l = card_le_of_mvpoly_poly_lem_20 c' b l' := by
  classical
  exact card_equiv (Equiv.refl _) (by simpa using h)

omit [Fintype A] in
theorem combinatorics_graph_eq_lem_2344 {L : Type} (c : A → L) (a : Fin n → A) (σ : Equiv.Perm (Fin n)) :
    card_le_of_mvpoly_poly_lem_20 c (fun k => a (σ k)) = card_le_of_mvpoly_poly_lem_20 c a := by
  classical
  funext l
  exact card_equiv σ (by simp)

theorem sum_eq_lem_1050 (a : Fin n → A) : ∑ l, card_le_of_mvpoly_poly_lem_20 (fun x => x) a l = n := by
  have h := sum_eq_lem_1362 (fun x => x) a fun _ => 1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  exact_mod_cast h.symm

def coreArithmeticDef_2378 (r : Fin n → A) (i : Fin n → B) (a : A) (b : B) : ℕ := card_le_of_mvpoly_poly_lem_20 (fun x => x) (fun k => (r k, i k)) (a, b)

theorem sum_eq_lem_1014 (r : Fin n → A) (i : Fin n → B) (f : A → B → ℝ) :
    ∑ k, f (r k) (i k) = ∑ a, ∑ b, f a b * coreArithmeticDef_2378 r i a b := by
  rw [sum_eq_lem_1362 (fun x => x) (fun k => (r k, i k)) fun p => f p.1 p.2, Fintype.sum_prod_type]
  rfl

omit [Fintype A] [Fintype B] in
theorem combinatorics_graph_iff_lem_106 {r : Fin n → A} {i : Fin n → B} {a : A} {b : B} :
    coreArithmeticDef_2378 r i a b = 0 ↔ ∀ k, r k = a → i k ≠ b := by
  simp [coreArithmeticDef_2378, card_le_of_mvpoly_poly_lem_20]

omit [Fintype A] in
theorem sum_eq_lem_98 (r : Fin n → A) (i : Fin n → B) (a : A) : ∑ b, coreArithmeticDef_2378 r i a b = card_le_of_mvpoly_poly_lem_20 (fun x => x) r a := by
  classical
  rw [card_le_of_mvpoly_poly_lem_20, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun b _ => ?_
  rw [coreArithmeticDef_2378, card_le_of_mvpoly_poly_lem_20]
  congr 1
  ext k
  simp

omit [Fintype B] in
theorem sum_eq_lem_106 (r : Fin n → A) (i : Fin n → B) (b : B) : ∑ a, coreArithmeticDef_2378 r i a b = card_le_of_mvpoly_poly_lem_20 (fun x => x) i b := by
  classical
  rw [card_le_of_mvpoly_poly_lem_20, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun a _ => ?_
  rw [coreArithmeticDef_2378, card_le_of_mvpoly_poly_lem_20]
  congr 1
  ext k
  simp [and_comm]

omit [Fintype A] in
theorem sum_prod_le_lem_22 (p : A → B → ℝ) (hp : ∀ a b, 0 ≤ p a b) (h1 : ∀ a, ∑ b, p a b ≤ 1) (r : Fin n → A)
    (W : Finset (Fin n → B)) : ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ 1 := by
  classical
  calc ∑ i ∈ W, ∏ k, p (r k) (i k) ≤ ∑ i : Fin n → B, ∏ k, p (r k) (i k) :=
        sum_le_univ_sum_of_nonneg fun i => prod_nonneg fun k _ => hp _ _
    _ = ∏ k, ∑ b, p (r k) b := (Fintype.prod_sum fun k b => p (r k) b).symm
    _ ≤ 1 := prod_le_one₀ (fun k _ => sum_nonneg fun b _ => hp _ _) fun k _ => h1 _

def IsLogSumLtPred (w : A → B → ℝ) (n : ℕ) (π : A → B → ℕ) : ℝ :=
  n * (∑ a, ∑ b, (π a b / n * Real.log (w a b) + Real.negMulLog (π a b / n)) -
    ∑ a, Real.negMulLog ((∑ b, π a b : ℕ) / n))

theorem log_sum_eq_lem_24 (w : A → B → ℝ) (hn : 0 < n) (π : A → B → ℕ) : IsLogSumLtPred w n π =
    ∑ a, ∑ b, Real.log (w a b) * π a b - ∑ a, ∑ b, Real.log (π a b / (∑ b, π a b : ℕ)) * π a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [IsLogSumLtPred, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  set m : ℕ := ∑ b, π a b with hm
  have artin_galois_le_lem_3434 : n * Real.negMulLog (m / n) = ∑ b, -(Real.log (m / n) * π a b) := by
    rw [sum_neg_distrib, ← mul_sum, ← Nat.cast_sum, ← hm, Real.negMulLog]
    field_simp
  rw [mul_sub, artin_galois_le_lem_3434, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases eq_or_ne (π a b) 0 with h0 | h0
  · simp [h0]
  have hp : (π a b : ℝ) ≠ 0 := by exact_mod_cast h0
  have hm0 : (m : ℝ) ≠ 0 := by
    have : π a b ≤ m := single_le_sum (f := π a) (fun _ _ => Nat.zero_le _) (mem_univ b)
    exact_mod_cast (by omega : m ≠ 0)
  rw [Real.negMulLog, Real.log_div hp hn', Real.log_div hp hm0, Real.log_div hm0 hn']
  field_simp
  ring

theorem exp_sum_prod_le_lem (w : A → B → ℝ) (hn : 0 < n) (r : Fin n → A) (π : A → B → ℕ) (W : Finset (Fin n → B))
    (hπ : ∀ i ∈ W, coreArithmeticDef_2378 r i = π) (hw : ∀ i ∈ W, ∀ k, 0 < w (r k) (i k)) :
    ∑ i ∈ W, ∏ k, w (r k) (i k) ≤ Real.exp (IsLogSumLtPred w n π) := by
  set p : A → B → ℝ := fun a b => π a b / (∑ b, π a b : ℕ) with hp
  have h_abs_hyp_36 : ∀ i ∈ W, ∏ k, w (r k) (i k) = Real.exp (IsLogSumLtPred w n π) * ∏ k, p (r k) (i k) := fun i hi => by
    have hpos (k : Fin n) : 0 < p (r k) (i k) := by
      have h0 : π (r k) (i k) ≠ 0 := fun h => combinatorics_graph_iff_lem_106.1 (hπ i hi ▸ h) k rfl rfl
      have h1 : π (r k) (i k) ≤ ∑ b, π (r k) b :=
        single_le_sum (f := π (r k)) (fun _ _ => Nat.zero_le _) (mem_univ _)
      exact div_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by exact_mod_cast (by omega : 0 < ∑ b, π (r k) b))
    have hsum : ∑ k, Real.log (w (r k) (i k)) = IsLogSumLtPred w n π + ∑ k, Real.log (p (r k) (i k)) := by
      rw [sum_eq_lem_1014 r i fun a b => Real.log (w a b), sum_eq_lem_1014 r i fun a b => Real.log (p a b),
        hπ i hi, log_sum_eq_lem_24 w hn, sub_add_cancel]
    rw [← prod_congr rfl fun k _ => Real.exp_log (hw i hi k), ← prod_congr rfl fun k _ => Real.exp_log (hpos k),
      ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, hsum]
  rw [sum_congr rfl h_abs_hyp_36, ← mul_sum]
  refine mul_le_of_le_one_right (Real.exp_pos _).le (sum_prod_le_lem_22 p (fun _ _ => by positivity) (fun a => ?_) r W)
  rw [← sum_div, ← Nat.cast_sum]
  exact div_self_le_one _

theorem exp_sum_le_lem_20 (hn : 0 < n) (ν : B → ℕ) (W : Finset (Fin n → B)) (hν : ∀ u ∈ W, card_le_of_mvpoly_poly_lem_20 (fun x => x) u = ν) :
    (#W : ℝ) ≤ Real.exp (n * ∑ b, Real.negMulLog (ν b / n)) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨u₀, h_ne_zero_hyp_810⟩
  · simpa using (Real.exp_pos _).le
  have hsum : ∑ b, ν b = n := hν u₀ h_ne_zero_hyp_810 ▸ sum_eq_lem_1050 u₀
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := exp_sum_prod_le_lem (fun (_ : Unit) (_ : B) => 1) hn (fun _ => ()) (fun _ => ν) W
    (fun u hu => funext fun a => funext fun b => by rw [← hν u hu, ← sum_eq_lem_106 fun _ => ()]; simp)
    fun _ _ _ => one_pos
  simpa [IsLogSumLtPred, hsum, hn'] using h

theorem card_sum_le_lem_104 (r : Fin n → A) (W : Finset (Fin n → B)) (f : (Fin n → B) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ W, open Classical in ∑ i' ∈ W with coreArithmeticDef_2378 r i' = coreArithmeticDef_2378 r i, f i' ≤ M) :
    ∑ i ∈ W, f i ≤ (n + 1) ^ (Fintype.card A * Fintype.card B) * M := by
  classical
  let cl : (Fin n → B) → A → B → Fin (n + 1) := fun i a b => ⟨coreArithmeticDef_2378 r i a b, sum_lt_lem_154 ..⟩
  have polynomial_rings_eq_lem_148 (i i' : Fin n → B) : cl i = cl i' ↔ coreArithmeticDef_2378 r i = coreArithmeticDef_2378 r i' := by simp only [cl, funext_iff, Fin.ext_iff]
  rw [← sum_fiberwise W cl]
  refine (sum_le_card_nsmul _ _ M fun π _ => ?_).trans_eq ?_
  · rcases (W.filter fun i => cl i = π).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · simpa [h0] using hM
    · obtain ⟨h_step_hyp_39924, rfl⟩ := mem_filter.1 hi
      simpa only [polynomial_rings_eq_lem_148] using h i h_step_hyp_39924
  · simp [← pow_mul, mul_comm]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs770
