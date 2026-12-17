module

public import Proofs.Polynomial.PolyMatrixFinset16
public import Proofs.Polynomial.PolyMatrixIdealLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2875

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

theorem sum_prod_eq_of_finset_lem_22 (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValInt ℓ (∏ x ∈ s, f x) = ∑ x ∈ s, padicValInt ℓ (f x) := by
  classical
  haveI := Fact.mk ℓ.2
  revert hf
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValInt.mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
    ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem aux_eq_lem_11416 (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := sum_prod_eq_of_finset_lem_22 ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem aux_eq_lem_15668 (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem aux_ne_zero_lem_429 {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem aux_lem_6019 (v : Fin k) :
    F.aux_sym_8326 v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
  rw [Polynomial.eval_prod]
  simp

theorem finset_coeff_lt_lem_2 (b : ℕ) (m : Fin k) :
    (polyFinsetProdDef_13 F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold polyFinsetProdDef_13
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem coeff_ne_zero_lem_12 (b : ℕ) (m : Fin k) : (polyFinsetProdDef_13 F b m).coeff 0 ≠ 0 := by
  rw [finset_coeff_lt_lem_2]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (aux_ne_zero_lem_429 F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem coeff_sum_lem_2 (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((polyFinsetProdDef_13 F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, aux_eq_lem_15668]
  have h1 : ∀ m, (padicValInt ℓ ((polyFinsetProdDef_13 F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have aux_sym_8036 : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (aux_ne_zero_lem_429 F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [finset_coeff_lt_lem_2, sum_prod_eq_of_finset_lem_22 ℓ _ _ aux_sym_8036, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [aux_eq_lem_11416 ℓ (aux_ne_zero_lem_429 F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [aux_lem_6019 F v, sum_prod_eq_of_finset_lem_22 ℓ _ _
      (fun w hw => aux_ne_zero_lem_429 F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
      ← Finset.filter_ne', Finset.sum_filter]
  have hsplit : ∀ v w, (if w ≠ v then g v w else 0) =
      (if w < v then g v w else 0) + (if v < w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy w v with h | h | h
    · simp [h, h.ne, (not_lt.2 h.le)]
    · subst h
      simp
    · simp [h, h.ne', (not_lt.2 h.le)]
  have h3 : ∑ v, ∑ w, (if w ≠ v then g v w else 0) =
      2 * ∑ m, ∑ w, (if w < m then g m w else 0) := by
    have hc : ∑ v, ∑ w, (if v < w then g v w else 0) = ∑ v, ∑ w, (if w < v then g v w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hc]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => h2 v), h3]
  ring

theorem aux_eq_lem_1339 {b i : ℕ} (aux_sym_6026 : b ≤ i) (m : Fin k) : aux_sym_4709 F i m = polyFinsetProdDef_13 F b m * polyFinsetProdDef_12 F b i m := by
  classical
  have hQ : aux_sym_4709 F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold aux_sym_4709 AuxNs5834.polyFinsetProdDef_3
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold polyFinsetProdDef_13 polyFinsetProdDef_12
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' aux_sym_6026]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem poly_coeff_ne_zero_lem_3 (ℓ : Nat.Primes) {b i : ℕ} (aux_sym_6026 : b ≤ i) (hi : i ≤ 2 * F.aux_sym_7579) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.auxDef_12490 ℓ m ∧
      ∀ j < b, (polyFinsetProdDef_12 F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set aux_sym_4684 : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with h_step_12493
  have h_step_10968 : ∀ s, aux_sym_4684 s ≠ 0 := fun s => aux_ne_zero_lem_429 F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := poly_coeff_eq_zero_lem_6 aux_sym_4684 h_step_10968 n b
  have hq : polyFinsetProdDef_12 F b i m = ∏ s, (Polynomial.X + Polynomial.C (aux_sym_4684 s)) ^ n s := by
    unfold polyFinsetProdDef_12
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, aux_sym_4684 s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (h_step_10968 s), ?_, ?_⟩
  · have hd : F.aux_sym_8326 m = ∏ s : {w : Fin k // w ≠ m}, aux_sym_4684 s := by
      rw [aux_lem_6019 F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [sum_prod_eq_of_finset_lem_22 ℓ _ _ (fun s _ => pow_ne_zero _ (h_step_10968 s))]
    unfold AuxNs5834.auxDef_12490
    rw [hd, sum_prod_eq_of_finset_lem_22 ℓ _ _ (fun s _ => h_step_10968 s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [aux_eq_lem_11416 ℓ (h_step_10968 s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.aux_sym_7579) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end aux_sym_10207.aux_sym_4778.AuxNs2875
