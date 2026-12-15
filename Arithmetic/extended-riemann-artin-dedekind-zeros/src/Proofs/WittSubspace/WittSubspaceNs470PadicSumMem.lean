module

public import Proofs.CoreArithmetic.WittSubspaceNs470Matrix772
public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

theorem padic_val_sum_mem_of_prime_lem_2 (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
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

theorem padic_val_eq_of_prime_lem_12 (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := padic_val_sum_mem_of_prime_lem_2 ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem padic_val_ne_zero_of_prime_lem_4 (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem prod_ne_zero_lem_20 {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem det_eq_lem_72 (v : Fin k) :
    F.matrix_linear_eq_lem_10600 v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
  rw [Polynomial.eval_prod]
  simp

theorem coeff_prod_lt_lem_2 (b : ℕ) (m : Fin k) :
    (IsPolyProdLtPred2 F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold IsPolyProdLtPred2
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem padic_val_prime_coeff_ne_zero_lem (b : ℕ) (m : Fin k) : (IsPolyProdLtPred2 F b m).coeff 0 ≠ 0 := by
  rw [coeff_prod_lt_lem_2]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (prod_ne_zero_lem_20 F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem padic_val_coeff_eq_of_prime_lem (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((IsPolyProdLtPred2 F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, padic_val_ne_zero_of_prime_lem_4]
  have h1 : ∀ m, (padicValInt ℓ ((IsPolyProdLtPred2 F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have coeff_ne_zero_of_val_lem : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (prod_ne_zero_lem_20 F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [coeff_prod_lt_lem_2, padic_val_sum_mem_of_prime_lem_2 ℓ _ _ coeff_ne_zero_of_val_lem, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [padic_val_eq_of_prime_lem_12 ℓ (prod_ne_zero_lem_20 F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [det_eq_lem_72 F v, padic_val_sum_mem_of_prime_lem_2 ℓ _ _
      (fun w hw => prod_ne_zero_lem_20 F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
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

theorem poly_prod_mem_lem {b i : ℕ} (matrix_linear_eq_lem_7622 : b ≤ i) (m : Fin k) : polyPrimeDef_2 F i m = IsPolyProdLtPred2 F b m * IsPolyProdLtPred F b i m := by
  classical
  have hQ : polyPrimeDef_2 F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold polyPrimeDef_2 WittSubspaceNs1028.polyProdDef_6
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold IsPolyProdLtPred2 IsPolyProdLtPred
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' matrix_linear_eq_lem_7622]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem padic_val_coeff_ne_zero_of_prime_lem (ℓ : Nat.Primes) {b i : ℕ} (matrix_linear_eq_lem_7622 : b ≤ i) (hi : i ≤ 2 * F.MatrixLinearNs1918) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.padicValMatrixPrimeDef ℓ m ∧
      ∀ j < b, (IsPolyProdLtPred F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set mvpoly_poly_det_exists_lem_2 : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with h_diff_on_diff_hyp_6
  have h_step_hyp_12426 : ∀ s, mvpoly_poly_det_exists_lem_2 s ≠ 0 := fun s => prod_ne_zero_lem_20 F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := poly_coeff_prod_eq_zero_lem mvpoly_poly_det_exists_lem_2 h_step_hyp_12426 n b
  have hq : IsPolyProdLtPred F b i m = ∏ s, (Polynomial.X + Polynomial.C (mvpoly_poly_det_exists_lem_2 s)) ^ n s := by
    unfold IsPolyProdLtPred
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, mvpoly_poly_det_exists_lem_2 s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (h_step_hyp_12426 s), ?_, ?_⟩
  · have hd : F.matrix_linear_eq_lem_10600 m = ∏ s : {w : Fin k // w ≠ m}, mvpoly_poly_det_exists_lem_2 s := by
      rw [det_eq_lem_72 F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [padic_val_sum_mem_of_prime_lem_2 ℓ _ _ (fun s _ => pow_ne_zero _ (h_step_hyp_12426 s))]
    unfold WittSubspaceNs1028.padicValMatrixPrimeDef
    rw [hd, padic_val_sum_mem_of_prime_lem_2 ℓ _ _ (fun s _ => h_step_hyp_12426 s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [padic_val_eq_of_prime_lem_12 ℓ (h_step_hyp_12426 s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.MatrixLinearNs1918) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
