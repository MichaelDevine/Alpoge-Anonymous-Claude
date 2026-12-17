module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507

theorem aux_lem_17689 (h_step_24345 : polyPrimeDef_10) {p : ℕ} [Fact p.Prime] {a b E : ℕ} {Q : aux_sym_1448 p}
    (hQ : coeffDef_16 p a b E Q) (k : ℕ) : coeffDef_16 p a b (E - k * a) ((mvpolyPolySumDef_10 p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.sub_sub]
    exact (h_step_24345 p a b (E - k * a) _ 0).1 ih

theorem aux_lem_9405 (h_step_24345 : polyPrimeDef_10) : detPrimeFinsetDef := by
  intro p _ a b E T Q hQ
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ,
      w = (∑ k : Fin (T + 1), (E - (k : ℕ) * a)) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hP : ∏ i, aux_decl_357 p b T Q (σ i) i = 0
    · rw [hP, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    have aux_sym_8036 : ∀ i, aux_decl_357 p b T Q (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)
    have hle : ∀ i : Fin (T + 1), p * (a + b) * (i : ℕ) ≤ E - (σ i : ℕ) * a := fun i =>
      not_lt.1 fun hlt => aux_sym_8036 i ((aux_lem_17689 h_step_24345 hQ (σ i) i).2 hlt)
    have aux_sym_8200 := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => aux_decl_357 p b T Q (σ i) i)
      (fun i => (E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ)) fun i _ => (aux_lem_17689 h_step_24345 hQ (σ i) i).1
    have hsum : (∑ i, ((E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ))) = w := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hle i),
        Equiv.sum_comp σ (fun k : Fin (T + 1) => E - (k : ℕ) * a), hw]
    rw [hsum] at aux_sym_8200
    have hC := (MvPolynomial.isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b)
      (((Equiv.Perm.sign σ : ℤ) : aux_sym_7328 p))).mul aux_sym_8200
    rw [zero_add, map_intCast] at hC
    exact hC
  · rw [hw, ← Fin.sum_univ_eq_sum_range (fun j => E - p * (a + b) * j)]
    calc _ ≤ (∑ _k : Fin (T + 1), E) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) :=
          Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ => Nat.sub_le _ _) _
      _ ≤ ∑ j : Fin (T + 1), (E - p * (a + b) * (j : ℕ)) := by
        rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => le_tsub_add

end aux_sym_5167.AuxNs191.aux_sym_9507
