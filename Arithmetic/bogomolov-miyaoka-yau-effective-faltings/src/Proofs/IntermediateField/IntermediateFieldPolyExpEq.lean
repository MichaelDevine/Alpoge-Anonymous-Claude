module
public import Proofs.IntermediateField.IntermediateFieldValuationPolyNeZero5
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]

variable {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288}

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
private theorem exp_sum_eq_of_finset_lem {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
private theorem exp_le_lem_178 {P : aux_sym_360 k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (IntermediateFieldValuationNs10.aux_lem_166.1 ha) n

omit [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288] in
private theorem sum_eq_lem_77 (D : aux_sym_4569 k L) (Q : aux_sym_360 aux_sym_1352 aux_sym_1288) [DecidableEq (aux_sym_360 aux_sym_1352 aux_sym_1288)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem aux_mem_lem_1845 (hg : aux_sym_2928 k L = aux_sym_2928 aux_sym_1352 aux_sym_1288) (aux_sym_2720 : ∀ Q : aux_sym_360 aux_sym_1352 aux_sym_1288, ∃ t : L,
      R.AuxNs4300 t ∧ Q.1 (R.aux_sym_269 t) ≤ 1 ∧ ∀ P, R.aux_sym_7087 t P Q → sp P = Q)
    {D : aux_sym_4569 k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ aux_sym_2217 D) : R.aux_sym_269 f ∈ aux_sym_2217 (D.mapDomain sp) := by
  classical
  by_cases h_step_44254 : f ∈ R.W
  swap
  · rw [aux_eq_zero_lem_384 h_step_44254]
    exact zero_mem _
  refine exp_iff_lem_10.2 fun Q => ?_
  obtain ⟨t, ht, hQ, h_step_42453⟩ := aux_sym_2720 Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ valuationSubalgebraDef k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.aux_sym_269 a ≠ 0 ∧
      Q.aux_sym_61 (R.aux_sym_269 a) = if R.aux_sym_7087 t P Q then 1 else 0 := fun P hP =>
    ht.aux_ne_zero_lem_693 hg (Finset.mem_filter.1 hP).2 hQ
  choose! a h_step_43564 h_step_24638 h_step_42067 ha0 h_step_26397 using hloc
  have aux_sym_1276 : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ valuationSubalgebraDef k t := by
    refine aux_iff_lem_1147.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases h_step_2054 : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ h_step_2054]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [aux_sym_1276] using exp_le_lem_178 (h_step_42067 P' h_step_2054) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (aux_iff_lem_1147.1 (h_step_43564 P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (exp_iff_lem_10.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have h_step_42762 : D P' = 0 := by
        by_contra h
        exact h_step_2054 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [h_step_42762] using exp_iff_lem_10.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (aux_iff_lem_1147.1 (h_step_43564 P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (h_step_24638 P hP) _
  have h_step_47964 := aux_iff_lem_1147.1 (ht.aux_mem_lem_2701 hgA) Q hQ
  rw [aux_eq_lem_5377 h_step_44254 (prod_mem hpW), prod_eq_of_finset_lem_3 hpW, map_mul, map_prod] at h_step_47964
  let c : aux_sym_360 k L → ℤ := fun P => if R.aux_sym_7087 t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.aux_sym_269 (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [aux_eq_lem_15916, map_pow, Q.aux_eq_lem_12141 (ha0 P hP), h_step_26397 P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.aux_sym_7087 t P Q
    · simp [c, hN, aux_sym_1276]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, exp_sum_eq_of_finset_lem, Finset.sum_neg_distrib] at h_step_47964
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [sum_eq_lem_77]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.aux_sym_7087 t P Q
          · simp [c, hN, h_step_42453 P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.aux_sym_269 f)
      = Q.1 (R.aux_sym_269 f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' h_step_47964 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem AuxNs168.aux_lem_8167 (h : R.AuxNs168)
    (aux_sym_2720 : ∀ D : aux_sym_4569 k L, 0 ≤ D → ∀ f ∈ aux_sym_2217 D, R.aux_sym_269 f ∈ aux_sym_2217 (D.mapDomain sp)) : R.AuxNs2483 sp := by
  intro D f hf
  by_cases h_step_44254 : f ∈ R.W
  swap
  · rw [aux_eq_zero_lem_384 h_step_44254]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.fld_1539
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (aux_sym_360 k L))
  set E : aux_sym_4569 k L := D⁻ + (2 * aux_sym_2928 k L) • aux_sym_283 P₀ with hE
  have aux_sym_2202 : 0 ≤ (2 * aux_sym_2928 k L) • aux_sym_283 P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have h_step_4308 : 0 ≤ E := add_nonneg (negPart_nonneg D) aux_sym_2202
  have h_step_41980 : 2 * (aux_sym_2928 k L : ℤ) ≤ E.degree := by
    have := IntermediateFieldValuationNs10.aux_le_lem_931 (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ aux_sym_2202
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have h_step_32137 : (E.mapDomain sp).degree = E.degree := aux_eq_lem_97 sp E
  have hres : R.submoduleDef_56 (aux_sym_2217 E) = aux_sym_2217 (E.mapDomain sp) := by
    refine ht.eq_of_finrank_submodule_lem (aux_sym_2720 E h_step_4308) ?_
    have h1 := aux_eq_lem_11697 (k := k) (L := L) (D := E) (by omega)
    have h2 := aux_eq_lem_11697 (k := aux_sym_1352) (L := aux_sym_1288) (D := E.mapDomain sp) (by rw [h_step_32137, ← h.aux_sym_9579]; omega)
    rw [← h.aux_sym_9579, h_step_32137] at h2
    unfold aux_sym_284 at h1 h2
    omega
  refine exp_iff_lem_10.2 fun Q => ?_
  obtain ⟨ub, aux_sym_1520, h_step_12111, h_step_12121⟩ := ne_zero_of_finset_lem_8 (k := aux_sym_1352) (L := aux_sym_1288) (D := E.mapDomain sp)
    (by rw [h_step_32137, ← h.aux_sym_9579]; exact h_step_41980) {Q}
  obtain ⟨u, h_step_15817, h_step_41661, rfl⟩ := iff_of_submodule_lem_20.1 (hres ▸ aux_sym_1520)
  have hfu := aux_sym_2720 (D + E) hDE (f * u) (aux_mem_lem_1376 hf h_step_15817)
  rw [aux_eq_lem_5377 h_step_44254 h_step_41661, Finsupp.mapDomain_add] at hfu
  have hQ := exp_iff_lem_10.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.aux_eq_lem_12141 h_step_12111, h_step_12121 Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem AuxNs168.aux_exists_lem_60 (h : R.AuxNs168) : ∃ sp, R.AuxNs2483 sp := by
  obtain ⟨sp, aux_sym_2720⟩ := h.aux_le_lem_2477
  exact ⟨sp, h.aux_lem_8167 fun _ hD _ hf => aux_mem_lem_1845 h.aux_sym_9579 aux_sym_2720 hD hf⟩

end AuxNs353

end aux_sym_5167.aux_sym_3096
