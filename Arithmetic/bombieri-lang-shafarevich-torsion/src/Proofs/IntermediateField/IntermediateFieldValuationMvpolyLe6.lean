import Proofs.IntermediateField.IntermediateFieldMvpolyIdealLe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.K
open MvPolynomial Module Set
open AuxNs (aux_sym_7787)
open aux_sym_10583 (aux_sym_407 Over aux_sym_9734)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem aux_sym_4240.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : aux_sym_4240 k z D a) (h' : aux_sym_4240 k z D' b) : aux_sym_4240 k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem aux_sym_4240.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : aux_sym_4240 k z D a) (e : D ≤ D') : aux_sym_4240 k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem aux_lem_11135 {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem aux_lem_29426 [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : AuxNs6552 S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, aux_sym_9507 k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ aux_sym_4240 k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, aux_sym_7167, aux_sym_4350⟩ := aux_lem_44 (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, aux_sym_1252⟩ := mvpoly_card_iff_lem (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact aux_sym_7167)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans aux_sym_4350
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff aux_sym_7167).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((aux_sym_1252 R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (aux_sym_32 hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 aux_sym_1252
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, aux_sym_1323, aux_sym_1492⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := aux_sym_1492 p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine aux_lem_11135 aux_sym_1323 fun i => ?_
  obtain ⟨l, hl⟩ := aux_sym_1492 i
  rw [hl, ← d2]
  exact aeval_of_mvpoly_lem_57 _ (d1 l) O o
theorem aux_lem_7939 : AuxNs2474 := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 aux_sym_1252 using fun o : Option ι => aux_lem_29426 hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (aux_sym_32 hT _))
  have h : ∀ o : Option ι, aux_sym_4240 aux_sym_7787 (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aeval_of_mvpoly_lem_57 _ le_rfl).mul (aux_sym_1252 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem aux_lem_19349 : AuxNs539 := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (aux_sym_369 (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨aux_sym_2342 ξ, h.2⟩⟩⟩
theorem aux_lem_790 : auxDef_3800 := fun N => by
  obtain ⟨c, hc⟩ := aux_lem_1498 (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : aux_sym_918 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : aux_sym_918 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
      simp only [aeval_iff_lem_7, aeval_rename]
      by_cases i : AuxNs292 (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (aux_iff_lem_2.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => aux_sym_1323 Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => aux_sym_1492 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => aux_sym_4257 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_le_of_mvpoly_ideal_lem hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := key .inl
  obtain ⟨q', h_step_14288, h_step_19344, h_step_47226⟩ := key .inr
  refine ⟨q, q', aux_sym_1323, h_step_14288, aux_sym_1492, h_step_19344, fun a b h ha hb => ?_⟩
  haveI : (aux_sym_407 aux_sym_7787 (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := aux_sym_407 aux_sym_7787 (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := aux_sym_10583.D.aux_sym_296 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => aux_sym_4257 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_step_47226 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := aeval_iff_lem_7.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aeval_iff_lem_7, aeval_rename]
  · have := aeval_iff_lem_7.1 (le m)
    rwa [aeval_rename] at this
  · rwa [aeval_iff_lem_7, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(aux_iff_lem_2.2 hQ).1, le⟩
theorem aux_lem_23842 : auxDef_4593 := fun N Ω Ω' _ _ _ _ _ ξ aux_sym_444 η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := aux_sym_268 (z := Sum.elim aux_sym_444 η') .inl i' (Sum.forall.2 ⟨aux_sym_2342 aux_sym_444, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end aux_sym_10004.K
