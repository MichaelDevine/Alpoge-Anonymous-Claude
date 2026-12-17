module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1476
open Module aux_sym_5167.V.aux_sym_7037

private theorem aux_lem_6329 {m : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0)
    (hb : aux_sym_388 m H) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ m ∧
      ∀ (E : Type) [CommRing E] (t : E),
        MvPolynomial.aeval (fun _ : Unit => t) H = Polynomial.aeval t p := by
  refine ⟨MvPolynomial.uniqueAlgEquiv ℤ Unit H,
    fun h => hH ((MvPolynomial.uniqueAlgEquiv ℤ Unit).injective (by rw [map_zero]; exact h)), ?_,
    fun E _ t => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h0
    have hn' := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h0)
    simp only [Finsupp.sum_single_index] at hn'
    exact absurd (hn'.trans hb.1) (not_le.2 hn)
  · have h : (Polynomial.aeval t).comp (MvPolynomial.uniqueAlgEquiv ℤ Unit).toAlgHom =
        MvPolynomial.aeval (fun _ : Unit => t) :=
      MvPolynomial.algHom_ext fun _ => by simp
    exact (AlgHom.congr_fun h H).symm

private theorem intermediate_field_finrank_le_lem_5 {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    {m : ℕ} {t : E} (ht : aux_sym_6190 m fun _ : Unit => t) :
    IsIntegral k t ∧ finrank k (IntermediateField.adjoin k {t}) ≤ m := by
  obtain ⟨H, h_step_8519, hb, hz⟩ := ht
  obtain ⟨p, hp0, hpd, aux_sym_398⟩ := aux_lem_6329 h_step_8519 hb
  set q := p.map (algebraMap ℤ k)
  have aux_sym_2439 : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 hp0
  have hqt : Polynomial.aeval t q = 0 := by rw [Polynomial.aeval_map_algebraMap, ← aux_sym_398, hz]
  have hint : IsIntegral k t := IsAlgebraic.isIntegral ⟨q, aux_sym_2439, hqt⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k t aux_sym_2439 hqt)).trans
    (Polynomial.natDegree_map_le.trans hpd)

theorem finrank_le_lem_46 {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {e : ℕ}
    {V : Finset E} (hV : AuxNs6548 e V) :
    FiniteDimensional k (IntermediateField.adjoin k (V : Set E)) ∧
      finrank k (IntermediateField.adjoin k (V : Set E)) ≤ e ^ e := by
  classical
  have key : ∀ s : Finset E, s ⊆ V → FiniteDimensional k (IntermediateField.adjoin k (s : Set E)) ∧
      finrank k (IntermediateField.adjoin k (s : Set E)) ≤ e ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, IntermediateField.adjoin_empty]
      exact ⟨inferInstance, by simp⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨hfin, hle⟩ := ih ((Finset.subset_insert a s).trans hs)
      obtain ⟨hint, aux_sym_8921⟩ :=
        intermediate_field_finrank_le_lem_5 (k := k) (hV.2 a (hs (Finset.mem_insert_self a s)))
      have heq : IntermediateField.adjoin k ((insert a s : Finset E) : Set E) =
          IntermediateField.adjoin k {a} ⊔ IntermediateField.adjoin k (s : Set E) := by
        rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
      have : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
      exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul aux_sym_8921 hle)⟩
  obtain ⟨hfin, hle⟩ := key V subset_rfl
  refine ⟨hfin, hle.trans ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [Nat.le_zero.1 hV.1]
  · exact Nat.pow_le_pow_right he hV.1

theorem intermediate_field_finrank_le_lem {k E : Type} [Field k] [Field E] [Algebra k E] (F F' : IntermediateField k E)
    [FiniteDimensional k F] [FiniteDimensional k F'] :
    FiniteDimensional k (F ⊔ F' : IntermediateField k E) ∧
      finrank k (F ⊔ F' : IntermediateField k E) ≤ finrank k F * finrank k F' :=
  ⟨inferInstance, IntermediateField.finrank_sup_le F F'⟩

theorem finrank_le_lem_45 {S : AuxNs1802} {g : ℕ} {θ : S.k} (h : S.AuxNs3915 g θ) : finrank ℚ S.k ≤ g := by
  obtain ⟨_, ⟨htop, ⟨μ, hμ0, h_step_34433, h_step_37279⟩, -⟩, -⟩ := h
  rw [← IntermediateField.finrank_top', ← htop]
  exact (intermediate_field_finrank_le_lem_5 (k := ℚ) ⟨μ, hμ0, h_step_34433, h_step_37279⟩).2

end AuxNs3019.AuxNs3294.AuxNs1476
