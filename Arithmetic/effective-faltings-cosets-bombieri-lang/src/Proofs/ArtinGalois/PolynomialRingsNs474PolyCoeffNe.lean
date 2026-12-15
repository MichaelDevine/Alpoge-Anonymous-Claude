module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open Module Arithmetic2.V.EffectiveForm

private theorem poly_coeff_ne_zero_of_mvpoly_lem {m : ℕ} {H : MvPolynomial Unit ℤ} (hH : H ≠ 0)
    (hb : Bounded2 m H) :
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

private theorem finrank_le_lem_134 {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
    {m : ℕ} {t : E} (ht : Exceptional m fun _ : Unit => t) :
    IsIntegral k t ∧ finrank k (IntermediateField.adjoin k {t}) ≤ m := by
  obtain ⟨H, h_ne_zero_hyp_280, hb, hz⟩ := ht
  obtain ⟨p, hp0, hpd, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := poly_coeff_ne_zero_of_mvpoly_lem h_ne_zero_hyp_280 hb
  set q := p.map (algebraMap ℤ k)
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 hp0
  have hqt : Polynomial.aeval t q = 0 := by rw [Polynomial.aeval_map_algebraMap, ← matrix_linear_eq_of_mvpoly_poly_lem_12, hz]
  have hint : IsIntegral k t := IsAlgebraic.isIntegral ⟨q, polynomial_rings_eq_lem_1442, hqt⟩
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero k t polynomial_rings_eq_lem_1442 hqt)).trans
    (Polynomial.natDegree_map_le.trans hpd)

theorem finrank_card_le_of_poly_nat_deg_lem {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {e : ℕ}
    {V : Finset E} (hV : PolynomialRingsNs2214 e V) :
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
      obtain ⟨hint, IsPolyCoeffNatDegLePred6⟩ :=
        finrank_le_lem_134 (k := k) (hV.2 a (hs (Finset.mem_insert_self a s)))
      have heq : IntermediateField.adjoin k ((insert a s : Finset E) : Set E) =
          IntermediateField.adjoin k {a} ⊔ IntermediateField.adjoin k (s : Set E) := by
        rw [Finset.coe_insert, Set.insert_eq, IntermediateField.adjoin_union]
      have : FiniteDimensional k (IntermediateField.adjoin k {a}) :=
        IntermediateField.adjoin.finiteDimensional hint
      rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
      exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul IsPolyCoeffNatDegLePred6 hle)⟩
  obtain ⟨hfin, hle⟩ := key V subset_rfl
  refine ⟨hfin, hle.trans ?_⟩
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [Nat.le_zero.1 hV.1]
  · exact Nat.pow_le_pow_right he hV.1

theorem finrank_le_lem_2 {k E : Type} [Field k] [Field E] [Algebra k E] (F F' : IntermediateField k E)
    [FiniteDimensional k F] [FiniteDimensional k F'] :
    FiniteDimensional k (F ⊔ F' : IntermediateField k E) ∧
      finrank k (F ⊔ F' : IntermediateField k E) ≤ finrank k F * finrank k F' :=
  ⟨inferInstance, IntermediateField.finrank_sup_le F F'⟩

theorem finrank_le_lem_150 {S : MatrixLinearNs708} {g : ℕ} {θ : S.k} (h : S.PolynomialRingsNs1340 g θ) : finrank ℚ S.k ≤ g := by
  obtain ⟨_, ⟨htop, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩, -⟩, -⟩ := h
  rw [← IntermediateField.finrank_top', ← htop]
  exact (finrank_le_lem_134 (k := ℚ) ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩).2

end Corollaries.LogCotangent.PolynomialRingsNs474
