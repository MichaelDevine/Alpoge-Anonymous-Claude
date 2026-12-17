import Proofs.General.AuxDefs10

set_option autoImplicit false

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.D

theorem aux_sym_6390.aux_sym_10633 {E ι : Type} [Field E] [CharZero E] {t : ℕ} (x : ι → E) (ψ : Fin t → MvPolynomial ι ℚ) :
    ∃ 𝒯 : Set (Set E), 𝒯.Finite ∧ ∀ O : ValuationSubring E, Over ℚ O → ((∃ T ∈ 𝒯, T ⊆ O) ↔ aux_sym_8606 ψ O x) := by
  refine ⟨(fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, (Set.toFinite _).image _,
    fun O aux_sym_7136 => ⟨?_, fun ⟨h, l, e⟩ => ⟨_, ⟨l, fun z => ?_, rfl⟩, Set.insert_subset ?_ (Set.range_subset_iff.2 h)⟩⟩⟩
  · rintro ⟨_, ⟨l, n, rfl⟩, h⟩
    have m : ∀ i, x i ∈ O := fun i => h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have a : ∀ P : MvPolynomial ι ℚ, aeval x P ∈ O := fun P => by
      induction P using MvPolynomial.induction_on with
      | C c => rw [aeval_C]; exact aux_sym_7136 c
      | add p q hp hq => rw [map_add]; exact O.add_mem _ _ hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact O.mul_mem _ _ hp (m i)
    have b := (O.valuation_le_one_iff _).2 (h (Set.mem_insert _ _))
    rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 n)] at b
    exact ⟨m, l, le_antisymm ((O.valuation_le_one_iff _).2 (a _)) b⟩
  · rw [z, map_zero] at e
    exact zero_ne_one e
  · exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, e, inv_one])

theorem aux_sym_6390.aux_decl_319 {L : Type} [Field L] (i i' : Algebra ℚ L) (S : Set L) (x : L)
    (h : letI := i; IsAlgebraic (IntermediateField.adjoin ℚ S) x) :
    letI := i'; IsAlgebraic (IntermediateField.adjoin ℚ S) x := by
  obtain rfl : i = i' := Subsingleton.elim _ _
  exact h

attribute [local irreducible] finsetSumDef_19 aux_sym_6299 sumDef_192

theorem aux_lt_lem_209 : AuxStruct216 → (∀ a, 0 < a → AuxNs643 a 0) → auxDef_10248 → aux_sym_7646.AuxNs1184 → auxDef_12995 → ∀ a, 0 < a → mvpolyAlgHomCoeffDef a 0 := by
  intro o hm cl fib aux_sym_6313 a ha s N n d t E _ _ x ψ top aux_sym_3431 aux_sym_1573
  obtain ⟨𝒯, fin, hT⟩ := aux_sym_6390.aux_sym_10633 x ψ
  obtain ⟨c', θ, aux_sym_5495, tor⟩ := hm a ha N n d (AuxStruct7 s N d)
  obtain ⟨𝒞, hC⟩ := cl _ _ _ _ _ _ θ tor
  obtain ⟨p, m, τ, f, g, aux_sym_5436, aux_sym_1305, ga, fr⟩ := fib _ _ _ _ _ _ c' θ 𝒞 aux_sym_5495 ℚ E (sumDef_192 x) 𝒯 ((hC E _).2 aux_sym_3431) fin
    fun T q O aux_sym_7136 l => ⟨_, 1, aux_sym_1573 O ((hT O aux_sym_7136).1 ⟨T, q, l⟩), (o.aux_sym_6299 _ _ _ _).1.symm⟩
  exact ⟨p, τ, g, aux_sym_6313 E _ t p m x ψ τ f top aux_sym_5436 aux_sym_1305 fun O aux_sym_7136 => by simpa only [hT O aux_sym_7136] using fr O aux_sym_7136,
    fun α => aux_sym_6390.aux_decl_319 _ _ _ _ (ga α)⟩

end aux_sym_7646.D
