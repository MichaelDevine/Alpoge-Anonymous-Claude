module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField

private lemma aux_ne_lem_254 (aux_sym_5528 : placeIdealDef_3) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | aux_sym_5179 (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := aux_sym_5528
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have h_step_10179 : {q : Nat.Primes | aux_sym_5179 (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_step_10179]
  exact h.preimage e.symm.injective.injOn

theorem aux_lem_15113 : auxDef_5184 := by
  classical
  intro aux_sym_5528 B τ _ _ j u hu b
  obtain ⟨e, he⟩ := aux_sym_5528
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (aux_sym_5179 (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, aux_sym_5179 (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ aux_sym_5179 (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (aux_ne_lem_254 ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => aux_ne_lem_254 ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have aux_sym_5417 : Real.log (aux_sym_5179 (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, aux_sym_5179]
      · rw [h1 h0, Real.log_one]
    simp [aux_sym_5417, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (aux_sym_5179 w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, aux_sym_5179 w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold aux_sym_5267
  congr 1
  · simp [Rat.infinitePlace_apply, aux_sym_5179]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end aux_sym_5167.V.aux_sym_6479.AuxNs370
