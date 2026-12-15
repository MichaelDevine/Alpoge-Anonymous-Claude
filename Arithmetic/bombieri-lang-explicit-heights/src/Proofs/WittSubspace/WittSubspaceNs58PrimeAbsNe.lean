module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField

private lemma prime_abs_ne_lem_2 (IsDisjointAbsPrimeEventuallyPred : IsFinPlaceIdealNormIdealExistsPred2) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | padicNormAbsPrimeDef (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := IsDisjointAbsPrimeEventuallyPred
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have h_closed_hyp_32 : {q : Nat.Primes | padicNormAbsPrimeDef (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [h_closed_hyp_32]
  exact h.preimage e.symm.injective.injOn

theorem witt_subspace_eq_lem_1612 : IsPolynomialRingsEqPred566 := by
  classical
  intro IsDisjointAbsPrimeEventuallyPred B τ _ _ j u hu b
  obtain ⟨e, he⟩ := IsDisjointAbsPrimeEventuallyPred
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (padicNormAbsPrimeDef (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, padicNormAbsPrimeDef (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ padicNormAbsPrimeDef (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (prime_abs_ne_lem_2 ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => prime_abs_ne_lem_2 ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have diff_on_diff_exists_lem_8 : Real.log (padicNormAbsPrimeDef (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, padicNormAbsPrimeDef]
      · rw [h1 h0, Real.log_one]
    simp [diff_on_diff_exists_lem_8, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (padicNormAbsPrimeDef w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, padicNormAbsPrimeDef w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold infPlaceFinPlaceDef_4
  congr 1
  · simp [Rat.infinitePlace_apply, padicNormAbsPrimeDef]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
