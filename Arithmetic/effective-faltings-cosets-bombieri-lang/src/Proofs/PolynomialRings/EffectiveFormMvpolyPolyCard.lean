module
public import Proofs.PolynomialRings.GeneratedCotangentMvpolyPolyEq

@[expose] public section

namespace Corollaries.GeneratedCotangent.EffectiveForm

open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem mvpoly_poly_card_exists_lem {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → IsMvpolyPolyPropPred238 T ρ x → (∀ i ∉ T, Bounded2 ((coreArithmeticDef_2284 w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        IsMvpolyPolyPropPred238 T ρ x ∧ (∀ i ∉ T, Bounded2 ((coreArithmeticDef_2284 w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional (w ((coreArithmeticDef_2284 w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional (w ((coreArithmeticDef_2284 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := mvpoly_poly_eq_lem_208 hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : Exceptional (w ((coreArithmeticDef_2284 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', h_le_hyp_10960⟩ := mvpoly_poly_eq_lem_208 hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [h_le_hyp_10960 i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_264 {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : IsMvpolyPolyPropPred238 T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, Bounded2 m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      IsMvpolyPolyPropPred238 T ρ x ∧ (∀ i ∉ T, Bounded2 ((coreArithmeticDef_2284 w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ Exceptional (w ((coreArithmeticDef_2284 w)^[j] m₀)) fun t : T => x t :=
  mvpoly_poly_card_exists_lem w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end Corollaries.GeneratedCotangent.EffectiveForm
