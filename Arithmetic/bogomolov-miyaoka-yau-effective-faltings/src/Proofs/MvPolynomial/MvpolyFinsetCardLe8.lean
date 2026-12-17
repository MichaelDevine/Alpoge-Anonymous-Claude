module
public import Proofs.NumberField.NumberFieldMvpolyFinsetEq7

@[expose] public section

namespace AuxNs3019.AuxNs4389.aux_sym_7037

open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem mvpoly_finset_le_lem_2 {ι F : Type} [Fintype ι] [Field F]
    [CharZero F] {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ} (w : ℕ → ℕ)
    (n : ℕ) :
    ∀ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), T.card = n → j + T.card ≤ T₀.card →
      T ⊆ T₀ → mvpolyFinsetAevalDef_14 T ρ x → (∀ i ∉ T, aux_sym_388 ((auxDef_10971 w)^[j] m₀) (ρ i)) →
      (∀ i ∉ T₀, ρ i = ρ₀ i) →
      ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
        mvpolyFinsetAevalDef_14 T ρ x ∧ (∀ i ∉ T, aux_sym_388 ((auxDef_10971 w)^[j] m₀) (ρ i)) ∧
        (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ aux_sym_6190 (w ((auxDef_10971 w)^[j] m₀)) fun t : T => x t := by
  classical
  induction n with
  | zero =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : aux_sym_6190 (w ((auxDef_10971 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, -⟩ := mvpoly_eq_of_finset_lem hx hb hex
      rw [Finset.card_eq_zero] at hn
      simp [hn] at hs
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩
  | succ n ih =>
    intro j T ρ hn hj hT hx hb hρ
    by_cases hex : aux_sym_6190 (w ((auxDef_10971 w)^[j] m₀)) fun t : T => x t
    · obtain ⟨s, hs, ρ', hx', hb', h_step_39170⟩ := mvpoly_eq_of_finset_lem hx hb hex
      have hcard : (T.erase s).card = n := by rw [Finset.card_erase_of_mem hs]; omega
      refine ih (j + 1) (T.erase s) ρ' hcard (by omega) ((Finset.erase_subset s T).trans hT) hx'
        ?_ ?_
      · intro i hi
        rw [Function.iterate_succ_apply']
        exact hb' i hi
      · intro i hi
        rw [h_step_39170 i fun h => hi (hT h), hρ i hi]
    · exact ⟨j, T, ρ, by omega, hT, hx, hb, hρ, hex⟩

theorem mvpoly_finset_le_lem_3 {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {T₀ : Finset ι} {ρ₀ : ι → MvPolynomial ι ℤ} {x : ι → F} {m₀ : ℕ}
    (hx : mvpolyFinsetAevalDef_14 T₀ ρ₀ x) (hρ : ∀ i ∉ T₀, aux_sym_388 m₀ (ρ₀ i)) (w : ℕ → ℕ) :
    ∃ (j : ℕ) (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ), j ≤ T₀.card ∧ T ⊆ T₀ ∧
      mvpolyFinsetAevalDef_14 T ρ x ∧ (∀ i ∉ T, aux_sym_388 ((auxDef_10971 w)^[j] m₀) (ρ i)) ∧
      (∀ i ∉ T₀, ρ i = ρ₀ i) ∧ ¬ aux_sym_6190 (w ((auxDef_10971 w)^[j] m₀)) fun t : T => x t :=
  mvpoly_finset_le_lem_2 w T₀.card 0 T₀ ρ₀ rfl (by simp) subset_rfl hx
    (by simpa using hρ) fun _ _ => rfl

end AuxNs3019.AuxNs4389.aux_sym_7037
