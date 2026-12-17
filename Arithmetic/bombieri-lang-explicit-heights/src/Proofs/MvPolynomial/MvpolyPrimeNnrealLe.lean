import Proofs.MvPolynomial.MvpolySubmodulePrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

theorem aux_le_lem_8492 (k : ℕ) : 1 ≤ aux_sym_5464 k := Nat.one_le_two_pow

def mvpolyPrimeCardDef_13 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List AuxNs4834, (∀ T ∈ 𝒯, T.AuxNs406 ∧ k < T.k ∧ T.k ≤ aux_sym_5464 k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J → mvpolyEvalSumDef_2 s k ((Q + 1) * aux_sym_5464 k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.primeSumDef_5 p N y (fun v l => aux_sym_17 (y v l) / J) → mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ

theorem aux_lem_32714 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), mvpolyPrimeCardDef_13 ι κ φ n s k) :
    cardListDef aux_sym_5464 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 aux_sym_10106
  obtain ⟨𝒯, hwf, h_step_31698⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 aux_sym_10106
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M aux_sym_5952 hz hρ hu hM h_step_7713
  have h_step_28776 := aux_le_lem_8492 k
  have h_step_318 : J₀ ≤ (J₀ + Q + 1) * aux_sym_5464 k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) h_step_28776
    omega
  have h_step_8601 : (Q + 1) * aux_sym_5464 k ≤ (J₀ + Q + 1) * aux_sym_5464 k := Nat.mul_le_mul_right _ (by omega)
  have h_step_35628 : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast h_step_318) aux_sym_5952
  have h_step_23533 : (((Q + 1) * aux_sym_5464 k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h_step_8601) aux_sym_5952
  have h_step_2089 : (0 : ℝ) ≤ J := le_trans (by positivity) h_step_23533
  obtain ⟨T, hT, y, hV, hK⟩ := h_step_31698 Q J z ρ u g τ γ h_step_23533 ⟨hz, hρ, hu⟩
  obtain ⟨_, h_step_33949, _⟩ := hwf T hT
  have h_step_24397 : aux_sym_17 M ≤ T.k * J :=
    le_trans h_step_7713 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_33949.le) h_step_2089)
  obtain ⟨p, hp, N, h_step_41104, h_step_18917, hN, aux_sym_4271, hr⟩ := hH T hT J h_step_35628 y hV M hM h_step_24397
  exact ⟨p, hp, h_step_41104, lt_trans h_step_33949 h_step_18917, hK p N h_step_18917 hN aux_sym_4271 hr⟩

end aux_sym_5167.aux_sym_10514
