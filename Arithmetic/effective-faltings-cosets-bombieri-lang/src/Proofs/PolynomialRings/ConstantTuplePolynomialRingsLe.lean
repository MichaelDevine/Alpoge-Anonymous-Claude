import Proofs.MatrixLinear.ConstantTupleConstantSizeC

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

theorem polynomial_rings_le_lem_1550 (k : ℕ) : 1 ≤ constantSizeC k := Nat.one_le_two_pow

def IsMvpolyPolyCardExistsPred54 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List WittSubspaceNs848, (∀ T ∈ 𝒯, T.MatrixLinearNs126 ∧ k < T.k ∧ T.k ≤ constantSizeC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → IsMvpolyPolyPropPred182 s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.IsPrimeLePred104 p N y (fun v l => artinGaloisDef (y v l) / J) → IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ

theorem polynomial_rings_prop_lem_1992 (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), IsMvpolyPolyCardExistsPred54 ι κ φ n s k) :
    IsCardExistsPred90 constantSizeC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  obtain ⟨𝒯, hwf, h_mem_hyp_2456⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_step_hyp_8770
  have h_eq_hyp_4966 := polynomial_rings_le_lem_1550 k
  have h_le_hyp_76 : J₀ ≤ (J₀ + Q + 1) * constantSizeC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) h_eq_hyp_4966
    omega
  have h_le_hyp_2332 : (Q + 1) * constantSizeC k ≤ (J₀ + Q + 1) * constantSizeC k := Nat.mul_le_mul_right _ (by omega)
  have h_lt_hyp_1466 : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast h_le_hyp_76) matrix_eq_zero_lem_168
  have h_le_hyp_6572 : (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h_le_hyp_2332) matrix_eq_zero_lem_168
  have h_le_hyp_578 : (0 : ℝ) ≤ J := le_trans (by positivity) h_le_hyp_6572
  obtain ⟨T, hT, y, hV, hK⟩ := h_mem_hyp_2456 Q J z ρ u g τ γ h_le_hyp_6572 ⟨hz, hρ, hu⟩
  obtain ⟨_, h_mem_hyp_2636, _⟩ := hwf T hT
  have h_le_hyp_6796 : artinGaloisDef M ≤ T.k * J :=
    le_trans h_step_hyp_8770 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_hyp_2636.le) h_le_hyp_578)
  obtain ⟨p, hp, N, h_not_hyp_164, h_prime_mem_hyp_6, hN, prop_fld_854, hr⟩ := hH T hT J h_lt_hyp_1466 y hV M hM h_le_hyp_6796
  exact ⟨p, hp, h_not_hyp_164, lt_trans h_mem_hyp_2636 h_prime_mem_hyp_6, hK p N h_prime_mem_hyp_6 hN prop_fld_854 hr⟩

end Arithmetic2.ConstantTuple
