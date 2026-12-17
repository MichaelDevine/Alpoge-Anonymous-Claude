module

public import Proofs.NumberField.NumberFieldPlaceMvpoly28

public section

namespace aux_sym_5167.V.aux_sym_7037
open NumberField

namespace AuxNs4113

theorem aux_lem_31600 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : wittNumberFieldMvpolyDef_16 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 aux_sym_10106 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 aux_sym_5952).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 aux_sym_10106 h7

theorem aux_lem_13720 (B aux_sym_10515 : ℕ → ℕ) : aux_sym_8606 (finsetSumDef_54 B aux_sym_10515) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold finsetSumDef_54
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem aux_le_lem_516 (B aux_sym_10515 : ℕ → ℕ) (k : ℕ) :
    (B (aux_sym_10515 k) + 1) * (aux_sym_10515 k + 1) ≤ finsetSumDef_54 B aux_sym_10515 k := by
  unfold finsetSumDef_54
  exact (Finset.single_le_sum (f := fun j => (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end AuxNs4113

open AuxNs4113 in
theorem aux_decl_698 : AuxNs4113 := by
  intro B aux_sym_10515 hB hO
  refine ⟨aux_lem_13720 B aux_sym_10515, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 aux_sym_10106
  have hk : k * k ≤ aux_sym_10515 k := by simpa [sq] using hO.1 k
  have h_step_3248 : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (aux_sym_10515 k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := aux_le_lem_516 B aux_sym_10515 k
  have aux_sym_5952 : B (aux_sym_10515 k) ≤ finsetSumDef_54 B aux_sym_10515 k := le_trans (by nlinarith) hT
  have hQ : (B (aux_sym_10515 k) + 1) * aux_sym_10515 k ≤ finsetSumDef_54 B aux_sym_10515 k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact aux_lem_31600 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 aux_sym_10106 (hC.mono aux_sym_5952 le_rfl)) le_rfl hQ

end aux_sym_5167.V.aux_sym_7037
