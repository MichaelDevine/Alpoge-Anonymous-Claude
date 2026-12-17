module
public import Proofs.NumberField.NumberFieldPlaceMvpoly28

public section

namespace aux_sym_5167.V.aux_sym_7037
open NumberField

private theorem aux_lem_31600 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : wittNumberFieldMvpolyDef_16 d ι κ n s k J₀ Q) (aux_sym_5952 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : wittNumberFieldMvpolyDef_16 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 aux_sym_10106 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  refine h F hd J z ρ u g τ γ M ((Nat.cast_le.2 aux_sym_5952).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => ?_, (h4 i).2.2⟩) h5 aux_sym_10106 h7
  exact (mul_le_mul_of_nonneg_right hQ' (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a)

private theorem aux_le_lem_2313 (B aux_sym_10515 : ℕ → ℕ) (k : ℕ) :
    (B (aux_sym_10515 k) + 1) * (aux_sym_10515 k + 1) ≤ finsetSumDef_54 B aux_sym_10515 k :=
  (Finset.single_le_sum (f := fun j => (B (aux_sym_10515 j) + 1) * (aux_sym_10515 j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

theorem aux_decl_698 : AuxNs4113 := by
  intro B aux_sym_10515 hB hO
  refine ⟨⟨fun a b hab => Nat.add_le_add ?_ ?_, fun b => Nat.le_add_right _ _⟩, ?_⟩
  · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  intro d ι κ _ _ n s k h1 h2 hd hn hnk hs
  have h_step_3248 : k * k ≤ aux_sym_10515 k := (sq k).symm.le.trans (hO.1 k)
  have hk : k ≤ aux_sym_10515 k := (Nat.le_mul_self k).trans h_step_3248
  have hc := hO.2 d ι κ n s k _ _ h1 h2 hd hn hnk hs
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 hd).trans h_step_3248)
      (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 hd).trans h_step_3248)
      (by rw [Fintype.card_unit]; omega) hn (hnk.trans hk) (hs.trans hk))
  have hb := aux_le_lem_2313 B aux_sym_10515 k
  exact aux_lem_31600 hc (le_trans (by nlinarith) hb)
    ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hb)

end aux_sym_5167.V.aux_sym_7037
