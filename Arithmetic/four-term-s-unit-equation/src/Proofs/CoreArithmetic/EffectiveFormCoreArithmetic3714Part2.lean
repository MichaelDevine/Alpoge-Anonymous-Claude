module

public import Proofs.WittSubspace.EffectiveFormCardLePred42

public section

namespace Arithmetic2.V.EffectiveForm
open NumberField

namespace CoreArithmeticNs2410

theorem core_arithmetic_prop_lem_3714 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : MvpolyPolyDiscrStruct4 d ι κ n s k J₀ Q) (matrix_eq_zero_lem_168 : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : MvpolyPolyDiscrStruct4 d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 matrix_eq_zero_lem_168).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 core_arithmetic_eq_lem_23628 h7

theorem core_arithmetic_le_lem_2838 (B blockSize : ℕ → ℕ) : CoreArithmeticNs3170 (baseBound B blockSize) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold baseBound
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem core_arithmetic_le_lem_398 (B blockSize : ℕ → ℕ) (k : ℕ) :
    (B (blockSize k) + 1) * (blockSize k + 1) ≤ baseBound B blockSize k := by
  unfold baseBound
  exact (Finset.single_le_sum (f := fun j => (B (blockSize j) + 1) * (blockSize j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end CoreArithmeticNs2410

open CoreArithmeticNs2410 in
theorem core_arithmetic_le_lem_3196 : CoreArithmeticNs2410 := by
  intro B blockSize hB hO
  refine ⟨core_arithmetic_le_lem_2838 B blockSize, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
  have hk : k * k ≤ blockSize k := by simpa [sq] using hO.1 k
  have h_le_hyp_916 : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := core_arithmetic_le_lem_398 B blockSize k
  have matrix_eq_zero_lem_168 : B (blockSize k) ≤ baseBound B blockSize k := le_trans (by nlinarith) hT
  have hQ : (B (blockSize k) + 1) * blockSize k ≤ baseBound B blockSize k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact core_arithmetic_prop_lem_3714 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 (hC.mono matrix_eq_zero_lem_168 le_rfl)) le_rfl hQ

end Arithmetic2.V.EffectiveForm
