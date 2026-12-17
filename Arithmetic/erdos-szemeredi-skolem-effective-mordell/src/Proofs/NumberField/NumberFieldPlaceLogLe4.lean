module
public import Proofs.NumberField.NumberFieldFinrankLinIndep3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K] [NumberField K]

theorem aux_le_lem_5393 {n : ℕ} (x : Fin n → K) (i₀ : Fin n) (h1 : x i₀ = 1) : 1 ≤ auxDef_2074 x := by
  unfold auxDef_2074
  have hI : ∀ w : InfinitePlace K, 1 ≤ placeISupDef_2 w x := fun w => by
    unfold placeISupDef_2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) i₀ (by rw [h1, map_one])
  have hF : ∀ v : FinitePlace K, 1 ≤ placeISupDef v x := fun v => by
    unfold placeISupDef
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) i₀ (by rw [h1, map_one])
  exact one_le_mul_of_one_le_of_one_le
    (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (hI w)) (one_le_finprod hF)

theorem aux_le_lem_3861 {n : ℕ} (α : Fin n → K) : 0 ≤ aux_sym_9179 α := by
  unfold aux_sym_9179 aux_decl_372
  exact div_nonneg (Real.log_nonneg (aux_le_lem_5393 _ 0 (by simp))) (Nat.cast_nonneg _)

theorem log_le_lem_384 : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero (K := K))
  rw [← Int.cast_abs]
  exact_mod_cast h

theorem aux_le_lem_4794 {n : ℕ} (x : Fin n → ℤ) (hx : x ≠ 0) : 1 ≤ aux_sym_7327 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by
    have h : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    rw [← Int.cast_abs]
    exact_mod_cast h
  unfold aux_sym_7327
  exact le_ciSup_of_le (Finite.bddAbove_range fun i => |(x i : ℝ)|) i h1

theorem aux_lem_30803 : numberFieldDef_204 :=
  ⟨fun F _ _ _ α => ⟨aux_le_lem_3861 α, by
      unfold logDef_125
      linarith [log_le_lem_384 (K := F)]⟩,
    fun _ x hx => aux_le_lem_4794 x hx⟩

end aux_sym_5167.AuxNs191.AuxNs380
