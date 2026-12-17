module
public import Proofs.Measure.MeasureZmodNnreal9
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4588.MeasureZmodNs108

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

theorem card_le_of_log_finset_lem {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) (ch : Finset σ) (q aux_sym_9563 : σ → ℕ)
    [∀ α, NeZero (q α)] [∀ α, NeZero (aux_sym_9563 α)] {z : ℝ} (hz : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z)
    {m : ℕ} (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ) (h_step_45970 : ∀ α ∈ ch, aux_sym_9563 α = finsetProdDef_17 Q A α)
    (hL : ∑ j, Real.log (Q j) ≤ 2 * z) (C : aux_sym_1797 → AuxNs204 N ch q aux_sym_9563) (hC : AuxNs2909 C) :
    aux_sym_4249.aux_sym_1256.H C ≤ 3 * z * ((Fintype.card σ * N : ℕ) : ℝ) := by
  have h_step_12338 : ∀ k : {k : σ × Fin N // k.1 ∈ ch},
      Real.log (((q k.1.1 : ℕ) : ℝ) * ((aux_sym_9563 k.1.1 : ℕ) : ℝ)) ≤ 3 * z := by
    intro k
    have aux_sym_2439 : ((q k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    have aux_sym_6804 : ((aux_sym_9563 k.1.1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
    rw [Real.log_mul aux_sym_2439 aux_sym_6804]
    have h_step_33088 : Real.log ((aux_sym_9563 k.1.1 : ℕ) : ℝ) ≤ 2 * z := by
      rw [h_step_45970 _ k.2, finsetProdDef_17, Nat.cast_prod, Real.log_prod]
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) hL
        intro j _ _
        exact Real.log_nonneg (by exact_mod_cast (Q j).2.one_lt.le)
      · intro j _
        exact_mod_cast (Q j).2.ne_zero
    linarith [hq k.1.1]
  rw [aux_sym_4249.aux_sym_1256.AuxNs2909.H hC, Fintype.card_pi]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_prod, Nat.cast_mul]
  rw [Real.log_prod (fun k _ => mul_ne_zero (by exact_mod_cast NeZero.ne _) (by exact_mod_cast NeZero.ne _))]
  have hcard : (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) ≤ (Fintype.card σ : ℝ) * N := by
    exact_mod_cast (Fintype.card_subtype_le _).trans (le_of_eq (by rw [Fintype.card_prod, Fintype.card_fin]))
  calc ∑ k : {k : σ × Fin N // k.1 ∈ ch}, Real.log (((q k.1.1 : ℕ) : ℝ) * ((aux_sym_9563 k.1.1 : ℕ) : ℝ))
        ≤ ∑ _k : {k : σ × Fin N // k.1 ∈ ch}, 3 * z := Finset.sum_le_sum fun k _ => h_step_12338 k
    _ = (Fintype.card {k : σ × Fin N // k.1 ∈ ch} : ℝ) * (3 * z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card σ : ℝ) * N * (3 * z) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = 3 * z * ((Fintype.card σ : ℝ) * N) := by ring

end aux_sym_10207.AuxNs4588.MeasureZmodNs108
