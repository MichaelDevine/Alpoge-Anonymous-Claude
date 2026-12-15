import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace CombinatoricsGraphNs68

variable {L K : Type} [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K]

theorem matrixDef_10 (hC : LinearRecurrenceNs64) : Nonempty (Frame L K) := by
  obtain ⟨x, hx, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := L) (F := K)
  obtain ⟨D, hD⟩ := hC.val_fld_2444 L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem convex_measure_eq_lem_4808 (h_step_hyp_19088 : ConvexMeasureNs1594) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place L K) (hP : arithmeticAction ψ P = P) (n : ℕ) :
    arithmeticAction (ψ ^ n) P = P ∧ IsAbsExistsPred256 (ψ ^ n) P = IsAbsExistsPred256 ψ P ^ n := by
  obtain ⟨h1, -, hm⟩ := h_step_hyp_19088 L K X
  have hfix : ∀ n : ℕ, arithmeticAction (ψ ^ n) P = P := fun n => by
    rw [((hm ψ ψ).2.2.1 n).1]; exact Function.iterate_fixed hP n
  refine ⟨hfix n, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (h1 P).2
  | succ n ih =>
    rw [pow_succ', ((hm ψ (ψ ^ n)).2.2.2.2.2.2 P hP).2.2 (hfix n), ih, pow_succ']

theorem schemes_curves_eq_of_matrix_lem (hC : LinearRecurrenceNs64) (h_step_hyp_19088 : ConvexMeasureNs1594) (X : Frame L K) (ψ : K ≃ₐ[L] K) (P : Place L K)
    (hfin : IsOfFinOrder ψ) (hP : arithmeticAction ψ P = P) (hr : IsAbsExistsPred256 ψ P = 1) : ψ = 1 := by
  have := MatrixLinearNs232.val_fld_5046 (k := L) (F := K)
  obtain ⟨-, -, hm⟩ := h_step_hyp_19088 L K X
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨f, hf⟩ : ∃ f, ψ f ≠ f := not_forall.1 fun h => coeff_ne_zero_of_val_lem (AlgEquiv.ext h)
  have h0 : ψ f - f ≠ 0 := sub_ne_zero.2 hf
  have hm0 : 0 < orderOf ψ := hfin.orderOf_pos
  have hsum : ∑ i ∈ range (orderOf ψ), (ψ ^ i) (ψ f - f) = 0 := by
    have h1 : ∀ i, (ψ ^ i) (ψ f - f) = (ψ ^ (i + 1)) f - (ψ ^ i) f := fun i => by
      rw [map_sub, pow_succ, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_range_sub (fun i => (ψ ^ i) f),
      pow_orderOf_eq_one, pow_zero, AlgEquiv.one_apply, sub_self]
  have hu : ∀ i, P.suppSumProdDef 1 ((ψ ^ i) (ψ f - f) / (ψ f - f) - 1) := by
    intro i
    obtain ⟨hfx, hri⟩ := convex_measure_eq_lem_4808 h_step_hyp_19088 X ψ P hP i
    obtain ⟨ho, core_arithmetic_eq_lem_15176⟩ := ((hm (ψ ^ i) 1).2.2.2.2.2.2 P hfx).1 _ h0
    rw [hri, hr, one_pow, one_zpow] at core_arithmetic_eq_lem_15176
    have hg : P.suppSumProdDef 0 ((ψ ^ i) (ψ f - f) / (ψ f - f)) := Or.inr ho.symm.le
    have h2 := P.matrix_linear_prop_lem_254 hC.val_fld_4816 hg
    rwa [core_arithmetic_eq_lem_15176, map_one] at h2
  have IsSumExistsPred28 := P.sum_mem_lem_1008 hC.artinGaloisDef_482 (range (orderOf ψ)) 1 _ fun i _ => hu i
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum, zero_div, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, zero_sub] at IsSumExistsPred28
  have h5 : (-(orderOf ψ : L)) = 0 :=
    P.abs_eq_zero_lem_240 hC.val_fld_270 (by rw [map_neg, map_natCast]; exact IsSumExistsPred28)
  have core_arithmetic_eq_lem_23628 : (orderOf ψ : L) = 0 := neg_eq_zero.1 h5
  exact hm0.ne' (by exact_mod_cast core_arithmetic_eq_lem_23628)

end CombinatoricsGraphNs68

theorem combinatorics_graph_eq_lem_1466 : IsMatrixLinearEqPred650 := by
  intro hC h_step_hyp_19088 L K _ _ _ _ φ P hfin hP
  obtain ⟨X⟩ := CombinatoricsGraphNs68.matrixDef_10 (L := L) (K := K) hC
  refine ⟨?_, fun l hl => ?_⟩
  · rw [← (CombinatoricsGraphNs68.convex_measure_eq_lem_4808 h_step_hyp_19088 X φ P hP _).2, pow_orderOf_eq_one]
    exact ((h_step_hyp_19088 L K X).1 P).2
  · rw [← (CombinatoricsGraphNs68.convex_measure_eq_lem_4808 h_step_hyp_19088 X φ P hP l).2] at hl
    exact orderOf_dvd_of_pow_eq_one
      (CombinatoricsGraphNs68.schemes_curves_eq_of_matrix_lem hC h_step_hyp_19088 X (φ ^ l) P hfin.pow (CombinatoricsGraphNs68.convex_measure_eq_lem_4808 h_step_hyp_19088 X φ P hP l).1 hl)

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
