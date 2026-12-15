module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ}

theorem convex_measure_eq_lem_2066 (u : ℤ) (b : Box Q) (z : Box N) (α : σ) (hα : ¬ e.IsSchemesCurvesEqPred360 α) :
    zmodDef_80 e u b z α = b α := by
  unfold zmodDef_80
  rw [CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 e u _ α hα, CombinatoricsGraphPairNs.core_arithmetic_eq_lem_1172 e u _ α hα]
  simp only [IsZmodZmodEqPred20, add_sub_cancel_right]

theorem zmod_eq_of_abs_lem [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ) (b : Box Q) (z : Box N) (π : Pl)
    (hu : |u| * (N (e.lo π) : ℤ) ≤ N (e.up π)) (h_ne_zero_hyp_118 : N (e.lo π) ≤ Q (e.lo π)) :
    zmodDef_80 e u b z (e.up π) = b (e.up π) + ((u * ((b (e.lo π)).val : ℤ) : ℤ) : ZMod (Q (e.up π))) +
      (((if IsConvexMeasureLePred126 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
      (((if IsConvexMeasureLePred116 e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) := by
  have h_le_hyp_5138 : (0 : ℤ) ≤ (z (e.lo π)).val := Nat.cast_nonneg _
  have h_log_height_finrank_le_hyp : ((z (e.lo π)).val : ℤ) < N (e.lo π) := by exact_mod_cast ZMod.val_lt _
  have h_step_hyp_7662 : (0 : ℤ) ≤ (z (e.up π)).val := Nat.cast_nonneg _
  have hzu : ((z (e.up π)).val : ℤ) < N (e.up π) := by exact_mod_cast ZMod.val_lt _
  have h_le_hyp_1950 : (0 : ℤ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hC : ((IsZmodZmodEqPred20 b z (e.lo π)).val : ℤ) = (b (e.lo π)).val + (z (e.lo π)).val -
      (if IsConvexMeasureLePred116 e b z π then (Q (e.lo π) : ℤ) else 0) := by
    have h_zmod_lt_hyp : (z (e.lo π)).val < Q (e.lo π) := lt_of_lt_of_le (ZMod.val_lt _) h_ne_zero_hyp_118
    have hbl : (b (e.lo π)).val < Q (e.lo π) := ZMod.val_lt _
    have core_arithmetic_eq_lem_15176 : (IsZmodZmodEqPred20 b z (e.lo π)).val = ((b (e.lo π)).val + (z (e.lo π)).val) % Q (e.lo π) := by
      simp only [IsZmodZmodEqPred20]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_zmod_lt_hyp]
    rw [core_arithmetic_eq_lem_15176]
    unfold IsConvexMeasureLePred116
    by_cases h : Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val - Q (e.lo π) < Q (e.lo π) := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h2, if_pos (decide_eq_true h)]
      omega
    · have h2 : (b (e.lo π)).val + (z (e.lo π)).val < Q (e.lo π) := by omega
      rw [Nat.mod_eq_of_lt h2, if_neg (fun h' => h (of_decide_eq_true h'))]
      omega
  have habs : |u * ((z (e.lo π)).val : ℤ)| < N (e.up π) := by
    rw [abs_mul, abs_of_nonneg h_le_hyp_5138]
    rcases eq_or_ne u 0 with h0 | h0
    · subst h0; simpa using h_le_hyp_1950
    · have h1 : 1 ≤ |u| := Int.one_le_abs h0
      nlinarith [mul_nonneg (abs_nonneg u) (by linarith : (0 : ℤ) ≤ N (e.lo π) - 1 - (z (e.lo π)).val)]
  obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := abs_lt.mp habs
  have hW : ((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℤ) =
      (z (e.up π)).val + u * (z (e.lo π)).val - (if IsConvexMeasureLePred126 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) := by
    have hcast : z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) =
        ((((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π))) := by
      simp
    rw [hcast]
    unfold IsConvexMeasureLePred126
    obtain ⟨s, hs⟩ : ∃ s : ℤ, s = ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) := ⟨_, rfl⟩
    rw [← hs]
    rcases lt_or_ge s 0 with hneg | hnn
    · have hu0 : u < 0 := by
        by_contra hc
        push_neg at hc
        have := mul_nonneg hc h_le_hyp_5138
        linarith
      rw [if_pos (decide_eq_true (Or.inl hneg)), Int.sign_eq_neg_one_of_neg hu0]
      rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s + N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
        ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
    · rcases lt_or_ge s (N (e.up π)) with hlt | IsSumExistsPred28
      · rw [if_neg (fun h' => by
          rcases of_decide_eq_true h' with h'' | h''
          · linarith
          · linarith), ZMod.val_intCast, Int.emod_eq_of_lt hnn hlt, sub_zero]
      · have hu0 : 0 < u := by
          by_contra hc
          push_neg at hc
          have := mul_nonpos_of_nonpos_of_nonneg hc h_le_hyp_5138
          linarith
        rw [if_pos (decide_eq_true (Or.inr IsSumExistsPred28)), Int.sign_eq_one_of_pos hu0]
        rw [show ((s : ℤ) : ZMod (N (e.up π))) = ((s - N (e.up π) : ℤ) : ZMod (N (e.up π))) by simp,
          ZMod.val_intCast, Int.emod_eq_of_lt (by linarith) (by linarith)]
        ring
  have hW' : (((z (e.up π) + ((u * ((z (e.lo π)).val : ℤ) : ℤ) : ZMod (N (e.up π)))).val : ℕ) :
      ZMod (Q (e.up π))) = ((((z (e.up π)).val + u * (z (e.lo π)).val -
        (if IsConvexMeasureLePred126 e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ)) : ZMod (Q (e.up π))) := by
    rw [← hW, Int.cast_natCast]
  unfold zmodDef_80
  rw [CombinatoricsGraphPairNs.zmod_eq_lem_522 e u _ π, CombinatoricsGraphPairNs.zmod_eq_lem_522 e u _ π, hC, hW']
  simp only [IsZmodZmodEqPred20]
  by_cases hcb : IsConvexMeasureLePred116 e b z π = true <;> by_cases hwb : IsConvexMeasureLePred126 e u z π = true <;>
    simp only [hcb, hwb, if_true, if_false, ↓reduceIte] <;> push_cast <;> ring

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
