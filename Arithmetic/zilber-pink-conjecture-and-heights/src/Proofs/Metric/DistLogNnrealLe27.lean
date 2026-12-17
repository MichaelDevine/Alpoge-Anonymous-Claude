module
public import Proofs.Prime.PrimeLogNnrealEq2
public import Proofs.Measure.MeasureEventuallyFilter25

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem dist_le_lem_247 (w : AuxNs1686) (ω : AuxNs26) {k : ℕ} (E : aux_sym_279.AuxNs3693 w.A k) (Q : ℕ) {M : ℝ}
    (h_step_4686 : w.d.aux_sym_4591 2000 E ((Q : ℤ), 1) ≤ M)
    (h_step_54861 : ∀ v : Fin k, w.d.aux_sym_4591 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.AuxNs6603 (((k : ℝ) + 1) * (4 * ((E.aux_sym_5734 : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 P E' →
        dist (w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((Q : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).aux_sym_347 (((-((v : ℕ) : ℤ) : ℤ) : aux_sym_7243 P), ((1 : ℤ) : aux_sym_7243 P))) ≤ 1 := by
  classical
  have h_step_10213 : (0 : ℝ) ≤ (E.aux_sym_5734 : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.aux_sym_5734 : ℝ) + 1)) with h_step_23840
  have h_step_30515 : 0 < K := by rw [h_step_23840]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.aux_sym_4591 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact h_step_4686
    | some v => exact h_step_54861 v
  have key : ∀ o : Option (Fin k), ω.AuxNs6603 (4 * ((E.aux_sym_5734 : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : aux_sym_10033.AuxStruct29 (w.A.res P).M k, E.AuxNs3959 P E' →
        dist (w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 (pt o))))
          ((E'.h (w.A.res P).mass).aux_sym_347 (((pt o).1 : aux_sym_7243 P), ((pt o).2 : aux_sym_7243 P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, h_step_45179, h_step_40360, hdist⟩ := w.aux_sym_8186.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (h_step_40360 ω.S).trans (hM o)
    have hm := AuxNs26.lt_of_log_sum_lem ω err h_step_45179 h_step_30515 hB
    refine AuxNs26.AuxNs6603.mono ω hm (le_of_eq ?_) ?_
    · rw [h_step_23840]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.fld_258
      have h4 : (4 * ((E.aux_sym_5734 : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' h_step_42058
      have h2 := hdist P E' h_step_42058
      have hlt : 4 * (E.aux_sym_5734 : ℝ) * err P < 1 := by
        have h1 : 4 * (E.aux_sym_5734 : ℝ) * err P ≤ 4 * (E.aux_sym_5734 : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.aux_sym_5734 : ℝ) * K < 1 := by
          rw [h_step_23840]
          have hpos : (0 : ℝ) < 4 * ((E.aux_sym_5734 : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.auxDef_6224 P ((E.h w.A.mass).aux_sym_347 (aux_sym_154 (pt o))))
        (y := (E'.h (w.A.res P).mass).aux_sym_347 (((pt o).1 : aux_sym_7243 P), ((pt o).2 : aux_sym_7243 P)))
      nlinarith
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.aux_sym_5734 : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine AuxNs26.AuxNs6603.mono ω aux_sym_3246 (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' h_step_42058
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' h_step_42058
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' h_step_42058

end aux_sym_9833
