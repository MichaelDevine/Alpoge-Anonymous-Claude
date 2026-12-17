module

public import Proofs.Measure.MeasureIntermediateFieldNumberField3

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory MvPolynomial

private lemma measurable_complex_eq_zero_of_mvpoly_lem {g : ℕ} (P : MvPolynomial (Fin g) ℂ) :
    MeasurableSet {z : Fin g → ℂ | eval z P = 0} :=
  (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet

private lemma measure_complex_eq_zero_lem {p : Polynomial ℂ} (hp : p ≠ 0) :
    volume {y : ℂ | p.eval y = 0} = 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).measure_zero _

private lemma complex_eq_lem_456 {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).1
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 z).2 : Fin (n + 1) → ℂ) = z := by
  simp [MeasurableEquiv.piFinSuccAbove]

private lemma measure_complex_eq_zero_of_mvpoly_lem_3 {n : ℕ}
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ, Q ≠ 0 → volume {z : Fin n → ℂ | eval z Q = 0} = 0)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (hP : P ≠ 0) :
    volume {z : Fin (n + 1) → ℂ | eval z P = 0} = 0 := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0 with h_step_49467
  have he : MeasurePreserving e volume
      ((volume : Measure ℂ).prod (volume : Measure (Fin n → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  set Q := finSuccEquiv ℂ n P with h_step_15839
  have hQ : Q ≠ 0 := fun h => hP ((finSuccEquiv ℂ n).injective (h.trans (map_zero _).symm))
  have hlead : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  set S : Set (ℂ × (Fin n → ℂ)) := {p | (Q.map (eval p.2)).eval p.1 = 0} with h_step_25761
  have hpre : {z : Fin (n + 1) → ℂ | eval z P = 0} = e ⁻¹' S := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Q, ← eval_eq_eval_mv_eval', e,
      complex_eq_lem_456]
  have hS : MeasurableSet S :=
    e.measurableSet_preimage.mp (hpre ▸ measurable_complex_eq_zero_of_mvpoly_lem P)
  rw [hpre, he.measure_preimage_equiv, Measure.prod_apply_symm hS]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have hae : ∀ᵐ s ∂(volume : Measure (Fin n → ℂ)), eval s Q.leadingCoeff ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using ih _ hlead
  filter_upwards [hae] with s hs
  have hm : Q.map (eval s) ≠ 0 := by
    intro h
    apply hs
    have h' := congrArg (fun q => q.coeff Q.natDegree) h
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree] using h'
  exact measure_complex_eq_zero_lem hm

public theorem aux_lem_6035 : measureMvpolyComplexDef_2 := by
  intro g
  induction g with
  | zero =>
    intro P hP
    have hempty : {z : Fin 0 → ℂ | eval z P = 0} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hz
      apply hP
      apply MvPolynomial.funext
      intro x
      rw [Subsingleton.elim x z, hz, map_zero]
    rw [hempty, measure_empty]
  | succ n ih => exact measure_complex_eq_zero_of_mvpoly_lem_3 ih

end aux_sym_5167.aux_sym_6953
