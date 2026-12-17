module

public import Proofs.Measure.MeasurableMeasureIntegral99

@[expose] public section

noncomputable section

open scoped BigOperators

namespace aux_sym_10207.AuxNs6807

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]


private theorem measurable_lem_113 {η' : ℝ} {f : ℝ → ℝ} (hf : auxDef_6286 η' f) : Measurable f := by
  have e : f = (fun k : ℤ => f (η' * k)) ∘ (fun u : ℝ => ⌊u / η'⌋) := funext hf
  rw [e]
  exact (measurable_of_countable _).comp ((Int.floor_mono.measurable).comp (measurable_id.div_const η'))

private theorem measure_exp_of_measurable_lem_4 {a b : ℝ → ℝ} {B : ℝ} (U : ℝ) (ha : Measurable a)
    (hb : Measurable b) (hab : ∀ u, |a u| ≤ B) (h_step_51704 : ∀ u, |b u| ≤ B) :
    IntervalIntegrable (fun u => a u * b u * Real.exp (-u)) MeasureTheory.volume 0 U := by
  have he : IntervalIntegrable (fun u => Real.exp (-u)) MeasureTheory.volume 0 U :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable _ _
  rw [intervalIntegrable_iff] at he ⊢
  refine MeasureTheory.Integrable.bdd_mul (c := B * B) he (ha.mul hb).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hab 0)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hab u) (h_step_51704 u) (abs_nonneg _) hB

theorem aux_lem_17289 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) {η' B : ℝ} (hη : 0 < η') (f f' g g' : G → ℝ → ℝ)
    (hf : ∀ τ, auxDef_6286 η' (f τ)) (hf' : ∀ τ, auxDef_6286 η' (f' τ)) (hg : ∀ τ, auxDef_6286 η' (g τ))
    (hg' : ∀ τ, auxDef_6286 η' (g' τ)) (hfb : ∀ τ u, |f τ u| ≤ B) (h_step_44789 : ∀ τ u, |f' τ u| ≤ B)
    (hgb : ∀ τ u, |g τ u| ≤ B) (h_step_47411 : ∀ τ u, |g' τ u| ≤ B) :
    integralPrimeExpDef_2 sh K₀ Z U (f + f') (g + g') =
      integralPrimeExpDef_2 sh K₀ Z U f g + integralPrimeExpDef_2 sh K₀ Z U f g' + integralPrimeExpDef_2 sh K₀ Z U f' g +
        integralPrimeExpDef_2 sh K₀ Z U f' g' := by
  have key : ∀ (p j : ℕ) (c τ : G),
      ∫ u in (0 : ℝ)..U, (f + f') τ (u - j * Real.log p) * (g + g') (c ^ j * τ) u * Real.exp (-u) =
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)) +
        (∫ u in (0 : ℝ)..U, f' τ (u - j * Real.log p) * g' (c ^ j * τ) u * Real.exp (-u)) := by
    intro p j c τ
    have aux_sym_2417 : Measurable (fun u => f τ (u - (j : ℝ) * Real.log p)) := (measurable_lem_113 (hf τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have mf' : Measurable (fun u => f' τ (u - (j : ℝ) * Real.log p)) := (measurable_lem_113 (hf' τ)).comp (measurable_id.sub_const ((j : ℝ) * Real.log p))
    have aux_sym_9945 := measurable_lem_113 (hg (c ^ j * τ))
    have aux_sym_3031 := measurable_lem_113 (hg' (c ^ j * τ))
    have aux_sym_7635 := measure_exp_of_measurable_lem_4 U aux_sym_2417 aux_sym_9945 (fun u => hfb τ _) (hgb _)
    have aux_sym_4725 := measure_exp_of_measurable_lem_4 U aux_sym_2417 aux_sym_3031 (fun u => hfb τ _) (h_step_47411 _)
    have aux_sym_5959 := measure_exp_of_measurable_lem_4 U mf' aux_sym_9945 (fun u => h_step_44789 τ _) (hgb _)
    have aux_sym_6145 := measure_exp_of_measurable_lem_4 U mf' aux_sym_3031 (fun u => h_step_44789 τ _) (h_step_47411 _)
    rw [← intervalIntegral.integral_add aux_sym_7635 aux_sym_4725, ← intervalIntegral.integral_add (aux_sym_7635.add aux_sym_4725) aux_sym_5959,
      ← intervalIntegral.integral_add ((aux_sym_7635.add aux_sym_4725).add aux_sym_5959) aux_sym_6145]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  unfold integralPrimeExpDef_2
  simp_rw [key]
  simp only [mul_add, Finset.sum_add_distrib]

end aux_sym_10207.AuxNs6807
