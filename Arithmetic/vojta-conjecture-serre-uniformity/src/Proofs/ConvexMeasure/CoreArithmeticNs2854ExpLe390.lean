import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (schemes_curves_eq_lem_2)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

namespace ConvexMeasureNs428

private theorem exp_le_lem_390 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem exp_abs_eq_zero_lem_2 (z₁ : ℝ) :
    (expDef_50 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [expDef_50, ncard_eq_lem_20 (Set.finite_Icc _ _)]
  have e :
      Set.Icc (-⌊Real.exp z₁⌋) ⌊Real.exp z₁⌋ ∩ {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and, not_lt]
    rintro ⟨h1, h2⟩
    have h3 : |v| ≤ ⌊Real.exp z₁⌋ := abs_le.2 ⟨h1, h2⟩
    have h4 : ((|v| : ℤ) : ℝ) ≤ (⌊Real.exp z₁⌋ : ℝ) := by exact_mod_cast h3
    rw [Int.cast_abs] at h4
    exact h4.trans (Int.floor_le _)
  rw [e, Set.ncard_empty, Nat.cast_zero, zero_div]

private theorem abs_le_lem_150 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have abelianHeightsDef_526 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have submodule_mem_lem_106 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast abelianHeightsDef_526
  have h_eq_hyp_404 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg submodule_mem_lem_106]; linarith

theorem log_exp_le_lem_104 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    absMeasurableDef (((expDef_50 z₁).prod (expDef_50 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (expDef_50 z) ≤
      8 * Real.exp (-x) := by
  set p := expDef_50 (z - Real.log u)
  set q := expDef_50 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_mem_hyp_98 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := exp_le_lem_536 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_coeff_eq_hyp_48
  set matrix_linear_exists_lem_470 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set IsCoreArithmeticLtPred24 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = IsCoreArithmeticLtPred24 ∘ matrix_linear_exists_lem_470 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_coeff_eq_hyp_48]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)).map IsCoreArithmeticLtPred24 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_mem_hyp_98]
    exact Real.exp_le_exp.2 (by linarith)
  have val_fld_2826 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_le_lem_390 h₂
  have val_fld_1674 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_mem_hyp_98]
    exact exp_le_lem_390 h₁
  have val_fld_2138 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans val_fld_2826
  have matrix_linear_eq_lem_5150 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_mem_hyp_98]
  have hA : absMeasurableDef ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := convex_measure_le_lem_4314 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v core_arithmetic_eq_lem_15176 => ?_
    · rw [hq, exp_abs_eq_zero_lem_2, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at core_arithmetic_eq_lem_15176
      refine (exp_abs_le_lem_48 _ _).trans ?_
      rw [matrix_linear_eq_lem_5150, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := abs_le_lem_150 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_eq_hyp_7902 : (p.prod q).map matrix_linear_exists_lem_470 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      absMeasurableDef ((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_eq_hyp_7902]
    exact (discr_measurable_le_lem _ _ matrix_linear_exists_lem_470).trans hA
  have := convex_measure_eq_lem_3416 z hu1
  have hC : absMeasurableDef (p.prod (q.map fun y => y % (u : ℤ))) (IsLogLePred2 z u) ≤ 2 * Real.exp (-x) := by
    refine (convex_measure_le_lem_218 _ _ _ _).trans ?_
    rw [abs_eq_zero_lem_432, zero_add]
    refine (exp_le_lem_552 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : absMeasurableDef ((IsLogLePred2 z u).map IsCoreArithmeticLtPred24) (expDef_50 z) ≤ 2 * Real.exp (-x) := by
    refine (exp_le_lem_642 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (discr_measurable_le_lem _ _ IsCoreArithmeticLtPred24).trans ((convex_measure_le_lem_2026 _ _ _).trans (add_le_add hB hC))
  have := convex_measure_le_lem_2026 (((p.prod q).map (matrix_linear_exists_lem_470 ∘ sh)).map IsCoreArithmeticLtPred24) ((IsLogLePred2 z u).map IsCoreArithmeticLtPred24) (expDef_50 z)
  linarith

theorem log_eq_lem_112 {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((expDef_50 (z₁ α)).prod (expDef_50 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => expDef_50 (z₁ α)).prod
        (Measure.pi fun α => expDef_50 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_4532]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => expDef_50 (z₁ α))
    (fun α => expDef_50 (z α - Real.log u))).map_eq
  have matrix_linear_eq_lem_9940 := Measure.pi_map_pi (μ := fun α => (expDef_50 (z₁ α)).prod (expDef_50 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← matrix_linear_eq_lem_9940]
  rfl

end ConvexMeasureNs428

open ConvexMeasureNs428 in
theorem convex_measure_eq_lem_1204 : IsCoreArithmeticEqPred1944 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) := by
    unfold schemes_curves_eq_lem_2
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).mvpoly_poly_eq_lem_28 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_step_hyp_28838 : schemes_curves_eq_lem_2 (matrix_linear_exists_lem_20 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (schemes_curves_eq_lem_2 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold schemes_curves_eq_lem_2
    rw [Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem hc.1)]
    rfl
  have h0 := (discr_measurable_le_lem _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (sum_le_lem_1118 _ (fun α => expDef_50 (z α))).trans
    (Finset.sum_le_sum fun α _ => log_exp_le_lem_104 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← log_eq_lem_112] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_step_hyp_28838]
  have h2 := convex_measure_le_lem_2026 ((schemes_curves_eq_lem_2 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => expDef_50 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => expDef_50 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
