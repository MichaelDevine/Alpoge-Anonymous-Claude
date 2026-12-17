import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (aux_decl_3)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs1497

private theorem exp_le_lem_206 {a b x : ℝ} (h : a + x ≤ b) :
    Real.exp a / Real.exp b ≤ Real.exp (-x) := by
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

private theorem exp_eq_zero_lem_8 (z₁ : ℝ) :
    (aux_decl_805 z₁).real {v : ℤ | Real.exp z₁ < |(v : ℝ)|} = 0 := by
  rw [aux_decl_805, aux_eq_lem_7170 (Set.finite_Icc _ _)]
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

private theorem aux_le_lem_646 (v : ℤ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + u := by
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have e := Int.mul_ediv_add_emod v u
  have aux_sym_6612 := Int.emod_nonneg v hu'.ne'
  have r1 := Int.emod_lt_of_pos v hu'
  have e' : (u : ℝ) * ((v / (u : ℤ) : ℤ) : ℝ) = v - ((v % (u : ℤ) : ℤ) : ℝ) := by
    have : ((u : ℤ) * (v / (u : ℤ)) : ℤ) = v - v % (u : ℤ) := by omega
    exact_mod_cast this
  have aux_sym_2837 : (0 : ℝ) ≤ ((v % (u : ℤ) : ℤ) : ℝ) := by exact_mod_cast aux_sym_6612
  have h_step_2610 : ((v % (u : ℤ) : ℤ) : ℝ) < u := by exact_mod_cast r1
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), e']
  calc |(v : ℝ) - ((v % (u : ℤ) : ℤ) : ℝ)| ≤ |(v : ℝ)| + |((v % (u : ℤ) : ℤ) : ℝ)| := abs_sub _ _
    _ ≤ |(v : ℝ)| + u := by rw [abs_of_nonneg aux_sym_2837]; linarith

theorem exp_log_le_lem_69 (z z₁ x : ℝ) {u : ℕ} (hu : 0 < u) (hx : 0 ≤ x) (h₁ : Real.log u + x ≤ z₁)
    (h₂ : z₁ + x ≤ z) :
    aux_sym_5955 (((aux_decl_805 z₁).prod (aux_decl_805 (z - Real.log u))).map fun c => c.1 + (u : ℤ) * c.2) (aux_decl_805 z) ≤
      8 * Real.exp (-x) := by
  set p := aux_decl_805 (z - Real.log u)
  set q := aux_decl_805 z₁ with hq
  have hu1 : 1 ≤ u := hu
  have h_step_1129 : (0 : ℝ) < u := by exact_mod_cast hu
  have hres := aux_lem_26072 (u := u) (by exact_mod_cast hu1)
  set sh : ℤ × ℤ → ℤ × ℤ := fun c => (c.1 + c.2 / (u : ℤ), c.2) with h_step_45126
  set aux_sym_3555 : ℤ × ℤ → ℤ × ℤ := fun c => (c.1, c.2 % (u : ℤ)) with hrd
  set aux_sym_3044 : ℤ × ℤ → ℤ := fun c => (u : ℤ) * c.1 + c.2 with hcb
  have hcomp : ((fun c : ℤ × ℤ => c.1 + (u : ℤ) * c.2) ∘ Prod.swap) = aux_sym_3044 ∘ aux_sym_3555 ∘ sh := by
    funext c
    simp only [Function.comp, Prod.fst_swap, Prod.snd_swap, hcb, hrd, h_step_45126]
    have := Int.mul_ediv_add_emod c.2 u
    linear_combination (-1 : ℤ) * this
  have hswap :
      (q.prod p).map (fun c => c.1 + (u : ℤ) * c.2) = ((p.prod q).map (aux_sym_3555 ∘ sh)).map aux_sym_3044 := by
    rw [← Measure.prod_swap, Measure.map_map Measurable.of_discrete measurable_swap, hcomp,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hu_le : (u : ℝ) ≤ Real.exp z₁ := by
    rw [← Real.exp_log h_step_1129]
    exact Real.exp_le_exp.2 (by linarith)
  have aux_sym_4735 : Real.exp z₁ / Real.exp z ≤ Real.exp (-x) := exp_le_lem_206 h₂
  have aux_sym_2947 : (u : ℝ) / Real.exp z₁ ≤ Real.exp (-x) := by
    rw [← Real.exp_log h_step_1129]
    exact exp_le_lem_206 h₁
  have aux_sym_3652 : (u : ℝ) / Real.exp z ≤ Real.exp (-x) :=
    (div_le_div_of_nonneg_right hu_le (Real.exp_pos z).le).trans aux_sym_4735
  have aux_sym_4200 : Real.exp (z - Real.log u) = Real.exp z / u := by
    rw [Real.exp_sub, Real.exp_log h_step_1129]
  have hA : aux_sym_5955 ((p.prod q).map sh) (p.prod q) ≤ 4 * Real.exp (-x) := by
    have h := prod_le_of_measure_lem_5 p p q (fun v y => y + v / (u : ℤ)) {v : ℤ | Real.exp z₁ < |(v : ℝ)|}
      (ε := 4 * Real.exp (-x)) (by positivity) fun v aux_sym_6589 => ?_
    · rw [hq, exp_eq_zero_lem_8, add_zero] at h
      exact h
    · simp only [Set.mem_ofPred_eq, not_lt] at aux_sym_6589
      refine (exp_le_lem_349 _ _).trans ?_
      rw [aux_sym_4200, div_div_eq_mul_div, mul_assoc, mul_comm (|_|) (u : ℝ)]
      have hm := aux_le_lem_646 v hu
      calc 2 * ((u : ℝ) * |((v / (u : ℤ) : ℤ) : ℝ)|) / Real.exp z ≤
            2 * (Real.exp z₁ + Real.exp z₁) / Real.exp z := by
            gcongr
            linarith
        _ = 4 * (Real.exp z₁ / Real.exp z) := by ring
        _ ≤ 4 * Real.exp (-x) := by gcongr
  have h_step_45500 : (p.prod q).map aux_sym_3555 = p.prod (q.map fun y => y % (u : ℤ)) := by
    have e := Measure.map_prod_map p q measurable_id
      (Measurable.of_discrete (f := fun y : ℤ => y % (u : ℤ)))
    rw [Measure.map_id] at e
    rw [e]
    rfl
  have hB :
      aux_sym_5955 ((p.prod q).map (aux_sym_3555 ∘ sh)) (p.prod (q.map fun y => y % (u : ℤ))) ≤ 4 * Real.exp (-x) := by
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ← h_step_45500]
    exact (aux_le_lem_1140 _ _ aux_sym_3555).trans hA
  have := aux_lem_15130 z hu1
  have hC : aux_sym_5955 (p.prod (q.map fun y => y % (u : ℤ))) (measureLogProdDef z u) ≤ 2 * Real.exp (-x) := by
    refine (prod_le_of_measure_lem _ _ _ _).trans ?_
    rw [eq_zero_of_measure_lem_2, zero_add]
    refine (exp_le_lem_286 z₁ hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  have hD : aux_sym_5955 ((measureLogProdDef z u).map aux_sym_3044) (aux_decl_805 z) ≤ 2 * Real.exp (-x) := by
    refine (exp_le_lem_335 z hu1).trans ?_
    rw [mul_div_assoc]
    gcongr
  rw [hswap]
  have hBC := (aux_le_lem_1140 _ _ aux_sym_3044).trans ((aux_le_lem_5041 _ _ _).trans (add_le_add hB hC))
  have := aux_le_lem_5041 (((p.prod q).map (aux_sym_3555 ∘ sh)).map aux_sym_3044) ((measureLogProdDef z u).map aux_sym_3044) (aux_decl_805 z)
  linarith

theorem measure_log_lem {𝒜 : Type} [Fintype 𝒜] (z z₁ : 𝒜 → ℝ) (u : ℕ) :
    (Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
        (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) =
      Measure.pi fun α => ((aux_decl_805 (z₁ α)).prod (aux_decl_805 (z α - Real.log u))).map
        fun c => c.1 + (u : ℤ) * c.2 := by
  have e1 : (Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)) =
      ((Measure.pi fun α => aux_decl_805 (z₁ α)).prod
        (Measure.pi fun α => aux_decl_805 (z α - Real.log u))).map fun c => Sum.elim c.1 c.2 := by
    rw [AuxNs4295.measure_prod_eq_lem_3]
    congr 1
    funext i
    cases i <;> rfl
  have e2 := (measurePreserving_arrowProdEquivProdArrow ℤ ℤ 𝒜 (fun α => aux_decl_805 (z₁ α))
    (fun α => aux_decl_805 (z α - Real.log u))).map_eq
  have aux_sym_7858 := Measure.pi_map_pi (μ := fun α => (aux_decl_805 (z₁ α)).prod (aux_decl_805 (z α - Real.log u)))
    (f := fun _ (c : ℤ × ℤ) => c.1 + (u : ℤ) * c.2) fun _ => Measurable.of_discrete.aemeasurable
  rw [e1, ← e2, Measure.map_map Measurable.of_discrete (MeasurableEquiv.measurable _),
    Measure.map_map Measurable.of_discrete
      (Measurable.of_discrete.comp (MeasurableEquiv.measurable _)), ← aux_sym_7858]
  rfl

end AuxNs1497

open AuxNs1497 in
theorem aux_lem_5059 : auxDef_9206 := by
  intro 𝒜 _ _ Z z z₁ u x hu hx hc hz
  have : IsProbabilityMeasure (aux_decl_3 Z) := by
    unfold aux_decl_3
    infer_instance
  refine ⟨fun α => ((hc.1 (.inl α)).aux_sym_352 (hc.1 (.inr α))).comp fun c => c.1 + (u : ℤ) * c.2, ?_⟩
  have h_step_25479 : aux_decl_3 (aux_sym_387 (fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) Z) =
      (aux_decl_3 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α) := by
    unfold aux_decl_3
    rw [Measure.map_map Measurable.of_discrete (measurable_lem_114 hc.1)]
    rfl
  have h0 := (aux_le_lem_1140 _ _ fun (v : 𝒜 ⊕ 𝒜 → ℤ) α => v (.inl α) + (u : ℤ) * v (.inr α)).trans hc.2
  have h1 := (measure_sum_le_lem_4 _ (fun α => aux_decl_805 (z α))).trans
    (Finset.sum_le_sum fun α _ => exp_log_le_lem_69 (z α) (z₁ α) x hu hx (hz α).1 (hz α).2)
  rw [← measure_log_lem] at h1
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  rw [h_step_25479]
  have h2 := aux_le_lem_5041 ((aux_decl_3 Z).map fun v α => v (.inl α) + (u : ℤ) * v (.inr α))
    ((Measure.pi fun i => aux_decl_805 (Sum.elim z₁ (fun α => z α - Real.log u) i)).map
      fun v α => v (.inl α) + (u : ℤ) * v (.inr α)) (Measure.pi fun α => aux_decl_805 (z α))
  have h3 : (0 : ℝ) ≤ Fintype.card 𝒜 * Real.exp (-x) := by positivity
  nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs4887
