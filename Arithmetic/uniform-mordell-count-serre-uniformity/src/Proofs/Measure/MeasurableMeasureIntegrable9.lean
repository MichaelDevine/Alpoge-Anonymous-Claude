module

public import Proofs.Measure.MeasurableMeasureFilterEq4
public import Proofs.Measure.MeasureIntegralFilterEq3
public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs4192
variable {L : Type*} [aux_sym_7861 L]

def aux_sym_10405 (x y : aux_sym_6440 L) : ℝ := ∫ p, p.1 * p.2 ∂aux_decl_825 x y

private theorem integrable_lem_87 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable one_le_two

private theorem aux_sym_75 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable_mul (aux_lem_1879 x y)

theorem integral_indicator_eq_lem (z x : aux_sym_6440 L) {U : Set ℝ} (hU : IsUpperSet U) :
    aux_sym_10405 z (aux_sym_294 (⨆ b ∈ U, x.step b)) = ∫ p, p.1 * U.indicator 1 p.2 ∂aux_decl_825 z x := by
  have law := aux_eq_lem_11156 _ _ aux_lem_14963 (indicator_lem_9 hU) z x
  rw [aux_eq_lem_174] at law
  have aux_sym_8596 : Measurable fun p : ℝ × ℝ => (id p.1, U.indicator (1 : ℝ → ℝ) p.2) :=
    measurable_fst.prodMk ((indicator_lem_9 hU).mono.measurable.comp measurable_snd)
  rw [aux_sym_10405, i_sup_eq_lem_4 x hU, law, integral_map aux_sym_8596.aemeasurable (by fun_prop)]
  rfl

theorem integral_le_lem_5 (z x : aux_sym_6440 L) (a : ℝ) :
    aux_sym_10405 z (aux_sym_294 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂aux_decl_825 z x := by
  rw [← i_sup_eq_lem_22, integral_indicator_eq_lem z x (isUpperSet_Ici a)]
  simp only [indicator_apply, mem_Ici, Pi.one_apply]

theorem integral_eq_lem_32 (z x : aux_sym_6440 L) : aux_sym_10405 z (aux_sym_294 ⊤) = ∫ p, p.1 ∂aux_decl_825 z x := by
  simpa [x.top] using integral_indicator_eq_lem z x isUpperSet_univ

theorem aux_eq_lem_15707 (z x : aux_sym_6440 L) : aux_sym_10405 z x = integralDef_6 (fun S => aux_sym_10405 z (aux_sym_294 S)) x := by
  simp only [integralDef_6, integral_le_lem_5, integral_eq_lem_32 z x]
  rw [integral_le_of_integrable_lem_5 (integrable_le_lem_5 measurable_snd measurable_fst (integrable_lem_87 z x) (aux_sym_75 z x)),
    integral_le_of_measurable_integrable_lem_2 measurable_snd measurable_fst (integrable_lem_87 z x) (aux_sym_75 z x), aux_sym_10405]

private theorem integral_le_lem_37 (z : aux_sym_6440 L) (S : L) (a : ℝ) :
    ((∫ p, (if 1 ≤ p.2 then 1 else 0) * (if a ≤ p.1 then 1 else 0) ∂aux_decl_825 z (aux_sym_294 S)) -
      if a ≤ 0 then ∫ p, (if 1 ≤ p.2 then 1 else 0) ∂aux_decl_825 z (aux_sym_294 S) else 0) =
    val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
  have one : (aux_sym_294 S).step 1 = S := aux_eq_lem_7326 S one_pos le_rfl
  congr 1
  · rw [← one, ← aux_eq_lem_1601, one, ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h : a ≤ p.1 <;> by_cases h' : 1 ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]
  · congr 1
    rw [← one, ← aux_eq_lem_8665 z, one, ← integral_indicator_one (MeasurableSet.univ.prod measurableSet_Ici)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    by_cases h' : 1 ≤ p.2 <;> simp [indicator, h']

theorem integrable_integral_le_lem_3 (z : aux_sym_6440 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      aux_sym_10405 z (aux_sym_294 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.2} := measurableSet_le measurable_const measurable_snd
  have aux_sym_8596 : Measurable fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0 :=
    Measurable.ite hs measurable_const measurable_const
  have int : Integrable (fun p : ℝ × ℝ => if 1 ≤ p.2 then (1 : ℝ) else 0) (aux_decl_825 z (aux_sym_294 S)) :=
    (integrable_const (1 : ℝ)).indicator hs
  have aux_sym_3811 : Integrable (fun p : ℝ × ℝ => (if 1 ≤ p.2 then (1 : ℝ) else 0) * p.1) (aux_decl_825 z (aux_sym_294 S)) :=
    ((integrable_lem_87 z (aux_sym_294 S)).indicator hs).congr (.of_forall fun p => by simp [indicator])
  simp only [← integral_le_lem_37]
  refine ⟨integrable_le_lem_5 measurable_fst aux_sym_8596 int aux_sym_3811, ?_⟩
  rw [integral_le_of_measurable_integrable_lem_2 measurable_fst aux_sym_8596 int aux_sym_3811]
  simpa only [aux_eq_lem_7326 S one_pos le_rfl, mul_comm] using integral_le_lem_5 z (aux_sym_294 S) 1

theorem aux_eq_zero_lem_1890 (z : aux_sym_6440 L) : aux_sym_10405 z (aux_sym_294 ⊥) = 0 := by
  simp [(integrable_integral_le_lem_3 z ⊥).2, aux_sym_7861.val_bot]

theorem aux_le_lem_6853 (z : aux_sym_6440 L) (S T : L) :
    aux_sym_10405 z (aux_sym_294 S) + aux_sym_10405 z (aux_sym_294 T) ≤ aux_sym_10405 z (aux_sym_294 (S ⊔ T)) + aux_sym_10405 z (aux_sym_294 (S ⊓ T)) := by
  simp only [(integrable_integral_le_lem_3 z _).2]
  rw [← integral_add (integrable_integral_le_lem_3 z _).1 (integrable_integral_le_lem_3 z _).1,
    ← integral_add (integrable_integral_le_lem_3 z _).1 (integrable_integral_le_lem_3 z _).1]
  refine integral_mono ((integrable_integral_le_lem_3 z _).1.add (integrable_integral_le_lem_3 z _).1)
    ((integrable_integral_le_lem_3 z _).1.add (integrable_integral_le_lem_3 z _).1) fun a => ?_
  have h₁ := AuxStruct315.aux_le_lem_10552 (z.step a) S T
  have h₂ := AuxStruct315.aux_sym_4634 S T
  dsimp only
  split_ifs <;> linarith

theorem aux_le_lem_3281 (z : aux_sym_6440 L) {x y : aux_sym_6440 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    aux_sym_10405 z x + aux_sym_10405 z y ≤ aux_sym_10405 z (aux_sym_39 x y) := by
  rw [aux_eq_lem_15707 z x, aux_eq_lem_15707 z y, aux_eq_lem_15707 z (aux_sym_39 x y)]
  exact aux_le_lem_6268 _ ⊤ (aux_eq_zero_lem_1890 z) (fun S _ T _ => aux_le_lem_6853 z S T) hx hy (fun _ => trivial)
    fun _ => trivial

end aux_sym_4249.aux_sym_6440.AuxNs4192
