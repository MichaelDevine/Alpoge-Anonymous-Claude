module

public import Proofs.Measure.MeasurableMeasureFilterLe2
public import Proofs.Measure.MeasureIntegralFilterEq9
public import Proofs.General.AuxLeLemmas180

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
  have h := aux_eq_lem_11156 id (U.indicator 1) aux_lem_14963 (indicator_lem_9 hU) z x
  rw [aux_eq_lem_174] at h
  rw [i_sup_eq_lem_4 x hU, aux_sym_10405, h, integral_map]
  · rfl
  · exact (measurable_fst.prodMk
      ((indicator_lem_9 hU).mono.measurable.comp measurable_snd)).aemeasurable
  · fun_prop

theorem integral_le_lem_5 (z x : aux_sym_6440 L) (a : ℝ) :
    aux_sym_10405 z (aux_sym_294 (x.step a)) = ∫ p, p.1 * (if a ≤ p.2 then 1 else 0) ∂aux_decl_825 z x := by
  rw [← i_sup_eq_lem_22, integral_indicator_eq_lem z x (isUpperSet_Ici a)]
  simp [indicator_apply]

theorem integral_eq_lem_32 (z x : aux_sym_6440 L) : aux_sym_10405 z (aux_sym_294 ⊤) = ∫ p, p.1 ∂aux_decl_825 z x := by
  simpa [x.top] using integral_indicator_eq_lem z x isUpperSet_univ

theorem aux_eq_lem_15707 (z x : aux_sym_6440 L) : aux_sym_10405 z x = integralDef_6 (fun S => aux_sym_10405 z (aux_sym_294 S)) x := by
  simp only [integralDef_6, integral_le_lem_5]
  rw [integral_eq_lem_32 z x, integral_le_of_integrable_lem_5 (integrable_le_lem_5 measurable_snd measurable_fst
      (integrable_lem_87 z x) (aux_sym_75 z x)),
    integral_le_of_measurable_integrable_lem_2 measurable_snd measurable_fst (integrable_lem_87 z x) (aux_sym_75 z x)]
  rfl

theorem integrable_integral_le_lem_3 (z : aux_sym_6440 L) (S : L) :
    Integrable (fun a => val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) ∧
      aux_sym_10405 z (aux_sym_294 S) = ∫ a, (val (z.step a ⊓ S) - if a ≤ 0 then val S else 0) := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Ici (1 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ici
  set g : ℝ × ℝ → ℝ := (univ ×ˢ Ici 1).indicator 1
  have aux_sym_7426 : Measurable g := measurable_one.indicator hs
  have gi : Integrable g (aux_decl_825 z (aux_sym_294 S)) := (integrable_const 1).indicator hs
  have h_step_42350 : Integrable (fun p => g p * p.1) (aux_decl_825 z (aux_sym_294 S)) :=
    ((integrable_lem_87 z (aux_sym_294 S)).indicator hs).congr
      (ae_of_all _ fun p => by simp [g, indicator_apply])
  have hS : (aux_sym_294 S).step 1 = S := aux_eq_lem_7326 S one_pos le_rfl
  have key (a : ℝ) : ((∫ p, g p * (if a ≤ p.1 then 1 else 0) ∂aux_decl_825 z (aux_sym_294 S)) -
      if a ≤ 0 then ∫ p, g p ∂aux_decl_825 z (aux_sym_294 S) else 0) =
      val (z.step a ⊓ S) - if a ≤ 0 then val S else 0 := by
    have e1 : (fun p => g p * if a ≤ p.1 then 1 else 0) = (Ici a ×ˢ Ici (1 : ℝ)).indicator 1 := by
      ext p
      simp only [g, indicator_apply, mem_prod, mem_univ, mem_Ici, Pi.one_apply]
      split_ifs <;> simp_all
    rw [e1, integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),
      integral_indicator_one hs, aux_eq_lem_1601, aux_eq_lem_8665, hS]
  refine ⟨(integrable_le_lem_5 measurable_fst aux_sym_7426 gi h_step_42350).congr (ae_of_all _ key), ?_⟩
  have h := integral_le_lem_5 z (aux_sym_294 S) 1
  rw [hS] at h
  rw [h, ← integral_congr_ae (ae_of_all _ key), integral_le_of_measurable_integrable_lem_2 measurable_fst aux_sym_7426 gi h_step_42350]
  simp [g, indicator_apply, mul_comm]

theorem aux_eq_zero_lem_1890 (z : aux_sym_6440 L) : aux_sym_10405 z (aux_sym_294 ⊥) = 0 := by
  simp [(integrable_integral_le_lem_3 z ⊥).2, aux_sym_7861.val_bot]

theorem aux_le_lem_6853 (z : aux_sym_6440 L) (S T : L) :
    aux_sym_10405 z (aux_sym_294 S) + aux_sym_10405 z (aux_sym_294 T) ≤ aux_sym_10405 z (aux_sym_294 (S ⊔ T)) + aux_sym_10405 z (aux_sym_294 (S ⊓ T)) := by
  obtain ⟨aux_sym_7635, h1⟩ := integrable_integral_le_lem_3 z S
  obtain ⟨aux_sym_4725, h2⟩ := integrable_integral_le_lem_3 z T
  obtain ⟨aux_sym_5959, h3⟩ := integrable_integral_le_lem_3 z (S ⊔ T)
  obtain ⟨aux_sym_6145, h4⟩ := integrable_integral_le_lem_3 z (S ⊓ T)
  rw [h1, h2, h3, h4, ← integral_add aux_sym_7635 aux_sym_4725, ← integral_add aux_sym_5959 aux_sym_6145]
  refine integral_mono (aux_sym_7635.add aux_sym_4725) (aux_sym_5959.add aux_sym_6145) fun a => ?_
  have aux_sym_5336 := AuxStruct315.aux_le_lem_10552 (z.step a) S T
  have aux_sym_5555 := AuxStruct315.aux_sym_4634 S T
  dsimp only
  split_ifs <;> linarith

theorem aux_le_lem_3281 (z : aux_sym_6440 L) {x y : aux_sym_6440 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    aux_sym_10405 z x + aux_sym_10405 z y ≤ aux_sym_10405 z (aux_sym_39 x y) := by
  rw [aux_eq_lem_15707 z x, aux_eq_lem_15707 z y, aux_eq_lem_15707 z (aux_sym_39 x y)]
  exact aux_le_lem_6268 _ ⊤ (aux_eq_zero_lem_1890 z) (fun a _ b _ => aux_le_lem_6853 z a b) hx hy
    (fun _ => Sublattice.mem_top _) (fun _ => Sublattice.mem_top _)

end aux_sym_4249.aux_sym_6440.AuxNs4192
