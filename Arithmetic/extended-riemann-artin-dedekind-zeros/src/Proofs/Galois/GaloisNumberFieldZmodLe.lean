module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldDistEq8
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Metric.DistNnreal4

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs2216

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_862 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ v : R.supp → Fin AuxStruct101.I → AuxNs3964.AuxNs4072 L, (∀ p b, (R.L' p).auxDef_13387 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_2818 p.1) (v p b)) →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
      ∀ p ∈ R.finsetDef_14, AuxStruct101.aux_sym_2363 * R.logCardDef_2 - AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) ≤
        (R.fld_382 p.1).b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_344 (R.aux_sym_4493 X aux_sym_7894)) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨1, fun AuxStruct101 R hx v _ X aux_sym_7894 hU p _ => ?_⟩⟩
  haveI := AuxStruct101.fld_337
  have h_step_1054 : (0 : ℝ) < R.Z := by linarith [R.aux_sym_5516]
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (by positivity) R.fld_2191
  have hx0 : 0 < AuxStruct101.x := by linarith
  have ht : 0 ≤ AuxStruct101.aux_sym_2363 := by unfold aux_sym_2318.aux_sym_2363 aux_sym_2318.a₀; positivity
  let e : (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q') ≃
      (R.AuxStruct203 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) × (Fin AuxStruct101.I → aux_sym_8728 AuxStruct101.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + zmodDef_268 (AuxStruct101.w.aux_decl_33 1) AuxStruct101.q (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (z.2 (R.auxDef_8728 k))), z.2)
      invFun := fun z => (fun k => z.1 k - zmodDef_268 (AuxStruct101.w.aux_decl_33 1) AuxStruct101.q (-aux_sym_1850 (AuxStruct101.w.aux_decl_33 1) (z.2 (R.auxDef_8728 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hU' : AuxNs2909 fun o => ((fun k => X k o), fun b => aux_sym_7894 b o) := hU
  have h_step_27866 : AuxNs2909 (aux_sym_352 (fun o k => R.auxDef_7638 X aux_sym_7894 k o) (fun o b => aux_sym_7894 b o)) := aux_lem_17925 hU' e
  have h_step_43301 : AuxNs2909 (fun o k => R.auxDef_7638 X aux_sym_7894 k o) := aux_sym_9113 h_step_27866
  have hL2 : Loc (fun o => ((fun b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o)),
      fun k => R.auxDef_7638 X aux_sym_7894 k o)) := by
    obtain ⟨I, hI⟩ := hU'.1
    refine ⟨I, fun ω ω' hω => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hI hω)
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have h_step_42629 : ∀ b, aux_sym_7894 b ω = aux_sym_7894 b ω' := fun b => congrFun h2 b
    simp only [AuxNs3715.auxDef_7638, aux_sym_9833.Field.AuxNs305.AuxNs1686.auxDef_6287, aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, hX, h_step_42629]
  have h_step_49395 : (R.aux_sym_4146 X aux_sym_7894).aux_sym_181 = 0 := (aux_lem_13361 h_step_43301.1).aux_sym_181
  have h_step_15288 : (AuxStruct101.aux_sym_2363.toNNReal • R.aux_sym_4354 X aux_sym_7894).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_sym_1080]
    unfold AuxNs3715.aux_sym_4354
    rw [(aux_lem_13361 hL2).aux_sym_181, mul_zero]
  have hb := ((R.fld_382 p.1).aux_sym_195.dist_eq_zero_lem_4 (R.aux_sym_4146 X aux_sym_7894) (AuxStruct101.aux_sym_2363.toNNReal • R.aux_sym_4354 X aux_sym_7894)).1
  have hip : aux_sym_6129 (R.aux_sym_4146 X aux_sym_7894) (R.aux_sym_4354 X aux_sym_7894) = R.logCardDef_2 := by
    rw [aux_sym_876]
    unfold AuxNs3715.aux_sym_4354 AuxNs3715.aux_sym_4146
    rw [aux_eq_lem_981 hL2 (aux_sym_2975 (fun o b => zmodDef_268 (AuxStruct101.w.aux_decl_33 1) (Q ^ R.r') (AuxStruct101.w.algHomDef_175 1 (aux_sym_7894 b) o))
      (fun o k => R.auxDef_7638 X aux_sym_7894 k o)), log_card_eq_lem_8 h_step_43301]
    unfold AuxNs3715.logCardDef_2
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  rw [aux_sym_9833.aux_eq_lem_12444 h_step_49395, aux_sym_9833.aux_eq_lem_12444 h_step_15288, eq_of_nnreal_lem_359, hip, Real.coe_toNNReal _ ht] at hb
  have h_step_23563 : 0 ≤ AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) := mul_nonneg ht (Real.rpow_nonneg hx0.le _)
  show AuxStruct101.aux_sym_2363 * R.logCardDef_2 - AuxStruct101.aux_sym_2363 * AuxStruct101.x ^ (-8 : ℝ) ≤
    (R.fld_382 p.1).aux_sym_195.b (R.aux_sym_4146 X aux_sym_7894) ((R.fld_382 p.1).aux_sym_195.aux_sym_344 (AuxStruct101.aux_sym_2363.toNNReal • R.aux_sym_4354 X aux_sym_7894))
  linarith

end aux_sym_10207.AuxNs2216
