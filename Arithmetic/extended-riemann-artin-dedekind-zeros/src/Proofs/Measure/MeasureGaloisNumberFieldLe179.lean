module

public import Proofs.Galois.GaloisNumberFieldZmodLe4
public import Proofs.Measure.MeasurableMeasureGaloisLe3

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs3715

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {AuxStruct101 : aux_sym_2318 L β₀ A a c B} {K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105 : ℕ}
  (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105)

theorem aux_le_lem_6728 : (1 : ℝ) ≤ R.sc'.T := by
  rw [R.fld_380]
  exact one_le_pow₀ (le_trans (by norm_num) R.aux_sym_5516)

theorem alg_hom_log_le_lem_3 {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (ha : AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' m a)
    (hq : aux_sym_7570 AuxStruct101.w R.sc' m q) {X : aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D q} (hX : AuxNs2909 X) :
    aux_sym_2804 (R.ℛ.aux_sym_3555 a q X) ^ 2 ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T + 1 := by
  have hc := R.fld_1098
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 R.ℛ (by omega) (by omega) ha ha hq hX
  rw [aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  obtain ⟨_, _, g, h_step_4520, _, hon⟩ := ha
  have aux_sym_9572 := R.aux_le_lem_6728
  have h_step_18917 : (0 : ℝ) < R.sc'.T := by linarith
  have h_step_27655 : (g.K : ℝ) * g.η ≤ Real.log R.sc'.T :=
    (Real.le_log_iff_exp_le h_step_18917).2 h_step_4520.1.2.2.1
  have h_step_8739 : aux_sym_10827 m a a ≤ Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log R.sc'.T := by
    unfold aux_sym_10827
    calc ∑ τ, integralNnrealFinsetDef m (a τ) (a τ) ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, (m : ℝ) * Real.log R.sc'.T := by
          refine Finset.sum_le_sum fun τ _ => ?_
          refine le_trans (le_of_measurable_nnreal_lem_7 (hon τ).2.1 (hon τ).2.2 (hon τ).1.1) ?_
          exact mul_le_mul_of_nonneg_left h_step_27655 (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_step_1806 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 := by
    rw [R.e'_eq]
    have aux_sym_2708 : R.sc'.T ^ 2 ≤ R.sc'.T ^ R.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 (by omega)
    have h_step_13241 : (0 : ℝ) < R.sc'.T ^ R.aux_sym_2847 := by positivity
    rw [inv_mul_le_iff₀ h_step_13241, mul_one]
    exact aux_sym_2708
  linarith

theorem alg_hom_log_le_lem_4 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) (hT : ∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k)))
    (hA : aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q) :
    aux_sym_2804 (R.auxDef_9476 X) ^ 2 ≤
      Fintype.card R.AuxStruct203 * (Fintype.card (L ≃ₐ[ℚ] L) * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T + 1) := by
  have := AuxStruct101.fld_337
  have h1 : AuxNs2909 (aux_sym_352 (fun o k => X k o) (fun o b => aux_sym_7894 b o)) := h
  have h_step_22776 : AuxNs2909 (fun o k => X k o) := aux_sym_1069.aux_sym_9113 h1
  have hs := aux_sym_10207.AuxNs5123.finset_sum_eq_lem_74 AuxStruct101.w h_step_22776 (fun k => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k))
    (fun k => R.ℛ.aux_sym_3123 (X k) (hT k) hA (R.aux_lem_7411 h k)) (fun k => R.ℛ.fix (X k) (hT k) hA (R.aux_lem_7411 h k))
  rw [show R.auxDef_9476 X = aux_sym_4518 Finset.univ (fun k => R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k)) from rfl, hs]
  calc ∑ k, aux_sym_2804 (R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S k)) AuxStruct101.q (X k)) ^ 2
      ≤ ∑ _k : R.AuxStruct203, ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * AuxStruct101.aux_sym_3042 * Real.log R.sc'.T + 1) :=
        Finset.sum_le_sum fun k _ => R.alg_hom_log_le_lem_3 (hT k) hA (R.aux_lem_7411 h k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem log_card_le_lem_77 {X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q} {aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'}
    (h : R.auxDef_12946 X aux_sym_7894) :
    aux_sym_2804 (R.aux_sym_4146 X aux_sym_7894) ^ 2 ≤ Fintype.card R.AuxStruct203 * Fintype.card AuxStruct101.w.D * Real.log AuxStruct101.q := by
  have := AuxStruct101.fld_337
  have hL := R.aux_lem_7990 h
  rw [show R.aux_sym_4146 X aux_sym_7894 = aux_sym_9505 AuxStruct101.w.W _ from rfl, aux_eq_lem_12804 hL]
  refine le_trans (aux_sym_9833.log_card_le_lem_38 hL) (le_of_eq ?_)
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  ring

end aux_sym_10207.AuxNs3715
