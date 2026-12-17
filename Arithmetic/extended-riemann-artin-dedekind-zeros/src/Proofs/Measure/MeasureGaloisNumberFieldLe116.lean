module
public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero20

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_10406 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      ∀ {m : ℕ} (C : aux_sym_1797 → Fin m), AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)) →
      auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F)) + aux_sym_6129 F.B (finsetDef_405 F C) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F ⊞₂ finsetDef_405 F C)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ m C hU hC h_step_17920 => ?_⟩
  have h_step_45986 := aux_sym_9833.aux_le_lem_6957 E.S.aux_sym_195 (aux_eq_zero_lem_694 F) (aux_eq_zero_lem_1459 F) (aux_eq_zero_lem_166 F C (hU.1.aux_decl_1006 fun ω ω' e => congrArg Prod.snd e))
  rw [aux_eq_zero_lem_540 F C hU hC h_step_17920, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h_step_45986
  have aux_sym_5944 : 0 < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have hε : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.fld_2271.le (inv_nonneg.2 (pow_nonneg aux_sym_5944.le k))
  exact le_trans (sub_le_self _ hε) h_step_45986

end aux_sym_10207.AuxNs3964.AuxNs6460.AuxNs6324

end
