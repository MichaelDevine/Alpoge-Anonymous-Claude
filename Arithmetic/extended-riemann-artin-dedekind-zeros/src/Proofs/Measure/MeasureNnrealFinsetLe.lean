module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasurableMeasureIntegrable95

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureNnrealNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem card_le_of_nnreal_lem_17 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Pl h_step_43816 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : aux_sym_6449 Pl h_step_43816 σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ) (V : aux_sym_1797 → Box Q) (hV : AuxNs2909 V) :
    |aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y V) ^ 2 - nnrealSumDef_5 sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : aux_sym_1797 → Box Q := fun o => e.aux_sym_4519 u (V o) with hX
  have h_step_45997 : AuxNs2909 X := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) V hV
  have hpi := aux_iff_lem_1763.mp (show AuxNs2909 fun ω α => (fun α ω => X ω α) α ω from h_step_45997)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).aux_sym_181 = 0 ∧ aux_sym_34 (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hpi.2 hc hc
  have hY : (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y V =
      aux_sym_4518 Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, nnrealSumDef_5, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |aux_sym_2804 ((J α).Y (fun o => X o α)) ^ 2 - integralNnrealFinsetDef sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).le_of_nnreal_lem_24 w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end aux_sym_10207.AuxNs124.MeasureNnrealNs2
