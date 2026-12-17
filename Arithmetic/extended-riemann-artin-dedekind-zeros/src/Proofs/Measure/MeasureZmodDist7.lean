module
public import Proofs.Measure.MeasureLogSqrt5
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodDist61
public import Proofs.Measure.MeasureZmodDistLe25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs6307
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def zmodLogSqrtDef : Prop :=
  ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : ℕ} [NeZero q]
    {D₁ R₁ o ε D R : ℝ}, AuxStruct23 w sc h η P (fun _ => q) D₁ R₁ o ε → aux_sym_7357.auxDef_12108 sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.AuxNs3805 sc Q ((P α).aux_sym_3831 h η))) →
    D₁ ≤ D → R₁ ≤ R →
    ∀ (J : ∀ α, w.AuxNs3805 sc q ((P α).aux_sym_3831 h η)) (X : ∀ α, aux_sym_1797 → ZMod q), AuxNs2909 (fun ω α => X α ω) →
      w.aux_sym_49 (w.nnrealFinsetDef J X) R D (o + ε * Real.sqrt (Fintype.card σ) + 2 * (Fintype.card σ : ℝ) / sc.T)

theorem aux_lem_16771 : zmodLogSqrtDef := by
  intro w sc h η σ _ _ P q _ D₁ R₁ o ε D R st hT h_step_38262 hQ hD hR J X hX
  choose ζ hζ _ using fun α => aux_sym_7357.eq_of_log_nnreal_lem_2 hT h_step_38262 (J α)
  have hcell : ∀ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ 2 / sc.T := by
    intro α
    obtain ⟨Q, _, h_step_8187, h_step_21208, ⟨h_step_42608⟩⟩ := hQ α
    have hn := aux_sym_7357.of_log_lem_32 h_step_8187 h_step_21208 h_step_42608 (st.ζ α) (ζ α) (X α) ((aux_iff_lem_1763.mp hX).1 α)
    have hY : (ζ α).Y (X α) = (J α).Y (X α) := congrArg (fun F : AuxStruct302 w (ZMod q) => F.Y (X α)) (hζ α)
    rw [← hY]
    exact hn
  have hpi : dist ((AuxStruct302.aux_decl_151 fun α => (st.ζ α).toAuxStruct302).Y fun o α => X α o) (w.nnrealFinsetDef J X) ≤
      (Fintype.card σ : ℝ) * (2 / sc.T) := by
    show dist (aux_sym_4518 Finset.univ fun α => (st.ζ α).Y (X α)) (aux_sym_4518 Finset.univ fun α => (J α).Y (X α)) ≤ _
    refine (aux_sym_10207.AuxNs4150.dist_sum_le_of_finset_lem_3 Finset.univ _ _).trans ?_
    calc ∑ α, dist ((st.ζ α).Y (X α)) ((J α).Y (X α)) ≤ ∑ _α : σ, 2 / sc.T :=
          Finset.sum_le_sum fun α _ => hcell α
      _ = (Fintype.card σ : ℝ) * (2 / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : dist (st.y.Y fun o α => X α o) (w.nnrealFinsetDef J X) ≤
      ε * Real.sqrt (Fintype.card σ) + (Fintype.card σ : ℝ) * (2 / sc.T) :=
    (dist_triangle _ _ _).trans (add_le_add (st.aux_sym_3679 _ hX) hpi)
  refine AuxNs1686.aux_sym_49.mono _ (AuxNs1686.aux_sym_49.of_dist_lem_15 _ (st.rat _ hX) hd) hR hD (le_of_eq ?_)
  ring

end aux_sym_10207.AuxNs4777.AuxNs6307
