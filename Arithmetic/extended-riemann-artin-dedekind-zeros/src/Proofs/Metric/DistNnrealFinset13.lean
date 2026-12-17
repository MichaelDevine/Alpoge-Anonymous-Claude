module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Measure.MeasureFilterDist27
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Metric.DistNnrealFinsetEq11

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.DistNnrealNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem card_of_nnreal_lem_5 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    (g : Γ → Box Q) (hg : AuxNs234 g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    AuxNs5581 (aux_sym_254 g hg (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have h_step_22154 : AuxNs2909 fun o => g (X o) := aux_lem_24513 hg X hX
  have h_step_6166 : ∀ α, AuxNs2909 fun o => g (X o) α := aux_sym_9833.of_zmod_lem_169 (X := fun α o => g (X o) α) h_step_22154
  choose u hu hd using fun α => (J α).toAuxStruct96.approx _ (h_step_6166 α)
  refine ⟨aux_sym_4518 Finset.univ u, ?_, ?_⟩
  · have aux_sym_903 : aux_sym_740 (aux_sym_4518 Finset.univ u) (∑ _α : σ, sc.G) :=
      sum_mem_of_finset_lem_15 (r := fun x a => aux_sym_740 x a) AuxNs4126.aux_lem_21286
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine aux_sym_903.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (aux_sym_4518 Finset.univ u) ((aux_sym_254 g hg (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := dist_sum_le_of_finset_lem_2 _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end aux_sym_10207.aux_sym_5838.DistNnrealNs2
