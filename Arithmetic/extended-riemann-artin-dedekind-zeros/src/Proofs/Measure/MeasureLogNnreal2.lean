module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDist50

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem card_of_log_nnreal_lem_2 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_step_49029 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.AuxNs3805 sc (Qs α) (as α)) {ζ : ∀ α, ZmodDistLogStruct2 w sc (qs α) (as α)} (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    AuxNs462 (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) S 2 (2 * aux_decl_302 sc 1 * √(Fintype.card σ)) := by
  have hR := card_of_log_nnreal_lem_5 (w := w) (sc := sc) hQ h_step_49029 hT hσ _J hζ
  have hM : AuxNs462 (aux_decl_105 1 qs (AuxStruct302.aux_decl_151 fun α => (_J α).toAuxStruct96.toAuxStruct302)) S 2 0 := by
    have h := of_zmod_log_lem_12 (q' := qs) (1 : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (_J α).toAuxStruct96.toAuxStruct302) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ h_step_31128 hτ1 hpr
  have t := dist_triangle4 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X)
    ((aux_decl_105 1 qs (AuxStruct302.aux_decl_151 fun α => (_J α).toAuxStruct96.toAuxStruct302)).Y X)
    ((aux_decl_105 1 qs (AuxStruct302.aux_decl_151 fun α => (_J α).toAuxStruct96.toAuxStruct302)).Y X')
    ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X')
  rw [dist_comm] at h1
  linarith

end aux_sym_10207.aux_sym_7357
