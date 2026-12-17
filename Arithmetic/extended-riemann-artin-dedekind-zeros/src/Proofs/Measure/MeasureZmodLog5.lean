module

public import Proofs.Measure.MeasureZmodLog9
public import Proofs.Measure.MeasureZmodNnrealEq4
public import Proofs.ZMod.ZmodFinsetCardEq9
public import Proofs.Measure.MeasureZmodDist59

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def zmodDef_226 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (zmodDef_292 a.1 d.1, zmodDef_292 a.2 d.2)

theorem of_zmod_nnreal_lem_80 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) (η : AuxStruct302 w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le zmodDef_292 y η δ) (hT : auxDef_12108 sc) :
    Le zmodDef_292 (aux_sym_1960 θ y) (aux_sym_1960 θ η) (δ + aux_decl_302 sc 3) := by
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have h_step_1806 : 0 ≤ aux_decl_302 sc 3 := by
    unfold aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786 _
  exact aux_lem_29511 (of_nnreal_lem_453 h θ) (by linarith)

theorem aux_le_lem_316 (hT : auxDef_12108 sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ aux_decl_302 sc 3 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) ≤ sc.T := le_trans zero_le_one aux_sym_9572
  refine ⟨inv_nonneg.mpr (pow_nonneg aux_sym_4786 9), inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572), ?_⟩
  unfold aux_decl_302
  exact Real.rpow_nonneg aux_sym_4786 _

theorem of_zmod_card_lem (y : AuxStruct302 w (∀ α, ZMod (q α))) (η : AuxStruct302 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_24518 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_43295 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zmodDef_292 (aux_decl_105 1 q' y) (aux_decl_105 1 q₁' η) (δ + e + Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) S + aux_decl_302 sc 3) := by
  obtain ⟨h0, h1, h_step_1806⟩ := aux_le_lem_316 hT
  exact aux_lem_29511 (MeasureZmodNs84.of_zmod_finset_lem_12 h aux_sym_3024 h0 h1
    (ZmodFinsetNs2.zmod_finset_le_lem_10 (q := q) hT hσ h_step_24518 h_step_43295)) (by linarith)

theorem of_zmod_nnreal_lem_10 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) (η : AuxStruct302 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_24518 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_43295 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zmodDef_292 (zmod_nnreal_aux_2 θ q' y) (zmod_nnreal_aux_2 θ q₁' η) (δ + e + Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) S + aux_decl_302 sc 3) := by
  obtain ⟨h0, h1, h_step_1806⟩ := aux_le_lem_316 hT
  exact aux_lem_29511 (MeasureZmodNs84.of_zmod_nnreal_lem_2 θ h aux_sym_3024 h0 h1
    (ZmodFinsetNs2.zmod_finset_le_lem_18 (q := q) hT hσ h_step_24518 h_step_43295)) (by linarith)

theorem of_zmod_nnreal_lem_57 (θ : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α))) (η : AuxStruct302 w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zmodDef_292 y η δ) (aux_sym_3024 : AuxNs462 y S Λ e) (hT : auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (h_step_24518 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (h_step_43295 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zmodDef_226 (zmod_nnreal_aux θ q' y) (zmod_nnreal_aux θ q₁' η) (δ + e + Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) S + aux_decl_302 sc 3) := by
  obtain ⟨h0, h1, h_step_1806⟩ := aux_le_lem_316 hT
  exact aux_lem_29511 (MeasureZmodNs84.zmod_of_nnreal_finset_lem_3 θ h aux_sym_3024 h0 h1
    (ZmodFinsetNs2.zmod_finset_le_lem_18 (q := q) hT hσ h_step_24518 h_step_43295)) (by linarith)

theorem card_of_log_nnreal_lem {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    (hζ' : ∀ α, ZmodNnrealStruct (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AuxNs3805 sc (Q α) (a α)) :
    aux_sym_7087 (zmod_nnreal_aux θ q' (nnreal_aux θ id (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
      (AuxStruct302.box (AuxStruct302.aux_sym_8746 θ) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)) (aux_decl_302 sc 3 * √(Fintype.card σ)) :=
  MeasureZmodNs9.card_of_log_nnreal_lem hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ h_step_49029 _J

end aux_sym_10207.aux_sym_7357
