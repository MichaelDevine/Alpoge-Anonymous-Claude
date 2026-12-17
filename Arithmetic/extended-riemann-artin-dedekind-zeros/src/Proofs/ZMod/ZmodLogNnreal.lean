module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe
import Proofs.Measure.MeasureZmodDistDefs
import Proofs.Measure.MeasureZmodLog24

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_11021 {Γ : Type} [Fintype Γ] {y : AuxStruct302 w Γ} {S S' Λ e : ℝ} (h : AuxNs462 y S Λ e) (hΛ : 0 ≤ Λ)
    (hS : S ≤ S') : AuxNs462 y S' Λ e := by
  intro X X' hX hX' τ h0 h1 hpr
  refine (h X X' hX hX' τ h0 h1 hpr).trans ?_
  unfold aux_sym_406
  gcongr

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem of_zmod_log_lem_6 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : AuxStruct302 w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : AuxNs462 y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    AuxNs462 (zmod_nnreal_aux_2 θ q' y) S (Λ + 20) e := by
  have aux_sym_8036 : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [AuxNs1723.zmod_card_eq_lem_5, Real.log_prod (aux_sym_8036 q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [AuxNs1723.zmod_card_eq_lem_5, Real.log_prod (aux_sym_8036 q')]
    exact hq'
  have hpre : zmodNnrealDef_21 θ q' y = nnreal_aux θ Prod.snd
      (aux_sym_254 (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmodDef_292 a.1 a.2)
        (AuxNs1723.zmod_lem_5 q') y) := rfl
  have h1 : AuxNs462 (zmodNnrealDef_21 θ q' y) S (Λ + 2 * θ) e := by
    rw [hpre]
    exact of_log_nnreal_lem_14 θ Prod.snd hc' (aux_lem_29905 _ h)
  have h2 : AuxNs462 (aux_sym_314 2 Prod.fst Prod.snd (zmodNnrealDef_21 θ q' y)) S
      (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    of_nnreal_lem_354 2 (of_log_nnreal_lem_14 2 Prod.snd hc' (of_log_nnreal_lem_14 2 Prod.fst hc h1))
  refine aux_lem_4921 (aux_lem_30519 h2) ?_ le_rfl
  have h_step_37396 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

end aux_sym_10207.AuxNs207
