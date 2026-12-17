module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixZmod10
public import Proofs.Topology.ZmodFilterLog3
public import Proofs.General.SqrtNnrealLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs89

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem of_zmod_log_lem_13 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : AuxStruct302 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zmodDef_66 Z (T γ)) (aux_sym_201 q' v ρ₀ Y) (nnrealDef_133 r v ρ₀ T) (aux_sym_7357.aux_decl_302 sc 5) := by
  have hR : MeasureMatrixNs57.AuxNs3283 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) aux_sym_9897.1) _, ZmodFilterNs.zmod_finset_ne_zero_lem_4 aux_sym_9897 v T hT hnm,
      ZmodFilterNs.zmod_log_le_of_prod_lem aux_sym_9897 v T hq hΓ⟩
  have h1 := MeasureMatrixNs57.of_zmod_nnreal_lem_82 (w := w) (q' := q') v ρ₀ Y T (fun i => auxDef_10052 v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : aux_sym_7087 (add (AuxNs77.MeasureFilterNs20.aux_decl_49 (fun i => AuxNs77.MeasureFilterNs20.nnrealDef_50 1 fun γ => auxDef_10052 v i (T γ)) r)
      (AuxNs77.MeasureFilterNs20.nnrealDef_50 ρ₀ T)) (nnrealDef_133 (w := w) r v ρ₀ T) 0 := by
    have := MeasureMatrixNs57.aux_lem_17280
      (aux_sym_7087.add (MeasureMatrixNs57.aux_lem_26128 (AuxNs77.MeasureFilterNs20.aux_lem_22274 r v T))
        (MeasureMatrixNs57.aux_sym_10229 (y := AuxNs77.MeasureFilterNs20.nnrealDef_50 ρ₀ T) fun _ _ => rfl))
      (MeasureMatrixNs57.aux_sym_10229 (y' := nnrealDef_133 (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, AuxStruct302.auxDef_12680, AuxNs77.MeasureFilterNs20.eq_of_nnreal_lem_482]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => zmodDef_66 Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [zmodDef_66] using this
  have h3 := aux_lem_14883 (h_step_36240 := fun Z γ => zmodDef_66 Z (T γ)) h0 (fun _ _ => rfl) (aux_lem_32163 h1 hN)
  refine aux_lem_29511 h3 ?_
  have := SqrtNnrealNs.le_of_nnreal_lem_121 aux_sym_9897 hρ
  linarith

end aux_sym_10207.aux_sym_86.MeasureZmodNs89
