module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
import Proofs.Measure.MeasureMatrixZmod10
import Proofs.Topology.ZmodFilterLog3
import Proofs.Measure.MeasureDistNnrealEq
import Proofs.General.SqrtNnrealLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs125

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem nnreal_of_zmod_log_lem {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : AuxStruct302 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => zmodDef_66 Z (T γ)) (aux_sym_201 q' v ρ₀ Y) (nnrealDef_222 ((r : ℝ≥0) + ρ₀) T) (aux_sym_7357.aux_decl_302 sc 5) := by
  have hR : MeasureMatrixNs57.AuxNs3283 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) aux_sym_9897.1) _, ZmodFilterNs.zmod_finset_ne_zero_lem_4 aux_sym_9897 v T hT hnm,
      ZmodFilterNs.zmod_log_le_of_prod_lem aux_sym_9897 v T hq hΓ⟩
  have h_step_20283 := MeasureMatrixNs57.of_zmod_nnreal_lem_82 (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => auxDef_10052 v i) (fun _ _ => rfl) hR
  have h_step_42453 := AuxNs207.aux_lem_32163 h_step_20283 (MeasureDistNs15.nnreal_lem_48 (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => zmodDef_66 Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨zmodDef_66 Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [zmodDef_66] using this
    · funext α
      simp [zmodDef_66]
  have h_step_27571 := AuxNs207.aux_lem_14883 (h_step_36240 := fun Z γ => zmodDef_66 Z (T γ)) hbij (fun _ _ => rfl) h_step_42453
  have h_step_1806 := SqrtNnrealNs.le_of_nnreal_lem_121 aux_sym_9897 hρ
  exact AuxNs207.aux_lem_29511 h_step_27571 (by simpa using h_step_1806)

end aux_sym_10207.aux_sym_86.MeasureZmodNs125
