module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodFilterLe26
public import Proofs.Measure.MeasureFilterDist33
public import Proofs.Measure.MeasureZmodFilter18
public import Proofs.Measure.MeasureZmodFilter44

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q q Q' q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)] [∀ α, NeZero (Q' α)] [∀ α, NeZero (q' α)]

theorem of_zmod_log_lem_5 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) (v : AuxNs269) (aux_sym_6589 : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (ξ : AuxStruct302 w (∀ α, ZMod (Q α))) (Y : AuxStruct302 w (∀ α, ZMod (q α))) {δ S Λ e : ℝ}
    (h : Le zmodDef_292 ξ Y δ) (hξ : AuxNs462 ξ S Λ e) (hS : Real.log (∏ α, (Q α : ℝ)) ≤ S)
    (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (hq : ∀ α β, 3 ^ r * (r + 1) * (q' β : ℝ) * sc.T ^ 4 ≤ q α)
    (aux_sym_5417 : Real.log (∏ α, (Q' α : ℝ)) + Real.log (∏ α, (Q α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le zmodDef_292 (aux_sym_201 Q' v ρ₀ ξ) (aux_sym_201 q' v ρ₀ Y)
      (δ + e + Λ * aux_sym_406 (sc.T ^ (-3 : ℝ)) S + aux_sym_7357.aux_decl_302 sc 5) := by
  classical
  have hbij : ∀ {a b : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (a α)] (d : ∀ α, ZMod (b α)),
      Function.Bijective fun x : (∀ α, ZMod (a α)) => zmodDef_292 x d := by
    intro a b _ d
    refine ⟨fun x y hxy => ?_, fun z => ⟨fun α => z α - ((d α).val : ZMod (a α)), ?_⟩⟩
    · funext α
      have h1 := congrFun hxy α
      simpa [zmodDef_292] using h1
    · funext α
      simp [zmodDef_292]
  have h_step_36100 : ∀ d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)),
      Function.Bijective fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2) :=
    fun d => (hbij d.1).prodMap (hbij d.2)
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
    exact h1.trans aux_sym_9897.1
  have hτ1 : sc.T ^ (-3 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hA := AuxNs6057.aux_lem_1568 h hξ (τ := sc.T ^ (-3 : ℝ)) (by positivity) hτ1
    (fun p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)) => zmodDef_66 p.2 (aux_decl_980 v (lift p.1)))
    (AuxNs6057.zmod_lem_124 v)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmodDef_66 p.2 (aux_decl_980 v (lift p.1)))
    (AuxNs6057.zmod_lem_124 v) h_step_36100
    (fun P R hPR => AuxNs6057.of_zmod_lem_128 v P R hPR)
    (fun P R hPR => AuxNs6057.le_of_zmod_card_lem_2 aux_sym_9897 v aux_sym_6589 hQ' hq hnm P R hPR)
  have hB := AuxNs6057.zmod_of_nnreal_lem_24 (w := w) (Q := Q) (Q' := Q') (q := q) (q' := q') v ρ₀
  have hAB := aux_lem_398 hA hB
  have hE : Le (fun (p : (∀ α, ZMod (Q' α)) × (∀ α, ZMod (Q α)))
        (d : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) => (zmodDef_292 p.1 d.1, zmodDef_292 p.2 d.2))
      (zmodNnrealDef_32 (q' := Q') v ρ₀ ξ) (zmodNnrealDef_32 (q' := q') v ρ₀ Y)
      (δ + e + Λ * aux_sym_406 (sc.T ^ (-3 : ℝ)) S + 0) := by
    refine ⟨hAB.1, fun A X h_step_34477 => ?_⟩
    have h2 := hAB.2 A X h_step_34477
    simpa only [add, AuxStruct302.auxDef_12680, aux_sym_254, AuxStruct302.aux_sym_254, aux_sym_256, zmodNnrealDef_32, zmodNnrealFinsetDef_17, aux_sym_10020.aux_sym_3680] using h2
  have hP := aux_lem_15562 (hbij (a := Q') (b := q')) (fun _ _ => rfl) hE
  have h_step_1806 : 0 ≤ aux_sym_7357.aux_decl_302 sc 5 := by unfold aux_sym_7357.aux_decl_302; positivity
  exact aux_lem_29511 hP (by linarith)

end aux_sym_10207.aux_sym_86
