module

public import Proofs.Measure.MeasureZmodLog9
import Proofs.Measure.MeasureNnrealProdEq
import Proofs.Measure.MeasureDistNnreal4
import Proofs.Measure.MeasureZmodDistLe55
import Proofs.Measure.MeasureDistLogLe2
import Proofs.Measure.MeasureFilterNnrealEq6
import Proofs.Metric.DistNnrealLe12
import Proofs.Measure.MeasureZmodDist36
import Proofs.Measure.MeasureDistNnrealEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasureZmodNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs1727

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def zmodNnrealDef_13 (V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  aux_sym_23 w.A.toAuxStruct53 2 ((x ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2))

private theorem of_zmod_nnreal_lem_89 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) (c : ℝ≥0) :
    aux_sym_34 V (c • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) := by
  have hu := (AuxNs2796.aux_lem_16389 hV).1
  exact aux_sym_34.mono ((AuxStruct302.aux_sym_8746 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem of_zmod_nnreal_lem_16 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) (c : ℝ≥0) :
    aux_sym_34 V (c • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)) := by
  have hu := (AuxNs2796.aux_lem_16389 hV).2.1
  exact aux_sym_34.mono ((AuxStruct302.aux_sym_8746 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem dist_le_of_zmod_lem_4 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) {x y : w.A.M.F}
    (hx : aux_sym_34 V x) (hy : aux_sym_34 V y) : dist (zmodNnrealDef_13 V x) (zmodNnrealDef_13 V y) ≤ dist x y := by
  have h1 := of_zmod_nnreal_lem_89 (w := w) hV 2
  have h2 := of_zmod_nnreal_lem_16 (w := w) hV 2
  have fx := AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 hx h1) h2
  have aux_sym_10730 := AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 hy h1) h2
  refine (dist_le_of_nnreal_lem_42 (fx.aux_lem_32935 hV.1) (aux_sym_10730.aux_lem_32935 hV.1) 2).trans ?_
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem dist_nnreal_le_of_zmod_lem {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) {x y : w.A.M.F}
    (hx : aux_sym_34 V x) (hy : aux_sym_34 V y) :
    dist (zmodNnrealDef_13 V x) (zmodNnrealDef_13 V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) := by
  have h1 := of_zmod_nnreal_lem_89 (w := w) hV 2
  have h2 := of_zmod_nnreal_lem_16 (w := w) hV 2
  have fx := AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 hx h1) h2
  have aux_sym_10730 := AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 hy h1) h2
  refine (dist_le_of_nnreal_lem_42 (fx.aux_lem_32935 hV.1) (aux_sym_10730.aux_lem_32935 hV.1) 2).trans ?_
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem of_zmod_lem_182 {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) {x : w.A.M.F}
    (hx : aux_sym_34 V x) : aux_sym_34 V (zmodNnrealDef_13 V x) :=
  of_nnreal_lem_120 hV.1 (AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 hx (of_zmod_nnreal_lem_89 (w := w) hV 2)) (of_zmod_nnreal_lem_16 (w := w) hV 2)) 2

private theorem of_zmod_nnreal_lem_67 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (h_step_54337 : 0 < θ)
    (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) {V : aux_sym_1797 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : AuxNs2909 V) :
    aux_sym_23 w.A.toAuxStruct53 θ ((θ • aux_sym_9505 w.A.toAuxStruct53 V ⊞₂ (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) ⊞₂
      θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) =
      θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) := by
  have h_step_24688 : Indep (fun o => (V o).1) (fun o => (V o).2) := (AuxNs2796.aux_lem_16389 hV).2.2
  have h_step_18853 : AuxNs2909 fun o => (V o).1 := (AuxNs2796.aux_lem_16389 hV).1
  have h_step_45997 : AuxNs2909 fun o => (V o).2 := (AuxNs2796.aux_lem_16389 hV).2.1
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 V = aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) :=
    (aux_sym_9780 h_step_24688).1
  have h_step_20809 : aux_sym_34 (fun o => (V o).2) ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) :=
    (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).fix _ h_step_45997
  have h_step_5481 : aux_sym_34 (fun o => (V o).2) (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)) :=
    (AuxStruct302.aux_sym_8746 (w := w) θ).fix _ h_step_45997
  have h_step_2463 := AuxNs5947.aux_sym_459 h_step_5481 h_step_20809
  have aux_sym_7635 := (aux_eq_zero_lem_205 h_step_24688.symm h_step_2463).2
  have aux_sym_4725 := (aux_eq_zero_lem_205 h_step_24688.symm h_step_20809).2
  have aux_sym_5959 := (aux_sym_9780 (W := w.A.toAuxStruct53) h_step_24688).2
  have e1 : θ • aux_sym_9505 w.A.toAuxStruct53 V ⊞₂ (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) =
      θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) ⊞₂
        (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) := by
    rw [h_step_41594, aux_sym_7451]
    refine aux_eq_lem_5825 ?_
    rw [aux_sym_1725, aux_sym_1725, aux_sym_1725, eq_of_nnreal_lem_359, aux_sym_876 _ (_ ⊞₂ _), aux_sym_7635, aux_sym_5959, aux_sym_876, aux_sym_4725]
    simp
  have e2 : (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) ⊞₂
        (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2))) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) =
      (θ + θ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) ⊞₂
        (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2)) := by
    rw [aux_sym_7494 (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)), aux_eq_lem_5825, aux_sym_2792, aux_sym_7494]
    rw [aux_sym_2792, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_7635]
    simp
  rw [e1, e2, eq_of_nnreal_lem_38 h_step_18853 h_step_24688 h_step_2463 le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := AuxNs77.MeasureFilterNs11.of_nnreal_lem_58 θ θ h_step_54337 le_rfl (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302) _ h_step_45997
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [aux_sym_7494]
  refine hN'.trans ?_
  show (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => id ((V o).2)) = _
  rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]

theorem card_of_log_nnreal_lem {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (a α)) (ζ' : ∀ α, ZmodDistLogStruct2 w sc (q' α) (a α)) (hζ : ∀ α, ZmodNnrealStruct (ζ α))
    (hζ' : ∀ α, ZmodNnrealStruct (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AuxNs3805 sc (Q α) (a α)) :
    aux_sym_7087 (zmod_nnreal_aux θ q' (nnreal_aux θ id (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)))
      (AuxStruct302.box (AuxStruct302.aux_sym_8746 θ) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)) (aux_decl_302 sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨h_step_18853, h_step_45997, h_step_24688⟩ := AuxNs2796.aux_lem_16389 hV
  have h_step_34811 : AuxNs2909 fun o => (V o).1 := h_step_18853
  have h_step_14372 : AuxNs2909 fun o => (V o).2 := h_step_45997
  have h_step_7446 : Indep (fun o => (V o).1) (fun o => (V o).2) := h_step_24688
  obtain ⟨h_step_32482, -, hDX⟩ := AuxNs2796.aux_lem_16389 (aux_lem_15142 hV)
  have h_step_52837 : AuxNs2909 fun o => zmodDef_292 (V o).1 (V o).2 := h_step_32482
  have h_step_12432 : Indep (fun o => zmodDef_292 (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_step_54337 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 aux_sym_4786) hθ₀
    exact_mod_cast this
  set P := (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y (fun o => zmodDef_292 (V o).1 (V o).2) with h_step_45036
  set P' := (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y (fun o => (V o).2) with h_step_4114
  set u := θ • aux_sym_9505 w.A.toAuxStruct53 V with h_step_37092
  have h_step_31551 : aux_sym_34 (fun o => zmodDef_292 (V o).1 (V o).2) P := (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).fix _ h_step_52837
  have h_step_55539 : aux_sym_34 V P := aux_sym_34.mono h_step_31551 fun ω ω' h => by rw [h]
  have h_step_48620 : aux_sym_34 (fun o => (V o).2) P' := (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).fix _ h_step_14372
  have h_step_55960 : aux_sym_34 V P' := aux_sym_34.mono h_step_48620 fun ω ω' h => by rw [h]
  have h_step_41185 : aux_sym_34 V u := (AuxStruct302.aux_sym_8746 (w := w) θ).fix V hV
  have h_step_15214 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => zmodDef_292 (V o).1 (V o).2) (fun o => (V o).2)) =
      aux_sym_9505 w.A.toAuxStruct53 (fun o => zmodDef_292 (V o).1 (V o).2) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) :=
    (aux_sym_9780 h_step_12432).1
  have h_step_45126 : aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (fun o => zmodDef_292 (V o).1 (V o).2) (fun o => (V o).2)) =
      aux_sym_9505 w.A.toAuxStruct53 V := eq_of_zmod_lem_307 V
  have hip := aux_eq_zero_lem_205 (W := w.A.toAuxStruct53) h_step_12432 h_step_31551
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 V =
      aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) := (aux_sym_9780 h_step_7446).1
  have hM : (P ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => id (zmodDef_292 (V o).1 (V o).2))) ⊞₂
      θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (zmodDef_292 (V o).1 (V o).2)) = fun o => zmodDef_292 (V o).1 (V o).2 := rfl
    rw [e, aux_eq_lem_5825, ← aux_sym_7451, ← h_step_15214, h_step_45126, aux_sym_7494]
    rw [← aux_sym_7451, ← h_step_15214, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hip.1, hip.2]
    simp
  show dist (aux_sym_23 w.A.toAuxStruct53 θ (zmodNnrealDef_13 V ((P ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53
      (fun o => id (zmodDef_292 (V o).1 (V o).2))) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)) ⊞₂
      θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1))) (θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have h_step_16401 : zmodNnrealDef_13 V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (AuxStruct302.box (AuxStruct302.aux_sym_8746 (w := w) (2 * θ)) (AuxStruct302.aux_sym_8746 (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1) ⊞₂ (2 * θ) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).2)
      rw [h_step_37092, smul_smul, h_step_41594, aux_sym_7451]
    rw [e]
    exact eq_of_nnreal_lem_395 2 hinj _ V hV h_step_7446 ((AuxStruct302.aux_sym_8746 (w := w) (2 * θ)).fix _ h_step_34811)
      ((AuxStruct302.aux_sym_8746 (w := w) (2 * θ)).fix _ h_step_14372) ((AuxStruct302.aux_sym_8746 (w := w) (2 * θ)).mean _ h_step_34811)
      ((AuxStruct302.aux_sym_8746 (w := w) (2 * θ)).mean _ h_step_14372) rfl
  have h_step_42229 : zmodNnrealDef_13 V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134
        (AuxStruct302.smul (2 : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302))).Y V := rfl
    rw [e]
    exact eq_of_nnreal_lem_395 2 hinj _ V hV h_step_7446 (AuxNs423.aux_sym_10174 _)
      ((AuxStruct302.smul (2 : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)).fix _ h_step_14372) aux_sym_6440.aux_sym_8397
      ((AuxStruct302.smul (2 : ℝ≥0) (AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302)).mean _ h_step_14372) (aux_sym_3680 _).symm
  have h2u : aux_sym_34 V ((2 : ℝ≥0) • u) := (aux_lem_5172 V).1.smul 2 u h_step_41185
  have h_step_18055 : aux_sym_34 V ((2 : ℝ≥0) • P) := (aux_lem_5172 V).1.smul 2 P h_step_55539
  have h_step_1743 : aux_sym_34 V ((2 : ℝ≥0) • P') := (aux_lem_5172 V).1.smul 2 P' h_step_55960
  have aux_sym_1617 : aux_sym_34 V (u ⊞₂ P) := AuxNs5947.aux_sym_459 h_step_41185 h_step_55539
  have hmid := nnreal_eq_lem_44 u P
  have ha : dist (zmodNnrealDef_13 V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (AuxNs355.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← h_step_16401]
    exact dist_le_of_zmod_lem_4 hV aux_sym_1617 h2u
  have hb : dist (zmodNnrealDef_13 V (u ⊞₂ P)) (zmodNnrealDef_13 V ((2 : ℝ≥0) • P)) ≤
      dist (AuxNs355.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact dist_le_of_zmod_lem_4 hV aux_sym_1617 h_step_18055
  have aux_sym_7077 := dist_card_le_of_zmod_lem_2 hT ζ ζ' hζ hζ' hq hQ h_step_49029 _J hV
  have h_step_4260 : dist (zmodNnrealDef_13 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * aux_decl_302 sc 2) := by
    have aux_sym_7858 : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) =
        2 * dist (P ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) (P' ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) := by
      rw [← aux_sym_7451, ← aux_sym_7451, aux_sym_10020.dist_eq_of_nnreal_lem]
      norm_num
    calc dist (zmodNnrealDef_13 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (zmodNnrealDef_13 V ((2 : ℝ≥0) • P)) (zmodNnrealDef_13 V ((2 : ℝ≥0) • P')) := by rw [h_step_42229]
      _ ≤ _ := dist_nnreal_le_of_zmod_lem hV h_step_18055 h_step_1743
      _ = _ := aux_sym_7858
      _ ≤ _ := by linarith
  have hdc := dist_card_le_of_zmod_lem_9 hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * aux_decl_302 sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg aux_sym_4786.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := dist_le_lem_351 hε₁ hε₂ ha hb h_step_4260 hd
  rw [← nnreal_eq_lem_44 u P'] at hsq
  rw [← of_zmod_nnreal_lem_67 h_step_54337 ζ' hV]
  have h_step_26631 : aux_sym_34 V (zmodNnrealDef_13 V (u ⊞₂ P) ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) :=
    AuxNs5947.aux_sym_459 (of_zmod_lem_182 hV aux_sym_1617) (of_zmod_nnreal_lem_89 (w := w) hV θ)
  have huF : aux_sym_34 V ((u ⊞₂ P') ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 (fun o => (V o).1)) :=
    AuxNs5947.aux_sym_459 (AuxNs5947.aux_sym_459 h_step_41185 h_step_55960) (of_zmod_nnreal_lem_89 (w := w) hV θ)
  refine (dist_le_of_nnreal_lem_42 (h_step_26631.aux_lem_32935 hV.1) (huF.aux_lem_32935 hV.1) θ).trans ?_
  refine (dist_lem_19 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have aux_sym_2965 := dist_card_le_of_zmod_lem_3 hθ hT ζ' hζ' hq hQ h_step_49029 _J hV
  have aux_sym_5488 : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    push_cast
    linarith
  refine le_trans ?_ (aux_le_lem_2116 hT (Nat.cast_nonneg _) aux_sym_5488 dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end aux_sym_10207.aux_sym_7357.MeasureZmodNs9
