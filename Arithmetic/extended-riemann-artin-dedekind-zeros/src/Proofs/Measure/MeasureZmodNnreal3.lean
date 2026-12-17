module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodDistLe54
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q aux_sym_4692 : ℕ} [NeZero Q₂] [NeZero Q] [NeZero aux_sym_4692]
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)) (y₀ : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692))
    (y₁ : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q)) (A : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q₂)
    (B' : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (Z : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => aux_sym_4692)
    (hU : AuxNs2909 fun o => (A o, (B' o, Z o))) :
    aux_sym_6129 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (y.Y A ⊞₂ y₁.Y (fun o => zmodDef_292 (B' o) (Z o))) = aux_sym_2804 (y.Y A) ^ 2 + aux_sym_6129 (y₀.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') (y₁.Y (fun o => zmodDef_292 (B' o) (Z o))) ∧
      aux_sym_6129 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (y.Y A) = aux_sym_2804 (y.Y A) ^ 2 ∧
      aux_sym_6129 (y.Y (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B')) (y.Y (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)))) = aux_sym_2804 (y.Y (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)))) ^ 2 ∧
      aux_sym_2804 (y.Y (fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)))) = aux_sym_2804 (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := aux_sym_3104.1 hU
  obtain ⟨hB, aux_sym_5944, -⟩ := aux_sym_3104.1 hV
  have h_step_10233 : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) :=
    of_zmod_lem_179 (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : AuxNs2909 fun o => (zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)), (B' o, Z o)) := by
    refine AuxNs2909.aux_lem_15845 hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [zmodDef_292] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := aux_sym_3104.1 hU'
  have h_step_6602 : auxDef_10189 Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have aux_sym_10569 : auxDef_10189 B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have h_step_44423 : auxDef_10189 (fun o => zmodDef_292 (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : aux_sym_34 (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') :=
    (aux_lem_5172 _).1.box _ (_root_.aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_lem_28815 h_step_6602 (y₀.fix Z aux_sym_5944)) _ (_root_.aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_lem_28815 aux_sym_10569 (aux_sym_9660 hB.1))
  have ht : aux_sym_34 (fun o => (B' o, Z o)) (y₁.Y fun o => zmodDef_292 (B' o) (Z o)) :=
    _root_.aux_sym_10207.aux_sym_7357.aux_sym_7504.aux_lem_28815 h_step_44423 (y₁.fix _ h_step_10233)
  have h0 : aux_sym_34 (fun o => (B' o, Z o)) (0 : w.A.M.F) := (aux_lem_5172 _).1.zero
  have aux_sym_4 : AuxNs3846 (y.Y A) := aux_lem_25551 w.A.prod (y.mean A hA)
  have h_step_36853 : AuxNs3846 (y.Y A ⊞₂ y.Y A) := aux_lem_25551 w.A.prod (by rw [aux_sym_6440.aux_eq_lem_2289, y.mean A hA, add_zero])
  have h_step_1248 : AuxNs3846 (y.Y fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o))) := aux_lem_25551 w.A.prod (y.mean _ hA')
  have h_step_10279 : AuxNs3846 ((y.Y fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o))) ⊞₂
      (y.Y fun o => zmodDef_292 (A o) (zmodDef_292 (B' o) (Z o)))) :=
    aux_lem_25551 w.A.prod (by rw [aux_sym_6440.aux_eq_lem_2289, y.mean _ hA', add_zero])
  have aux_sym_5055 := y.fix A hA
  have h_step_34794 := y.fix _ hA'
  refine ⟨?_, ?_, ?_, aux_eq_lem_7095 y _ _ hA' hA⟩
  · rw [(dist_eq_lem_155 hI aux_sym_4 aux_sym_4 h_step_36853 aux_sym_5055 aux_sym_5055 hs ht).2.1, aux_sym_2604]
  · have := (dist_eq_lem_155 hI aux_sym_4 aux_sym_4 h_step_36853 aux_sym_5055 aux_sym_5055 hs h0).2.1
    rwa [aux_sym_4274, aux_sym_876 _ (0 : w.A.M.F), aux_eq_zero_lem_1076, add_zero, aux_sym_2604] at this
  · have := (dist_eq_lem_155 hI' h_step_1248 h_step_1248 h_step_10279 h_step_34794 h_step_34794 hs h0).2.1
    rwa [aux_sym_4274, aux_sym_876 _ (0 : w.A.M.F), aux_eq_zero_lem_1076, add_zero, aux_sym_2604] at this

end aux_sym_10207.AuxNs200.AuxNs6849.AuxNs682
