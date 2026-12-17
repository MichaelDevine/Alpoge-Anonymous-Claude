module

public import Proofs.Measure.MeasureGaloisNumberField89
public import Proofs.Measure.MeasureGaloisNumberField146
public import Proofs.Measure.MeasurableMeasureGalois7
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

abbrev auxDef_7528 (F : E.AuxNs1635) : Fin F.S.r ⊕ Fin F.S.r → Type :=
  Sum.elim (fun j => aux_sym_8728 E.w.D (F.S.N j)) (fun _ => aux_sym_8728 E.w.D F.S.aux_sym_3030)

instance h_step_46970 (F : E.AuxNs1635) (α : Fin F.S.r ⊕ Fin F.S.r) : Fintype (auxDef_7528 F α) :=
  match α with
  | .inl j => inferInstanceAs (Fintype (aux_sym_8728 E.w.D (F.S.N j)))
  | .inr _ => inferInstanceAs (Fintype (aux_sym_8728 E.w.D F.S.aux_sym_3030))

def auxDef_12520 (F : E.AuxNs1635) : ∀ α, aux_sym_1797 → auxDef_7528 F α
  | .inl j => F.X.X' j
  | .inr i => fun ω => F.X.U ω i

theorem aux_lem_16458 (F : E.AuxNs1635) : AuxNs2909 fun ω α => auxDef_12520 F α ω := by
  have h3 := F.X.aux_lem_18355 F.S.r le_rfl
  obtain ⟨hA, h_step_36681, h_step_23585⟩ := aux_sym_3104.1 h3
  obtain ⟨_, hU, _⟩ := aux_sym_3104.1 h_step_36681
  have h_step_29347 : aux_sym_4249.aux_sym_1256.Indep (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U :=
    aux_sym_4249.aux_sym_1256.Indep.mono h_step_23585 (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)
  have h2 : AuxNs2909 (aux_sym_352 (fun ω (i : Fin F.S.r) => F.X.X' i ω) F.X.U) := aux_sym_3104.2 ⟨hA, hU, h_step_29347⟩
  have h := aux_sym_1069.aux_lem_17925 h2 (Equiv.sumPiEquivProdPi (auxDef_7528 F)).symm
  convert h using 1
  funext ω α
  cases α <;> rfl

theorem flat (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ (∀ i < F.S.r, auxDef_8770 F i ∈ 𝒦) ∧ F.finsetDef_305 ∈ 𝒦 := by
  refine ⟨0, fun E _ F => ?_⟩
  have hU := aux_lem_16458 F
  obtain ⟨h_step_4069, h_step_23585⟩ := aux_iff_lem_1763.1 hU
  have hL := h_step_23585.1
  have hm' : 1 ≤ F.m' := F.fld_1701.trans F.aux_sym_2600
  have hT : ∀ i : ℕ, AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m' (F.e i) := fun i =>
    AuxNs2492.aux_lem_33213 E ⟨hm', F.fld_2649, F.fld_2145, AuxNs2764.AuxNs1879.aux_lem_20776 F i, F.fld_755⟩
  let x : Fin F.S.r ⊕ Fin F.S.r → E.w.W.M.F :=
    Sum.elim (fun j => aux_sym_9505 E.w.W (F.X.X' j)) (fun i => E.ℛ.aux_sym_3555 (F.e i) F.S.aux_sym_3030 (fun ω => F.X.U ω i))
  have hx : ∀ α, AuxNs3846 (x α) ∧ aux_sym_34 (auxDef_12520 F α) (x α) := by
    rintro (j | i)
    · exact ⟨aux_lem_13361 (hL (Sum.inl j)), aux_sym_9660 (hL (Sum.inl j))⟩
    · exact ⟨E.ℛ.aux_sym_3123 (fun ω => F.X.U ω i) (hT i) F.fld_755 (h_step_4069 (Sum.inr i)),
        E.ℛ.fix (fun ω => F.X.U ω i) (hT i) F.fld_755 (h_step_4069 (Sum.inr i))⟩
  have : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := E.w.W) h_step_23585 hx
  refine ⟨𝒦, h_step_11735, fun i hi => ?_, ?_⟩
  · unfold auxDef_8770
    rw [dif_pos hi]
    exact hmem (Sum.inr ⟨i, hi⟩)
  · unfold AuxNs3964.AuxNs1635.finsetDef_305
    exact h_step_11735.aux_mem_lem_868 fun j _ => h_step_11735.smul _ _ (hmem (Sum.inl j))

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end
