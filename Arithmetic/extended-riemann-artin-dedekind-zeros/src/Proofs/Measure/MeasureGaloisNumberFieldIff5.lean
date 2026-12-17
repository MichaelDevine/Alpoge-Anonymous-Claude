module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Finset.NnrealFinsetListEq
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureIntegralGalois8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.MeasureGaloisNs136
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

theorem aux_iff_lem_1060 (F : E.AuxNs1635) (k : ℕ) (ω ω' : aux_sym_1797) :
    E.aux_sym_81 k F.X.aux_sym_1535 ω = E.aux_sym_81 k F.X.aux_sym_1535 ω' ↔ F.X.aux_sym_81 k ω = F.X.aux_sym_81 k ω' := by
  have hP : F.S.P = E.P := F.aux_sym_5281
  simp only [AuxNs3964.aux_sym_81, aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_81, aux_sym_141.AuxNs5544.zmodDef_91, funext_iff, zmodDef_268,
    AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834, Int.cast_natCast]
  refine forall_congr' fun c => ?_
  rw [ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff', hP]

theorem aux_eq_lem_2988 (F : E.AuxNs1635) (k : ℕ) : aux_sym_9505 E.w.W (E.aux_sym_81 k F.X.aux_sym_1535) = aux_sym_9505 E.w.W (F.X.aux_sym_81 k) :=
  aux_eq_lem_12077 (fun ω ω' h => (aux_iff_lem_1060 F k ω ω').2 h) (fun ω ω' h => (aux_iff_lem_1060 F k ω ω').1 h)

theorem aux_lem_3350 (F : E.AuxNs1635) (j : ℕ) :
    aux_sym_9505 E.w.W (fun ω => (F.X.aux_sym_81 (j + 1) ω, F.X.V ω, F.X.A ω)) =
      aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) ⊞₂ (aux_sym_9505 E.w.W F.X.V ⊞₂ aux_sym_9505 E.w.W F.X.A) := by
  have hu := F.X.aux_sym_4795
  obtain ⟨-, h_step_6601, hI⟩ := (aux_sym_3104 (E := F.X.aux_sym_1535) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω))).1 hu
  obtain ⟨-, -, hI'⟩ := (aux_sym_3104 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω))).1 h_step_6601
  have h1 : aux_sym_4249.aux_sym_1256.Indep (F.X.aux_sym_81 (j + 1)) (fun ω => (F.X.V ω, F.X.A ω)) := by
    refine hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · simp only [aux_sym_141.AuxNs5544.AuxNs4832.aux_sym_81, h]
    · simp only [Prod.mk.injEq] at h
      simp only [h.1, h.2.1]
  have h2 : aux_sym_4249.aux_sym_1256.Indep F.X.V F.X.A := hI'.mono (fun ω ω' h => h) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    exact h.1)
  rw [aux_eq_lem_2988 F (j + 1), ← (aux_sym_9780 h2).1, ← (aux_sym_9780 h1).1]

theorem aux_mem_lem_1835 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ i, Fintype (Γ i)]
    {X : ∀ i, aux_sym_1797 → Γ i} (hX : AuxNs2909 (fun o i => X i o)) :
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ ∀ i, aux_sym_9505 E.w.W (X i) ∈ 𝒦 := by
  have : E.w.W.IsDense := Ext.aux_lem_6289 _
  obtain ⟨hU, hI⟩ := aux_iff_lem_1763.1 hX
  obtain ⟨𝒦, h, hx, -⟩ := aux_mem_lem_1470 (W := E.w.W) hI (x := fun i => aux_sym_9505 E.w.W (X i))
    fun i => ⟨aux_lem_13361 (hU i).1, aux_sym_9660 (hU i).1⟩
  exact ⟨𝒦, h, hx⟩

end aux_sym_10207.AuxNs3964.AuxNs6460.MeasureGaloisNs136

end
