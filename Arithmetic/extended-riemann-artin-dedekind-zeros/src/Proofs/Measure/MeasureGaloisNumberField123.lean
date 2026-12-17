module
public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Finset.NnrealFinsetListMem

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2230
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964.AuxNs3204

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def optionDef_143 {M : ℕ} (aux_sym_4 aux_sym_6050 : ℕ) : Option (Fin M) → ℕ
  | none => aux_sym_4
  | some _ => aux_sym_6050

instance h_step_45473 {M aux_sym_4 aux_sym_6050 : ℕ} [NeZero aux_sym_4] [NeZero aux_sym_6050] :
    ∀ i : Option (Fin M), NeZero (optionDef_143 (M := M) aux_sym_4 aux_sym_6050 i)
  | none => ‹_›
  | some _ => ‹_›

def optionDef_19 {D : Type} {M aux_sym_4 aux_sym_6050 : ℕ} (U : aux_sym_1797 → aux_sym_8728 D aux_sym_4) (T : Fin M → aux_sym_1797 → aux_sym_8728 D aux_sym_6050) :
    ∀ i : Option (Fin M), aux_sym_1797 → aux_sym_8728 D (optionDef_143 aux_sym_4 aux_sym_6050 i)
  | none => U
  | some k => T k

def auxDef_7755 (D : Type) (M aux_sym_4 aux_sym_6050 : ℕ) :
    (aux_sym_8728 D aux_sym_4 × (Fin M → aux_sym_8728 D aux_sym_6050)) ≃ ∀ i : Option (Fin M), aux_sym_8728 D (optionDef_143 aux_sym_4 aux_sym_6050 i) where
  toFun p i := match i with
    | none => p.1
    | some k => p.2 k
  invFun c := (c none, fun k => c (some k))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ <;> rfl

theorem finset_lem_42 {E : AuxNs3964 L} (F : E.AuxNs6642) {m m' : ℕ} {a b : aux_sym_4209 L}
    (ha : E.AuxNs2627 m a F.q) (hb : E.AuxNs2627 m' b F.q₁) (X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q)
    (h_step_36059 : AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω))) (j : Fin F.M) :
    E.ℛ.aux_sym_3555 a F.q X₀ ⊞₂ aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 k)) =
      (E.ℛ.aux_sym_3555 a F.q X₀ ⊞₂ E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 j)) ⊞₂
        aux_sym_4518 (Finset.univ.erase j) (fun k => E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 k)) := by
  classical
  haveI := F.hq
  haveI := F.hq₁
  haveI : E.w.W.IsDense := E.w.toAuxStruct6.aux_lem_6289
  let a' : Option (Fin F.M) → aux_sym_4209 L := fun i => match i with
    | none => a
    | some _ => b
  let aux_sym_7814 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (optionDef_143 F.q F.q₁ i) := optionDef_19 X₀ F.aux_sym_2741
  have aux_sym_5952 : AuxNs2909 fun ω i => aux_sym_7814 i ω := by
    have h' := aux_lem_17925 h_step_36059 (auxDef_7755 E.w.D F.M F.q F.q₁)
    convert h' using 2 with ω
    funext i
    rcases i with _ | _ <;> rfl
  have hX' := aux_iff_lem_1763.1 aux_sym_5952
  have hx : ∀ i, AuxNs3846 (E.ℛ.aux_sym_3555 (a' i) (optionDef_143 F.q F.q₁ i) (aux_sym_7814 i)) ∧
      aux_sym_34 (aux_sym_7814 i) (E.ℛ.aux_sym_3555 (a' i) (optionDef_143 F.q F.q₁ i) (aux_sym_7814 i)) := by
    intro i
    rcases i with _ | k
    · have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨ha.1, ha.2.1, E.g, E.aux_sym_7415, E.fld_2971, ha.2.2.2.1⟩
      exact ⟨E.ℛ.aux_sym_3123 X₀ hT ha.2.2.2.2 (hX'.1 none), E.ℛ.fix X₀ hT ha.2.2.2.2 (hX'.1 none)⟩
    · have hT : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m' b := ⟨hb.1, hb.2.1, E.g, E.aux_sym_7415, E.fld_2971, hb.2.2.2.1⟩
      exact ⟨E.ℛ.aux_sym_3123 (F.aux_sym_2741 k) hT hb.2.2.2.2 (hX'.1 (some k)),
        E.ℛ.fix (F.aux_sym_2741 k) hT hb.2.2.2.2 (hX'.1 (some k))⟩
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 hX'.2 hx
  have ha0 : E.ℛ.aux_sym_3555 a F.q X₀ ∈ 𝒦 := hmem none
  have aux_sym_989 : ∀ k, E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 k) ∈ 𝒦 := fun k => hmem (some k)
  have hj : j ∉ Finset.univ.erase j := Finset.notMem_erase j _
  have hsplit : aux_sym_4518 Finset.univ (fun k => E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 k)) =
      E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 j) ⊞₂ aux_sym_4518 (Finset.univ.erase j) (fun k => E.ℛ.aux_sym_3555 b F.q₁ (F.aux_sym_2741 k)) := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
    exact eq_of_finset_lem_289 h_step_11735 hj (fun i _ => aux_sym_989 i)
  rw [hsplit]
  exact (AuxNs938.aux_lem_58 h_step_11735 ha0 (aux_sym_989 j) (aux_sym_9833.mem_of_finset_lem_69 h_step_11735 _ (fun i _ => aux_sym_989 i))).symm

end aux_sym_10207.AuxNs3964.AuxNs2230

end
