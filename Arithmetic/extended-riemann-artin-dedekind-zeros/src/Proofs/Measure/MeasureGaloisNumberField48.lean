module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Finset.NnrealFinsetListEq
public import Proofs.Galois.GaloisNumberFieldZmodEq4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460.MeasureGaloisNs162
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : AuxNs3964 L}

def auxDef_9455 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def auxDef_5380 (F : E.AuxNs1635) (j : ℕ) := fun ω => (F.X.aux_sym_81 (j + 1) ω, F.X.V ω, F.X.A ω)

theorem aux_eq_lem_12073 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : aux_sym_9505 E.w.W (auxDef_9455 F C j) = aux_sym_9505 E.w.W (auxDef_5380 F j) := by
  have h1 := aux_sym_141.AuxNs5544.AuxNs4832.aux_lem_10669 F.X j hj
  have h2 := aux_sym_141.AuxNs5544.AuxNs4832.aux_lem_6080 F.X j hj
  have hH := aux_sym_141.AuxNs5544.AuxNs4832.aux_lem_31658 F.X
  apply aux_eq_lem_12077
  · intro ω ω' h
    simp only [auxDef_5380, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have aux_sym_2954 := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have aux_sym_2158 := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [auxDef_9455, Prod.mk.injEq]
    exact ⟨e2.1, aux_sym_2954, aux_sym_2158⟩
  · intro ω ω' h
    simp only [auxDef_9455, Prod.mk.injEq] at h
    have h_step_2429 := h_step_17920 ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at h_step_2429
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, h_step_2429⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [auxDef_5380, Prod.mk.injEq]
    exact e1

theorem finset_lt_lem_14 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hU : AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ (∀ i < F.S.r, aux_sym_9505 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, aux_sym_9505 E.w.W (F.X.H i) ∈ 𝒦) ∧ aux_sym_9505 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, aux_sym_9505 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = aux_sym_9505 E.w.W (F.X.δ j) ⊞₂ aux_sym_9505 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, aux_sym_9505 E.w.W (auxDef_9455 F C j) = aux_sym_4518 (Finset.range (j + 1)) (fun i => aux_sym_9505 E.w.W (F.X.δ i)) ⊞₂
        (aux_sym_4518 (Finset.range F.S.r) (fun i => aux_sym_9505 E.w.W (F.X.H i)) ⊞₂ aux_sym_9505 E.w.W C) :=
  GaloisNumberFieldNs126.finset_lt_lem_10 F C hU hC h_step_17920

theorem finset_lem_30 (F : E.AuxNs1635) {m : ℕ} (C : aux_sym_1797 → Fin m)
    (hU : AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)))
    (h_step_17920 : auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    finsetDef_164 F ⊞₂ finsetDef_405 F C =
      aux_sym_4518 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (auxDef_9455 F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, aux_sym_10051, h_step_16059, h_step_28922⟩ := finset_lt_lem_14 F C hU hC h_step_17920
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.fld_2615 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then aux_sym_9505 E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then aux_sym_9505 E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := NnrealFinsetNs.finset_lem_18 h hd he aux_sym_10051 F.σ F.fld_670 h0
  have eT : finsetDef_164 F = aux_sym_4518 (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [aux_sym_4366.finset_eq_lem_106 h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold finsetDef_164
    refine aux_sym_4366.aux_eq_lem_11186 fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [h_step_16059 j j.isLt]
  have eA : finsetDef_405 F C = (aux_sym_4518 (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • aux_sym_9505 E.w.W C := by
    rw [aux_sym_4366.finset_eq_lem_106 h fun i _ => h.smul _ _ (he i)]
    unfold finsetDef_405
    congr 1
    refine aux_sym_4366.aux_eq_lem_11186 fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine aux_sym_4366.aux_eq_lem_11186 fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [h_step_28922 j hj']
  congr 2
  · exact aux_sym_4366.aux_eq_lem_11186 fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact aux_sym_4366.aux_eq_lem_11186 fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem aux_lt_lem_1064 (F : E.AuxNs1635) :
    ∃ 𝒦 : Set E.w.W.M.F, AuxNs938 𝒦 ∧ (∀ j < F.S.r, aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) ∈ 𝒦) ∧
      aux_sym_9505 E.w.W F.X.V ∈ 𝒦 ∧ aux_sym_9505 E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, aux_sym_9505 E.w.W (auxDef_5380 F j) = aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) ⊞₂ (aux_sym_9505 E.w.W F.X.V ⊞₂ aux_sym_9505 E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, aux_sym_6589, ha⟩ := GaloisNumberFieldNs9.aux_lt_lem_808 F
  refine ⟨𝒦, h, fun j hj => ?_, aux_sym_6589, ha, fun j _ => MeasureGaloisNs136.aux_lem_3350 F j⟩
  rw [MeasureGaloisNs136.aux_eq_lem_2988]
  exact hr j hj

theorem finset_eq_lem_137 (F : E.AuxNs1635) :
    auxDef_2059 F = aux_sym_4518 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (auxDef_5380 F j) := by
  obtain ⟨𝒦, h, hg, aux_sym_6589, ha, hsplit⟩ := aux_lt_lem_1064 F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.fld_2615 j (F.r_eq ▸ hj)
  have hva : aux_sym_9505 E.w.W F.X.V ⊞₂ aux_sym_9505 E.w.W F.X.A ∈ 𝒦 := h.box _ aux_sym_6589 _ ha
  have hG : (aux_sym_4518 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535))
      ∈ 𝒦 := NnrealFinsetNs.aux_mem_lem_868 h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [aux_sym_4366.aux_eq_lem_11186 (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (aux_sym_9505 E.w.W F.X.V ⊞₂ aux_sym_9505 E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), aux_sym_7451],
    aux_sym_4366.aux_sym_8544 h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    NnrealFinsetNs.sum_eq_of_nnreal_finset_lem_12 h hva, Finset.range_eq_Ico, NnrealFinsetNs.sum_eq_lem_900 F.σ F.fld_670 h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold auxDef_2059 AuxNs1635.auxDef_5833 AuxNs3964.finsetDef_11
  rw [← F.r_eq, aux_sym_7451]
  exact h.aux_lem_58 hG (h.smul _ _ aux_sym_6589) (h.smul _ _ ha)

end aux_sym_10207.AuxNs3964.AuxNs6460.MeasureGaloisNs162

end
