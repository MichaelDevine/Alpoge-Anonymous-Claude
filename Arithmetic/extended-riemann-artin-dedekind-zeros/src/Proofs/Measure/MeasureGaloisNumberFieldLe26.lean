module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero12
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Measure.MeasureGaloisNumberField110
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.LinearMap.LinearMapZmodFilterIff
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_nnreal_le_lem_39 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) {Γ : Type} [Fintype Γ] (V : aux_sym_1797 → Γ) (s : ℝ≥0),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → Real.log (Fintype.card Γ) ≤ E.Z ^ κ → s ≤ 1 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) → AuxNs2909 (fun ω => ((fun i => X i ω), V ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X ⊞₂ aux_sym_9505 E.w.W V)) (E.S.aux_sym_27 (E.finsetDef_88 c q X ⊞₂ s • aux_sym_9505 E.w.W V)) ≤
        ∑ i, sumDef_210 m (c i) + s * Real.log (Fintype.card Γ) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hmono⟩ := card_sum_le_lem_48 (L := L) κ k
  refine ⟨k', c, ?_⟩
  intro E hE ι _ _ m r b c' q _ X Γ _ V s hι hr h_step_51006 _hs hb hc h_step_31698 h_step_51285 htop hU
  classical
  set aux_sym_1042 : aux_sym_1797 → ∀ i, aux_sym_8728 E.w.D (q i) := fun o i => X i o with h_step_10031
  set A := E.finsetDef_88 b q X with hA
  set C := E.finsetDef_88 c' q X with hC
  set F := aux_sym_9505 E.w.W V with hF
  have aux_sym_5952 : E.auxDef_4480 X := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 hU
  have h_step_7688 := hmono E hE m r b c' q X hι hr hb hc h_step_31698 h_step_51285 htop aux_sym_5952
  have h_step_9001 := aux_sym_4249.aux_sym_1256.AuxNs1767.aux_lem_5798 hU
  have h_step_23585 := aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 hU
  have h_step_10872 : aux_sym_4249.aux_sym_1256.Loc V := (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hU).1
  have h_step_33693 : ∀ i, AuxNs2909 (X i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X)).1 aux_sym_5952).1 i
  have h_step_32598 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  have h_step_15481 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_1042 A := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_step_32598 (hb i)) (hb i).2.2.2.2 (h_step_33693 i)).mono (fun o o' h => congrFun h i)
  have h_step_4042 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_1042 C := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
    (E.ℛ.fix (X i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_33693 i)).mono (fun o o' h => congrFun h i)
  have h_step_35558 : AuxNs3846 A := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (X i) (h_step_32598 (hb i)) (hb i).2.2.2.2 (h_step_33693 i)
  have h_step_23429 : AuxNs3846 C := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (X i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_33693 i)
  have h_step_10659 : aux_sym_4249.aux_sym_1256.aux_sym_34 V F := aux_sym_4249.aux_sym_1256.aux_sym_9660 h_step_10872
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 F := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_10872
  have h_step_45346 : AuxNs3846 F := h_step_14899.aux_sym_3123
  have h_step_26654 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (s • F) := h_step_14899.smul s
  obtain ⟨u1, hu1, h_step_6791, h_step_16380, h_step_36415⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_9001 (1 : ℝ≥0)
  obtain ⟨aux_sym_8753, hu2, h_step_38745, h_step_29500, h_step_21257⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_9001 s
  simp only [one_smul] at h_step_6791 h_step_16380 h_step_36415
  have h_step_29942 : aux_sym_6440.AuxNs5301 F u1 A := h_step_36415 A h_step_35558 h_step_15481
  have h_step_29373 : aux_sym_6440.AuxNs5301 F u1 C := h_step_36415 C h_step_23429 h_step_4042
  have h_step_7541 : aux_sym_6440.AuxNs5301 F u1 (s • F) := h_step_6791.aux_sym_5039 h_step_6791.aux_sym_5519 s
  have h_step_28760 : aux_sym_6440.AuxNs5301 (s • F) aux_sym_8753 A := h_step_21257 A h_step_35558 h_step_15481
  have h_step_50694 : aux_sym_6440.AuxNs5301 (s • F) aux_sym_8753 C := h_step_21257 C h_step_23429 h_step_4042
  have h_step_15441 : aux_sym_6440.AuxNs5301 (s • F) aux_sym_8753 F := h_step_29500 F h_step_10659
  have h_step_9696 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_14899 hu1 h_step_6791 h_step_29942
  have h_step_47751 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_14899 hu1 h_step_6791 h_step_29373
  have h_step_45961 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_14899 hu1 h_step_6791 h_step_7541
  have h_step_21366 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_26654 hu2 h_step_38745 h_step_28760
  have h_step_31532 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_26654 hu2 h_step_38745 h_step_50694
  have h_step_24180 := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_26654 hu2 h_step_38745 h_step_15441
  have h_step_33471 := aux_sym_10207.AuxNs2966.aux_lem_13213 E.S h_step_14899 hu1 h_step_6791
  have h_step_4870 := aux_sym_10207.AuxNs2966.aux_lem_13213 E.S h_step_26654 hu2 h_step_38745
  have hz : ∀ {Y : E.w.W.M.F}, aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_1042 Y → AuxNs3846 Y → aux_sym_6129 Y F = 0 := by
    intro Y hY h_step_11863
    have h2 := aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_eq_lem_13979 E.w.toAuxStruct6 h_step_23585 (a := Y) (a' := 0) (b := 0) (b' := F)
      ⟨hY, h_step_11863⟩ (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 aux_sym_1042)
      (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 V) ⟨h_step_10659, h_step_45346⟩
    simpa using h2
  have hH : aux_sym_2804 F ^ 2 = Real.log (Fintype.card Γ) := by
    rw [aux_sym_4249.aux_sym_1256.aux_eq_lem_12804 h_step_10872, aux_sym_4249.aux_sym_1256.AuxNs2909.H (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hU)]
  have aux_sym_10311 : aux_sym_6129 (E.S.aux_sym_27 C) (E.S.aux_sym_27 F) = 0 := by rw [h_step_47751.2.1]; exact hz h_step_4042 h_step_23429
  have aux_sym_519 : aux_sym_6129 (E.S.aux_sym_27 A) (E.S.aux_sym_27 (s • F)) = 0 := by
    rw [h_step_21366.2.1, aux_sym_10020.eq_of_nnreal_lem_359, hz h_step_15481 h_step_35558, mul_zero]
  have aux_sym_10316 : aux_sym_6129 (E.S.aux_sym_27 F) (E.S.aux_sym_27 (s • F)) = s * Real.log (Fintype.card Γ) := by
    rw [h_step_24180.2.1, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_2604, hH]
  have e1 : aux_sym_6129 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 C ⊞₂ E.S.aux_sym_27 (s • F)) =
      aux_sym_6129 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 C) + aux_sym_6129 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 (s • F)) :=
    h_step_4870.aux_lem_27896 h_step_31532.1 (h_step_4870.aux_lem_29127 h_step_21366.1 h_step_24180.1)
  have e2 : aux_sym_6129 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) = aux_sym_6129 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A) + aux_sym_6129 (E.S.aux_sym_27 C) (E.S.aux_sym_27 F) :=
    h_step_33471.aux_lem_27896 h_step_9696.1 h_step_47751.1
  have aux_sym_7858 : aux_sym_6129 (E.S.aux_sym_27 (s • F)) (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) =
      aux_sym_6129 (E.S.aux_sym_27 (s • F)) (E.S.aux_sym_27 A) + aux_sym_6129 (E.S.aux_sym_27 (s • F)) (E.S.aux_sym_27 F) :=
    h_step_33471.aux_lem_27896 h_step_9696.1 h_step_45961.1
  rw [h_step_9696.2.2, h_step_31532.2.2, e1, aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 C), e2,
    aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 A ⊞₂ E.S.aux_sym_27 F) (E.S.aux_sym_27 (s • F)), aux_sym_7858, aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 C) (E.S.aux_sym_27 A),
    aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 (s • F)) (E.S.aux_sym_27 A), aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 (s • F)) (E.S.aux_sym_27 F), aux_sym_10311, aux_sym_519, aux_sym_10316]
  linarith

end aux_sym_10207.AuxNs3964

end
