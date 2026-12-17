module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe244
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Measure.MeasureGaloisNumberField110
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs169
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_445 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r e : ℕ) (a₁ a₀ s₁ s₀ : aux_sym_4209 L) (a b : ν → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (V : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4))
      (T : ν → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e →
      E.AuxNs2627 m a₁ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m a₀ (E.P ^ e * E.Υ ^ 4) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) →
      E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → (∀ z, E.AuxNs2627 m (a z) (E.P ^ e)) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 2) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, V ω, fun z => T z ω)) →
      aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ V ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T))
               (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ V ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hN⟩ := aux_sym_10207.AuxNs3964.card_le_lem_311 (L := L) κ
  obtain ⟨c₂, hR⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8427 (L := L)
  obtain ⟨c₃, hW⟩ := aux_sym_10207.AuxNs3964.aux_le_lem_8171 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + κ + 20, ?_⟩
  intro E hE ν _ _ m r e a₁ a₀ s₁ s₀ a b X V T hν hr aux_sym_8919 ha₁ ha₀ hs₁ hs₀ ha hb hS0 hS2 aux_sym_2784 hU
  classical
  haveI := E.w.toExt.aux_lem_6289
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ aux_sym_1266 (by omega : c₁ + c₂ + c₃ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + k + κ + 20 ≤ E.aux_sym_2847 := hE.1
  have h_step_32598 : ∀ {p : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m p qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m p :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  set aux_sym_7788 : aux_sym_1797 → ν → aux_sym_8728 E.w.D (E.P ^ e) := fun ω z => T z ω with h_step_23726
  have h_step_36029 : AuxNs2909 (aux_sym_352 X (aux_sym_352 V aux_sym_7788)) := hU
  have h_step_35108 : AuxNs2909 (aux_sym_352 X (aux_sym_352 (E.aux_sym_10502 V X) aux_sym_7788)) := aux_sym_1069.aux_lem_17925 hU
    { toFun := fun p => (p.1, fun j => p.2.1 j + (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      invFun := fun p => (p.1, fun j => p.2.1 j - (((p.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h_step_45997 : AuxNs2909 X := aux_sym_1069.aux_sym_9113 h_step_36029
  have h_step_26129 : AuxNs2909 (aux_sym_352 V aux_sym_7788) := aux_sym_1069.aux_sym_10511 h_step_36029
  have h_step_22935 : AuxNs2909 V := aux_sym_1069.aux_sym_9113 h_step_26129
  have h_step_9162 : AuxNs2909 aux_sym_7788 := aux_sym_1069.aux_sym_10511 h_step_26129
  have hTi : ∀ z, AuxNs2909 (T z) := fun z => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := T)).1 h_step_9162).1 z
  have h_step_3478 : AuxNs2909 (aux_sym_352 (E.aux_sym_10502 V X) aux_sym_7788) := aux_sym_1069.aux_sym_10511 h_step_35108
  have h_step_16555 : AuxNs2909 (E.aux_sym_10502 V X) := aux_sym_1069.aux_sym_9113 h_step_3478
  have h_step_5023 : AuxNs2909 (aux_sym_352 X V) :=
    aux_sym_1069.aux_sym_9113 (E := aux_sym_352 X V) (E' := aux_sym_7788) (aux_sym_1069.aux_lem_17925 hU (Equiv.prodAssoc _ _ _).symm)
  have h_step_39105 : AuxNs2909 (aux_sym_352 V X) := aux_sym_1069.aux_lem_17925 h_step_5023 (Equiv.prodComm _ _)
  have aux_sym_6232 : ∀ {p : aux_sym_4209 L}, E.AuxNs2627 m p (E.P ^ e * E.Υ ^ 2) → aux_sym_4249.aux_sym_1256.aux_sym_34 X (E.ℛ.aux_sym_3555 p _ X) :=
    fun hf => E.ℛ.fix X (h_step_32598 hf) hf.2.2.2.2 h_step_45997
  have aux_sym_3082 : ∀ {p : aux_sym_4209 L}, E.AuxNs2627 m p (E.P ^ e * E.Υ ^ 4) → aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 V aux_sym_7788) (E.ℛ.aux_sym_3555 p _ V) :=
    fun hf => (E.ℛ.fix V (h_step_32598 hf) hf.2.2.2.2 h_step_22935).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_50721 : ∀ {p : aux_sym_4209 L}, E.AuxNs2627 m p (E.P ^ e * E.Υ ^ 4) → AuxNs3846 (E.ℛ.aux_sym_3555 p _ V) :=
    fun hf => E.ℛ.aux_sym_3123 V (h_step_32598 hf) hf.2.2.2.2 h_step_22935
  have h_step_48619 : ∀ {p : aux_sym_4209 L}, E.AuxNs2627 m p (E.P ^ e * E.Υ ^ 4) →
      aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 (E.aux_sym_10502 V X) aux_sym_7788) (E.ℛ.aux_sym_3555 p _ (E.aux_sym_10502 V X)) :=
    fun hf => (E.ℛ.fix (E.aux_sym_10502 V X) (h_step_32598 hf) hf.2.2.2.2 h_step_16555).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_7766 : ∀ {p : aux_sym_4209 L}, E.AuxNs2627 m p (E.P ^ e * E.Υ ^ 4) → AuxNs3846 (E.ℛ.aux_sym_3555 p _ (E.aux_sym_10502 V X)) :=
    fun hf => E.ℛ.aux_sym_3123 (E.aux_sym_10502 V X) (h_step_32598 hf) hf.2.2.2.2 h_step_16555
  have h_step_27526 : ∀ {c : ν → aux_sym_4209 L}, (∀ z, E.AuxNs2627 m (c z) (E.P ^ e)) →
      aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 V aux_sym_7788) (E.finsetDef_88 c (fun _ => E.P ^ e) T) :=
    fun hc => aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_step_32598 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_step_15577 : ∀ {c : ν → aux_sym_4209 L}, (∀ z, E.AuxNs2627 m (c z) (E.P ^ e)) →
      aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 (E.aux_sym_10502 V X) aux_sym_7788) (E.finsetDef_88 c (fun _ => E.P ^ e) T) :=
    fun hc => aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun z _ =>
      (E.ℛ.fix (T z) (h_step_32598 (hc z)) (hc z).2.2.2.2 (hTi z)).mono (fun o o' h => congrFun (congrArg Prod.snd h) z)
  have h_step_29534 : ∀ {c : ν → aux_sym_4209 L}, (∀ z, E.AuxNs2627 m (c z) (E.P ^ e)) → AuxNs3846 (E.finsetDef_88 c (fun _ => E.P ^ e) T) :=
    fun hc => aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun z _ =>
      E.ℛ.aux_sym_3123 (T z) (h_step_32598 (hc z)) (hc z).2.2.2.2 (hTi z)
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W X) := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_45997.1
  obtain ⟨u', hu', ho', h_step_42491, h_step_10952⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_36029 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_step_19312, h_step_23798, h_step_12863⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_35108 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_42491 h_step_10952 h_step_19312 h_step_23798 h_step_12863
  have aux_sym_5822 := h_step_12863 _ (h_step_7766 hs₁) (h_step_48619 hs₁)
  have aux_sym_878 := h_step_23798 _ (aux_sym_6232 hs₀)
  have aux_sym_8232 := h_step_12863 _ (h_step_29534 hb) (h_step_15577 hb)
  have h_step_13721 := h_step_10952 _ (h_step_50721 hs₁) (aux_sym_3082 hs₁)
  have h_step_25740 := h_step_42491 _ (aux_sym_6232 hs₀)
  have h_step_37217 := h_step_10952 _ (h_step_29534 hb) (h_step_27526 hb)
  have h_step_23370 := ho'.aux_lem_29127 (ho'.aux_lem_29127 (h_step_42491 _ (aux_sym_6232 ha₁)) (h_step_10952 _ (h_step_50721 ha₀) (aux_sym_3082 ha₀))) (h_step_10952 _ (h_step_29534 ha) (h_step_27526 ha))
  have h_step_6261 := h_step_19312.aux_lem_29127 (h_step_19312.aux_lem_29127 aux_sym_5822 aux_sym_878) aux_sym_8232
  have h_step_34328 := ho'.aux_lem_29127 (ho'.aux_lem_29127 h_step_13721 h_step_25740) h_step_37217
  have h_step_55426 : E.P ^ e * E.Υ ^ 2 * E.Υ ≤ E.P ^ e * E.Υ ^ 4 := by
    have h_step_2954 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne E.Υ)
    calc E.P ^ e * E.Υ ^ 2 * E.Υ = E.P ^ e * E.Υ ^ 3 := by ring
      _ ≤ E.P ^ e * E.Υ ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_2954 (by norm_num))
  have hw1 := (hW E (hE.mono (by omega)) r (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 2) V X h_step_39105 h_step_55426).1
  have h_step_3873 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 V X) o ≠ 1 * E.w.algHomDef_175 1 V o + aux_sym_1850 (E.w.aux_decl_33 1) (X o)) ≤
      E.sc.τ / 8 := by
    have e0 : (fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 V X) o ≠ 1 * E.w.algHomDef_175 1 V o + aux_sym_1850 (E.w.aux_decl_33 1) (X o)) =
        fun o => E.w.algHomDef_175 1 (E.aux_sym_10502 V X) o ≠ E.w.algHomDef_175 1 V o + E.w.algHomDef_175 1 X o := by
      funext o
      rw [one_mul]
    rw [e0]
    refine hw1.trans ?_
    have hτ : 0 ≤ E.sc.τ := E.sc.aux_sym_3445.le
    linarith
  have hH : H X ≤ E.sc.T ^ 2 := by
    rw [aux_sym_4249.aux_sym_1256.AuxNs2909.H h_step_45997, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have h1 := hs₀.2.2.2.2.2
    have aux_sym_9572 : 1 ≤ E.sc.T := le_trans aux_sym_1266 hZT
    nlinarith
  have aux_sym_6653 := aux_sym_10207.AuxNs205.dist_le_lem_210 E.ℛ (by omega) (h_step_32598 hs₁) hs₁.2.2.2.2 hs₁.2.2.2.2 h_step_39105 h_step_16555 hH 1
    (Or.inl rfl) (fun x => aux_sym_1850 (E.w.aux_decl_33 1) x) h_step_3873
  have e₁ : (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T) ⊞₂ aux_sym_9505 E.w.W X =
      E.finsetDef_88 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ aux_sym_9505 E.w.W X)) := by
    rw [aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X), h_step_19312.aux_eq_lem_3409 aux_sym_8232 (h_step_19312.aux_lem_29127 aux_sym_5822 aux_sym_878),
      aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X)), h_step_19312.aux_eq_lem_3409 aux_sym_878 aux_sym_5822]
  have e₂ : (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T) ⊞₂ aux_sym_9505 E.w.W X =
      E.finsetDef_88 b (fun _ => E.P ^ e) T ⊞₂ (E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ aux_sym_9505 E.w.W X)) := by
    rw [aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X), ho'.aux_eq_lem_3409 h_step_37217 (ho'.aux_lem_29127 h_step_13721 h_step_25740),
      aux_sym_7494 (E.ℛ.aux_sym_3555 s₁ _ V), ho'.aux_eq_lem_3409 h_step_25740 h_step_13721]
  have hd : dist ((E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T) ⊞₂ aux_sym_9505 E.w.W X)
      ((E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T) ⊞₂ aux_sym_9505 E.w.W X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    rw [e₁, e₂]
    have h1 := dist_lem_19 (E.finsetDef_88 b (fun _ => E.P ^ e) T) (E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ aux_sym_9505 E.w.W X))
      (E.finsetDef_88 b (fun _ => E.P ^ e) T) (E.ℛ.aux_sym_3555 s₀ _ X ⊞₂ (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ aux_sym_9505 E.w.W X))
    have h2 := dist_lem_19 (E.ℛ.aux_sym_3555 s₀ _ X) (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 V X) ⊞₂ aux_sym_9505 E.w.W X) (E.ℛ.aux_sym_3555 s₀ _ X)
      (E.ℛ.aux_sym_3555 s₁ _ V ⊞₂ aux_sym_9505 E.w.W X)
    simp only [dist_self, zero_add] at h1 h2
    linarith
  have h_step_109 := aux_sym_10207.AuxNs2966.le_of_dist_lem_19 E.S h_step_14899 hu' hu'' ho' h_step_19312 h_step_23370 h_step_34328 h_step_6261 hd
  have hr1 : ∀ {p : aux_sym_4209 L} {qq : ℕ} [NeZero qq] (Y : aux_sym_1797 → aux_sym_8728 E.w.D qq), E.AuxNs2627 m p qq → AuxNs2909 Y →
      aux_sym_2804 (E.ℛ.aux_sym_3555 p qq Y) ≤ E.Z := by
    intro p qq _ Y hf hY
    have h := hR E (hE.mono (by omega)) m qq p Y hf hY
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) h_step_1054.le two_ne_zero).1 h
  have h_step_22535 : aux_sym_2804 (E.finsetDef_88 a (fun _ => E.P ^ e) T) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m a (fun _ => E.P ^ e) T hν ha hTi
  have h_step_10123 : E.Z ≤ E.Z ^ (κ + 1) := le_self_pow₀ aux_sym_1266 (by omega)
  have hnα : aux_sym_2804 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ V ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T) ≤ 3 * E.Z ^ (κ + 1) := by
    have h1 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ V) (E.finsetDef_88 a (fun _ => E.P ^ e) T)
    have h2 := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 (E.ℛ.aux_sym_3555 a₁ _ X) (E.ℛ.aux_sym_3555 a₀ _ V)
    have h3 := hr1 X ha₁ h_step_45997
    have h4 := hr1 V ha₀ h_step_22935
    linarith
  have he := MeasureGaloisNs145.aux_le_lem_3033 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (by positivity)
  have hm : aux_sym_2804 (E.ℛ.aux_sym_3555 a₁ _ X ⊞₂ E.ℛ.aux_sym_3555 a₀ _ V ⊞₂ E.finsetDef_88 a (fun _ => E.P ^ e) T) * (E.sc.e * E.sc.T ^ 2) ≤
      3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_step_1054 k
    have heq : 3 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_step_1054.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_step_1054.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 3 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.aux_sym_5516]
    calc 3 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_step_109, hm.trans hfin]

end aux_sym_10207.AuxNs3964.MeasureGaloisNs169

end
