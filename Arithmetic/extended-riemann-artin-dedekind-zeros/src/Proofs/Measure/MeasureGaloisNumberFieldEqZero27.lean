module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldEq65
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero24
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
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
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

set_option maxHeartbeats 800000 in
theorem matrix_det_eq_zero_lem_8 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (G : Matrix ι ι ℤ)
      (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_55642 i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)) (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → (∀ i, E.AuxNs2627 m (c i) E.top) →
      (∀ i, E.P ^ r ∣ aux_sym_4611 i) → (∀ i, E.P ^ r ∣ h_step_55642 i) → (∀ i, h_step_55642 i * E.Υ ≤ aux_sym_4611 i) → (∀ i, aux_sym_4611 i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 (fun i => aux_sym_840 (X i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D))
               (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (matrixZmodSumDef_2 E G (aux_sym_1173 E G r D H) (fun i => aux_sym_840 (X i) (D i))))) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 (fun i => aux_sym_840 (X i) (D i)) ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (aux_sym_1173 E G r D H))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hV⟩ := MeasureGaloisNs8.matrix_det_eq_zero_lem_13 (L := L) κ
  obtain ⟨c₂, hN⟩ := aux_sym_10207.AuxNs3964.card_le_lem_311 (L := L) κ
  refine ⟨c₁ + c₂ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r a c s G aux_sym_4611 h_step_55642 _ _ X D H hι hr aux_sym_3145 aux_sym_6395 ha hs hc h_step_43411 h_step_49761 hDX h_step_22204 hU
  classical
  haveI := E.w.toExt.aux_lem_6289
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ aux_sym_1266 (by omega : c₁ + c₂ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + k + κ + 20 ≤ E.aux_sym_2847 := hE.1
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    have hh : (r : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := (hr.trans h_step_18467).trans (Nat.le_ceil _)
    exact_mod_cast hh
  set X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i) := fun i => aux_sym_840 (X i) (D i) with hX'
  set D'' : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top := aux_sym_1173 E G r D H with h_step_24322
  set W : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top := matrixZmodSumDef_2 E G D'' X' with hW
  set aux_sym_2361 : aux_sym_1797 → ∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i) := fun ω i => X' i ω
  set AuxStruct54 : aux_sym_1797 → ∀ i, aux_sym_8728 E.w.D (h_step_55642 i) := fun ω i => D i ω
  set aux_sym_4554 : aux_sym_1797 → ι → aux_sym_8728 E.w.D (E.auxDef_6353 r) := fun ω i => H i ω
  set aux_sym_7418 : aux_sym_1797 → ι → aux_sym_8728 E.w.D E.top := fun ω i => W i ω
  set h_step_6529 : aux_sym_1797 → ι → aux_sym_8728 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨hM1, hM2, hM3, h_step_35330⟩ := of_matrix_det_lem_18 E G r X D H h_step_32667 h_step_49761 aux_sym_6395 hU
  obtain ⟨hVc, hiv, h_step_29535⟩ :=
    hV E (hE.mono (by omega)) r G aux_sym_4611 h_step_55642 X D H hι hr aux_sym_3145 aux_sym_6395 h_step_43411 h_step_49761 hDX h_step_22204 hU
  have h_step_36029 : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 AuxStruct54 aux_sym_4554)) := hM3
  have h_step_35108 : AuxNs2909 (aux_sym_352 aux_sym_2361 aux_sym_7418) := h_step_35330
  have hUc : AuxNs2909 (aux_sym_352 h_step_6529 aux_sym_2361) := hVc
  have h_step_52312 : E.auxDef_4480 W := hM2
  have h_step_18853 : AuxNs2909 aux_sym_2361 := aux_sym_1069.aux_sym_9113 h_step_36029
  have h_step_18475 : AuxNs2909 (aux_sym_352 AuxStruct54 aux_sym_4554) := aux_sym_1069.aux_sym_10511 h_step_36029
  have h_step_32482 : AuxNs2909 AuxStruct54 := aux_sym_1069.aux_sym_9113 h_step_18475
  have h_step_37137 : AuxNs2909 h_step_6529 := aux_sym_1069.aux_sym_9113 hUc
  have h_step_49468 : ∀ i, AuxNs2909 (X' i) := hM1
  have h_step_34015 : ∀ i, AuxNs2909 (W i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := W)).1 h_step_52312).1 i
  have h_step_44711 : ∀ i, AuxNs2909 (D i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := D)).1 h_step_32482).1 i
  have h_step_38866 : ∀ i, AuxNs2909 (D'' i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := D'')).1 h_step_37137).1 i
  have h_step_32598 : ∀ {b : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m b qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m b :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  have h_step_15481 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_2361 (E.finsetDef_88 a aux_sym_4611 X') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_step_32598 (ha i)) (ha i).2.2.2.2 (h_step_49468 i)).mono (fun o o' h => congrFun h i)
  have h_step_43600 : aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 AuxStruct54 aux_sym_4554) (E.finsetDef_88 (fun _ => s) h_step_55642 D) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (D i) (h_step_32598 (hs i)) (hs i).2.2.2.2 (h_step_44711 i)).mono (fun o o' h => congrArg (fun p => p.1 i) h)
  have h_step_44574 : AuxNs3846 (E.finsetDef_88 (fun _ => s) h_step_55642 D) := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (D i) (h_step_32598 (hs i)) (hs i).2.2.2.2 (h_step_44711 i)
  have h_step_34098 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_7418 (E.finsetDef_88 c (fun _ => E.top) W) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_34015 i)).mono (fun o o' h => congrFun h i)
  have hNB : AuxNs3846 (E.finsetDef_88 c (fun _ => E.top) W) := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (W i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_34015 i)
  have h_step_21509 : ∀ i o o', (∀ l, D l o = D l o') → (∀ l, H l o = H l o') → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    have hres : ∀ l, E.aux_sym_81 r (D l) o = E.aux_sym_81 r (D l) o' := fun l => by
      funext j
      rw [MeasureGaloisNs145.aux_lem_823, MeasureGaloisNs145.aux_lem_823, h1 l]
    show aux_sym_1173 E G r D H i o = aux_sym_1173 E G r D H i o'
    funext j
    simp only [aux_sym_1173, AuxNs3964.matrixSumDef_18, hres, h2 i]
  have h_step_52777 : aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 AuxStruct54 aux_sym_4554) (E.finsetDef_88 c (fun _ => E.top) D'') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_38866 i)).mono (fun o o' h =>
        h_step_21509 i o o' (fun l => congrArg (fun p => p.1 l) h) (fun l => congrArg (fun p => p.2 l) h))
  have h_step_8681 : AuxNs3846 (E.finsetDef_88 c (fun _ => E.top) D'') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
      E.ℛ.aux_sym_3123 (D'' i) (h_step_32598 (hc i)) (hc i).2.2.2.2 (h_step_38866 i)
  have h_step_31539 : aux_sym_4249.aux_sym_1256.Loc aux_sym_2361 := h_step_18853.1
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W aux_sym_2361) := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_31539
  obtain ⟨u', hu', ho', h_step_42491, h_step_10952⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_36029 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_step_19312, h_step_43814, h_step_12863⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_35108 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_42491 h_step_10952 h_step_19312 h_step_12863
  have hKA : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u' (E.finsetDef_88 a aux_sym_4611 X' ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D) :=
    ho'.aux_lem_29127 (h_step_42491 _ h_step_15481) (h_step_10952 _ h_step_44574 h_step_43600)
  have h_step_96 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u' (E.finsetDef_88 c (fun _ => E.top) D'') := h_step_10952 _ h_step_8681 h_step_52777
  have h_step_41356 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u'' (E.finsetDef_88 c (fun _ => E.top) W) := h_step_12863 _ hNB h_step_34098
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ c₁ + c₂ + k + κ + 20)).trans hE.2.1)
  have h_step_45126 := aux_sym_10207.AuxNs205.dist_finset_le_of_card_lem_3 E.ℛ (a := c) (X := D'') (X' := W) (Z := aux_sym_2361) hν (by omega)
    (fun i => h_step_32598 (hc i)) (fun i => (hc i).2.2.2.2) (fun i => (hc i).2.2.2.2) hUc h_step_34015
    (by rw [aux_sym_4249.aux_sym_1256.AuxNs2909.H h_step_18853]; exact h_step_29535) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => ∑ l, (G i l : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (z l)) hiv
  have h_step_109 := aux_sym_10207.AuxNs2966.le_of_dist_lem_19 E.S h_step_14899 hu' hu'' ho' h_step_19312 hKA h_step_96 h_step_41356 h_step_45126
  have hnA : aux_sym_2804 (E.finsetDef_88 a aux_sym_4611 X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m a aux_sym_4611 X' hι ha h_step_49468
  have hnS : aux_sym_2804 (E.finsetDef_88 (fun _ => s) h_step_55642 D) ≤ E.Z ^ (κ + 1) :=
    hN E (hE.mono (by omega)) m (fun _ => s) h_step_55642 D hι hs h_step_44711
  have hnα : aux_sym_2804 (E.finsetDef_88 a aux_sym_4611 X' ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D) ≤ 2 * E.Z ^ (κ + 1) :=
    (aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_le_lem_1798 _ _).trans (by linarith)
  have he := MeasureGaloisNs145.aux_le_lem_3033 E (j := k + κ + 3) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (by positivity)
  have hm : aux_sym_2804 (E.finsetDef_88 a aux_sym_4611 X' ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D) * (E.sc.e * E.sc.T ^ 2) ≤
      2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hB : 0 < E.Z ^ k := pow_pos h_step_1054 k
    have heq : 2 * E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 3))⁻¹ = 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ := by
      rw [show k + κ + 3 = (κ + 1) + k + 2 by ring, pow_add, pow_add]
      have hA : E.Z ^ (κ + 1) ≠ 0 := pow_ne_zero _ h_step_1054.ne'
      have hB' : E.Z ^ k ≠ 0 := hB.ne'
      have hC : E.Z ^ 2 ≠ 0 := pow_ne_zero _ h_step_1054.ne'
      field_simp
      ring
    rw [heq]
    have h2 : 2 / E.Z ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [E.aux_sym_5516]
    calc 2 / E.Z ^ 2 * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 hB.le)
      _ = (E.Z ^ k)⁻¹ := one_mul _
  linarith [h_step_109, hm.trans hfin]

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
