module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe128
public import Proofs.Measure.MeasureGaloisNumberFieldLe121
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.Measure.MeasureGaloisNumberField110
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem zmod_card_le_lem_15 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) → (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) ≤ aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q (fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))) ⊞₂ aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top))) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₁, c₁, h_step_14193⟩ := aux_sym_10207.AuxNs3964.dist_card_le_lem_8 (L := L) κ (k + κ + 5)
  obtain ⟨c₂, hV⟩ := MeasureGaloisNs111.zmod_log_le_lem_24 (L := L) κ
  obtain ⟨c₃, hN⟩ := aux_sym_10207.AuxNs3964.card_le_lem_311 (L := L) κ
  obtain ⟨c₄, h_step_33908⟩ := AuxNs1747.aux_sym_10919 (L := L)
  refine ⟨k₁, c₁ + c₂ + c₃ + c₄ + k + κ + 20, ?_⟩
  intro E hE ι _ _ m r b c q _ X D H hι hr hb hc h_step_31698 h_step_51285 htop hU
  classical
  haveI := E.w.toExt.aux_lem_6289
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T :=
    (le_self_pow₀ aux_sym_1266 (by omega : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≠ 0)).trans hE.2.1
  have hcR : c₁ + c₂ + c₃ + c₄ + k + κ + 20 ≤ E.aux_sym_2847 := hE.1
  set X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i) := fun i ω j => X i ω j - (((D i ω j).val : ℕ) : ZMod (q i))
  set D'' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun i => E.zmodDef_105 r (D i) (H i) E.top
  set W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun i => E.aux_sym_10502 (D'' i) (X' i)
  set aux_sym_2361 : aux_sym_1797 → ∀ i, aux_sym_8728 E.w.D (q i) := fun ω i => X' i ω
  set AuxStruct54 : aux_sym_1797 → ι → aux_sym_8728 E.w.D (E.P ^ r) := fun ω i => D i ω
  set aux_sym_4554 : aux_sym_1797 → ι → aux_sym_8728 E.w.D (E.auxDef_6353 r) := fun ω i => H i ω
  set aux_sym_7418 : aux_sym_1797 → ι → aux_sym_8728 E.w.D E.top := fun ω i => W i ω
  set h_step_6529 : aux_sym_1797 → ι → aux_sym_8728 E.w.D E.top := fun ω i => D'' i ω
  obtain ⟨aux_sym_9141, h_step_13759, hVc, hres, hiv, h_step_29535, h_step_21151⟩ :=
    hV E (hE.mono (by omega)) m r q X D H hι hr h_step_51285 htop hU
  have h_step_36029 : AuxNs2909 (aux_sym_352 aux_sym_2361 (aux_sym_352 AuxStruct54 aux_sym_4554)) := aux_sym_9141
  have h_step_35108 : AuxNs2909 (aux_sym_352 aux_sym_2361 aux_sym_7418) := h_step_13759
  have hUc : AuxNs2909 (aux_sym_352 h_step_6529 aux_sym_2361) := hVc
  have hJX : E.auxDef_4480 X := aux_sym_1069.aux_sym_9113 (show AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω) (aux_sym_352 AuxStruct54 aux_sym_4554)) from hU)
  have h_step_52312 : E.auxDef_4480 W := aux_sym_1069.aux_sym_10511 h_step_35108
  have h_step_18853 : AuxNs2909 aux_sym_2361 := aux_sym_1069.aux_sym_9113 h_step_36029
  have h_step_18475 : AuxNs2909 (aux_sym_352 AuxStruct54 aux_sym_4554) := aux_sym_1069.aux_sym_10511 h_step_36029
  have h_step_32482 : AuxNs2909 AuxStruct54 := aux_sym_1069.aux_sym_9113 h_step_18475
  have h_step_37137 : AuxNs2909 h_step_6529 := aux_sym_1069.aux_sym_9113 hUc
  have h_step_49468 : ∀ i, AuxNs2909 (X' i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := X')).1 h_step_18853).1 i
  have h_step_34015 : ∀ i, AuxNs2909 (W i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := W)).1 h_step_52312).1 i
  have h_step_38866 : ∀ i, AuxNs2909 (D'' i) := fun i => ((aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := D'')).1 h_step_37137).1 i
  have h_step_41831 : ∀ i, E.AuxNs2627 m (c i) E.top := fun i =>
    h_step_33908 E (hE.mono (by omega)) m (c i) (hc i).1 (hc i).2.1 (hc i).2.2.1 (hc i).2.2.2.1
  have h_step_4035 : ∀ _ : ι, E.AuxNs421 m r E.top := fun i => by
    refine AuxNs3630.aux_lem_20539 E hr ?_
    have h1 := (h_step_51285 i).1
    have h_step_2954 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have h2 : (q i : ℝ) ≤ E.top := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ h_step_2954) (htop i)
    linarith
  have e₁ := h_step_14193 E (hE.mono (by omega)) m r c q (fun _ => E.top) X W hι hc h_step_41831 h_step_31698 h_step_51285 h_step_4035 hJX h_step_52312 hres
  have h_step_32598 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  have h_step_15481 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_2361 (E.finsetDef_88 b q X') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (X' i) (h_step_32598 (hb i)) (hb i).2.2.2.2 (h_step_49468 i)).mono (fun o o' h => congrFun h i)
  have h_step_35558 : AuxNs3846 (E.finsetDef_88 b q X') := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (X' i) (h_step_32598 (hb i)) (hb i).2.2.2.2 (h_step_49468 i)
  have h_step_34098 : aux_sym_4249.aux_sym_1256.aux_sym_34 aux_sym_7418 (E.finsetDef_88 c (fun _ => E.top) W) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (W i) (h_step_32598 (h_step_41831 i)) (h_step_41831 i).2.2.2.2 (h_step_34015 i)).mono (fun o o' h => congrFun h i)
  have hNB : AuxNs3846 (E.finsetDef_88 c (fun _ => E.top) W) := aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
    E.ℛ.aux_sym_3123 (W i) (h_step_32598 (h_step_41831 i)) (h_step_41831 i).2.2.2.2 (h_step_34015 i)
  have h_step_21509 : ∀ i o o', D i o = D i o' → H i o = H i o' → D'' i o = D'' i o' := by
    intro i o o' h1 h2
    funext j
    show E.zmodDef_105 r (D i) (H i) E.top o j = E.zmodDef_105 r (D i) (H i) E.top o' j
    simp only [AuxNs3964.zmodDef_105]
    rw [MeasureGaloisNs145.aux_lem_823 E r (D i) o j, MeasureGaloisNs145.aux_lem_823 E r (D i) o' j, h1, h2]
  have h_step_52777 : aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 AuxStruct54 aux_sym_4554) (E.finsetDef_88 c (fun _ => E.top) D'') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun i _ =>
      (E.ℛ.fix (D'' i) (h_step_32598 (h_step_41831 i)) (h_step_41831 i).2.2.2.2 (h_step_38866 i)).mono (fun o o' h =>
        h_step_21509 i o o' (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h))
  have h_step_8681 : AuxNs3846 (E.finsetDef_88 c (fun _ => E.top) D'') :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun i _ =>
      E.ℛ.aux_sym_3123 (D'' i) (h_step_32598 (h_step_41831 i)) (h_step_41831 i).2.2.2.2 (h_step_38866 i)
  have h_step_17366 : aux_sym_4249.aux_sym_1256.Loc AuxStruct54 := h_step_32482.1
  have h_step_10328 : aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_352 AuxStruct54 aux_sym_4554) (aux_sym_9505 E.w.W AuxStruct54) :=
    (aux_sym_4249.aux_sym_1256.aux_sym_9660 h_step_17366).mono (fun o o' h => congrArg Prod.fst h)
  have h_step_1885 : AuxNs3846 (aux_sym_9505 E.w.W AuxStruct54) := (aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h := E.w.toAuxStruct6) h_step_17366).aux_sym_3123
  have h_step_31539 : aux_sym_4249.aux_sym_1256.Loc aux_sym_2361 := h_step_18853.1
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W aux_sym_2361) := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_31539
  obtain ⟨u', hu', ho', h_step_42491, h_step_10952⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_36029 (1 : ℝ≥0)
  obtain ⟨u'', hu'', h_step_19312, h_step_43814, h_step_12863⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_35108 (1 : ℝ≥0)
  simp only [one_smul] at ho' h_step_42491 h_step_10952 h_step_19312 h_step_12863
  have hKA : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u' (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) :=
    ho'.aux_lem_29127 (h_step_42491 _ h_step_15481) (h_step_10952 _ h_step_1885 h_step_10328)
  have h_step_96 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u' (E.finsetDef_88 c (fun _ => E.top) D'') := h_step_10952 _ h_step_8681 h_step_52777
  have h_step_41356 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W aux_sym_2361) u'' (E.finsetDef_88 c (fun _ => E.top) W) := h_step_12863 _ hNB h_step_34098
  have hν : (Fintype.card ι : ℝ) ≤ E.sc.T :=
    hι.trans ((pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ c₁ + c₂ + c₃ + c₄ + k + κ + 20)).trans hE.2.1)
  have h_step_45126 := aux_sym_10207.AuxNs205.dist_finset_le_of_card_lem_3 E.ℛ (a := c) (X := D'') (X' := W) (Z := aux_sym_2361) hν (by omega)
    (fun i => h_step_32598 (h_step_41831 i)) (fun i => (h_step_41831 i).2.2.2.2) (fun i => (h_step_41831 i).2.2.2.2) hUc h_step_34015
    (by rw [aux_sym_4249.aux_sym_1256.AuxNs2909.H h_step_18853]; exact h_step_29535) (fun _ => 1) (fun _ => Or.inl rfl)
    (fun i z => aux_sym_1850 (E.w.aux_decl_33 1) (z i)) hiv
  have h_step_109 := aux_sym_10207.AuxNs2966.le_of_dist_lem_19 E.S h_step_14899 hu' hu'' ho' h_step_19312 hKA h_step_96 h_step_41356 h_step_45126
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep aux_sym_2361 AuxStruct54 :=
    (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 h_step_36029).mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 _)
      (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10186 _ _)
  have h_step_37854 : aux_sym_6129 (E.finsetDef_88 b q X') (aux_sym_9505 E.w.W AuxStruct54) = 0 := (aux_eq_zero_lem_205 h_step_23585 h_step_15481).2
  have hnA : aux_sym_2804 (E.finsetDef_88 b q X') ≤ E.Z ^ (κ + 1) := hN E (hE.mono (by omega)) m b q X' hι hb h_step_49468
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 E.w.W AuxStruct54) ^ 2 ≤ E.Z ^ (κ + 5) := by
    rw [aux_sym_10207.AuxNs3964.log_card_eq_lem_20 E AuxStruct54 h_step_32482]; exact h_step_21151
  have hnα : aux_sym_2804 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) ≤ E.Z ^ (κ + 3) := by
    have hsq := aux_eq_lem_15214 (E.finsetDef_88 b q X') (aux_sym_9505 E.w.W AuxStruct54)
    rw [h_step_37854] at hsq
    have h0 : 0 ≤ aux_sym_2804 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) := dist_nonneg
    have h_step_17742 : 0 ≤ aux_sym_2804 (E.finsetDef_88 b q X') := dist_nonneg
    have hA2 : aux_sym_2804 (E.finsetDef_88 b q X') ^ 2 ≤ E.Z ^ (2 * κ + 2) := by
      calc aux_sym_2804 (E.finsetDef_88 b q X') ^ 2 ≤ (E.Z ^ (κ + 1)) ^ 2 := pow_le_pow_left₀ h_step_17742 hnA 2
        _ = E.Z ^ (2 * κ + 2) := by ring
    have p1 : E.Z ^ (2 * κ + 2) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have p2 : E.Z ^ (κ + 5) ≤ E.Z ^ (2 * κ + 5) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have aux_sym_838 : 2 * E.Z ^ (2 * κ + 5) ≤ (E.Z ^ (κ + 3)) ^ 2 := by
      have : (E.Z ^ (κ + 3)) ^ 2 = E.Z * E.Z ^ (2 * κ + 5) := by ring
      rw [this]
      have : (0 : ℝ) ≤ E.Z ^ (2 * κ + 5) := by positivity
      nlinarith [E.aux_sym_5516]
    have hle : aux_sym_2804 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) ^ 2 ≤ (E.Z ^ (κ + 3)) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 hle
  have aux_sym_4725 := (abs_le.1 (aux_le_lem_3977 (E.S.aux_sym_27 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54)) (E.S.aux_sym_27 (E.finsetDef_88 c q X))
    (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) W)))).2
  rw [aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442] at aux_sym_4725
  have hm1 : aux_sym_2804 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) *
      dist (E.S.aux_sym_27 (E.finsetDef_88 c q X)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) W)) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα e₁ dist_nonneg (by positivity)
  have he := MeasureGaloisNs145.aux_le_lem_3033 E (j := k + κ + 5) (by omega) hZT
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (by positivity)
  have aux_sym_3668 : aux_sym_2804 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54) * (E.sc.e * E.sc.T ^ 2) ≤
      E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ := mul_le_mul hnα he he0 (by positivity)
  have hfin : E.Z ^ (κ + 3) * (E.Z ^ (k + κ + 5))⁻¹ = (E.Z ^ (k + 2))⁻¹ := by
    rw [show k + κ + 5 = (κ + 3) + (k + 2) by ring, pow_add E.Z (κ + 3) (k + 2)]
    have : E.Z ^ (κ + 3) ≠ 0 := pow_ne_zero _ h_step_1054.ne'
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have h2 : 2 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [show k + 2 = k + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
    have h_step_12450 : E.Z⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.aux_sym_5516])
    have aux_sym_6142 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.2 (pow_pos h_step_1054 k)
    have h_step_283 : (0 : ℝ) ≤ E.Z⁻¹ := inv_nonneg.2 h_step_1054.le
    have hx2 : E.Z⁻¹ * E.Z⁻¹ ≤ 1 / 16 := by nlinarith
    have hx3 := mul_le_mul_of_nonneg_left hx2 aux_sym_6142.le
    nlinarith
  have key : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54)) (E.S.aux_sym_27 (E.finsetDef_88 c q X)) ≤
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 b q X' ⊞₂ aux_sym_9505 E.w.W AuxStruct54)) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) D'')) + (E.Z ^ k)⁻¹ := by
    linarith
  exact key

end aux_sym_10207.AuxNs3964.AuxNs2437

end
