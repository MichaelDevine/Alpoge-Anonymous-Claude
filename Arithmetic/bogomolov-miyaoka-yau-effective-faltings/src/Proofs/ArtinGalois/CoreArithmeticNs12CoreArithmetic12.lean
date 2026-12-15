import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs794

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def core_arithmetic_prop_lem_12 (S : MatrixLinearNs2202 L) (I : Set S.ι) (hI : I.Nonempty) : MatrixLinearNs2202 L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  polynomial_rings_mem_of_has_deriv_deriv_lem i := S.polynomial_rings_mem_of_has_deriv_deriv_lem i.1
  X i := S.X i.1
  matrix_linear_eq_lem_3368 := id
  pos := hI.to_subtype
  prop_fld_1118 _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def core_arithmetic_eq_lem_2602 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (I : Set S.ι) (hI : I.Nonempty) : CoreArithmeticNs3360 F (core_arithmetic_prop_lem_12 S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem artin_galois_prop_lem_946 {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    (h : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (I : Set S.ι) (hI : I.Nonempty) : CoreArithmeticNs1792 b (core_arithmetic_eq_lem_2602 M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  zmod_le_lem_42 i := h.zmod_le_lem_42 i.1
  zmod_le_lem_74 i := h.zmod_le_lem_74 i.1
  val_iff_lem_208 i := h.val_iff_lem_208 i.1
  core_arithmetic_eq_zero_lem_196 i := h.core_arithmetic_eq_zero_lem_196 i.1
  prop_fld_1048 i := h.prop_fld_1048 i.1
  frame i := h.frame i.1

def IsCoreArithmeticEqPred10 {S : MatrixLinearNs2202 L} (I : Set S.ι) (hI : I.Nonempty) (σ : (core_arithmetic_prop_lem_12 S I hI).CoreArithmeticNs3758) : S.CoreArithmeticNs3758 := ⟨σ.1.1, σ.2⟩

theorem inj_eq_lem_342 {S : MatrixLinearNs2202 L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (IsCoreArithmeticEqPred10 I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [IsCoreArithmeticEqPred10] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem sum_mem_lem_134 {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (hC : LinearRecurrenceNs64)
    {g : K} (hg : g ≠ 0) :
    (core_arithmetic_eq_lem_300 k g).artinGaloisDef_748 = ∑ x ∈ (hC.val_fld_6160 k K g hg).toFinset, max 0 (-x.nat_deg_exists_lem g) := by
  unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
  have hs : (core_arithmetic_eq_lem_300 k g).support = (hC.val_fld_6160 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, supp_eq_lem hC.val_fld_6160 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [supp_eq_lem hC.val_fld_6160 hg]

theorem witt_subspace_le_of_sum_lem_6 {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (core_arithmetic_eq_lem_15176 : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 core_arithmetic_eq_lem_15176
      _ = v := one_mul v
  · simp [hp]

theorem artin_galois_iff_lem_186 {b : Valuation Ω ℝ≥0} (hb : CoreArithmeticCountNs L b) (hG : ArtinGaloisNs3152.IsArtinGaloisIffPred86)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : ArtinGaloisNs1820 b w ((u - IsAbelianHeightsLePred24 Ω l)⁻¹) ↔ ArtinGaloisNs1820 b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.abelian_heights_le_lem_6 l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.abelian_heights_le_lem_6 l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [IsAbelianHeightsLePred24] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [IsAbelianHeightsLePred24, sub_eq_add_neg]

end ArtinGaloisNs794

namespace ArtinGaloisNs794

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem matrix_linear_ne_lem_12 (k : ArtinGaloisNs206) (hR : SchemesCurvesNs112) [MatrixLinearNs232 Ω F] {t : Ω} (ht : CoreArithmeticValuesNs L t) (X : Frame Ω F)
    (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) {u : F}
    (hu : ∀ w, ArtinGaloisNs1820 b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.CoreArithmeticNs3758) : u ∈ M.CoreArithmeticNs16 β ∨ u⁻¹ ∈ M.CoreArithmeticNs16 β := by
  have hC : LinearRecurrenceNs64 := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hb : CoreArithmeticCountNs L b.1 := k.artin_galois_eq_lem_106 ht b
  have hV : CoreArithmeticNs1792 b.1 M.toCoreArithmeticNs3360 := hM.toCoreArithmeticNs1792
  have hMod : IsModel X b.1 M := k.coreArithmeticDef_8 ht X hM
  have hK := k.artin_galois_prop_lem_12 ht hM
  let I : Set S.ι := {i | ArtinGaloisNs1820 b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, core_arithmetic_eq_lem_15176⟩ := k.val_fld_790 L Ω F b.1 hb u (ArtinGaloisNs3152.core_arithmetic_eq_lem_23400 hc)
      (hC.artinGaloisDef_748 Ω F u hc).1
    have h0 := (core_arithmetic_eq_lem_15176 (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show ArtinGaloisNs1820 b.1 (M.v i) u by rw [hi]; exact h0⟩
  let coeffAbsSumDef : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - IsAbelianHeightsLePred24 Ω l') < 1 then h.choose else 0
  let schemes_curves_prop_lem_1272 : Finset L := (insert β (insert (S.matrix_linear_eq_lem_3368 β) S.convexMeasureDef_14)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image coeffAbsSumDef
  have := hb.core_arithmetic_eq_lem_294
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset schemes_curves_prop_lem_1272
  have hul : u - IsAbelianHeightsLePred24 Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have val_fld_1682 : ∀ i, M.v i (IsAbelianHeightsLePred24 Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.abelian_heights_le_lem_6 l
  have h_step_hyp_7080 : ∀ i ∈ I, M.v i (u - IsAbelianHeightsLePred24 Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.abelian_heights_le_lem_6 l)
  have hvf : ∀ i, M.v i (u - IsAbelianHeightsLePred24 Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [h_step_hyp_7080 i hi]
    · have hn := (k.val_fld_2446 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - IsAbelianHeightsLePred24 Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - IsAbelianHeightsLePred24 Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ coeffAbsSumDef i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - IsAbelianHeightsLePred24 Ω (coeffAbsSumDef i)) < 1 := by
          simp only [coeffAbsSumDef, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - IsAbelianHeightsLePred24 Ω l = (u - IsAbelianHeightsLePred24 Ω (coeffAbsSumDef i)) + IsAbelianHeightsLePred24 Ω (coeffAbsSumDef i - l) := by
          simp only [IsAbelianHeightsLePred24, map_sub]
          ring
        have e2 : M.v i (IsAbelianHeightsLePred24 Ω (coeffAbsSumDef i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (IsAbelianHeightsLePred24 Ω l) < M.v i u := lt_of_le_of_lt (val_fld_1682 i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - IsAbelianHeightsLePred24 Ω l)⁻¹ with h_step_hyp_24744
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := inv_ne_zero hul
  have h_mem_hyp_4020 : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [h_step_hyp_24744, map_inv₀, h_step_hyp_7080 i hi, inv_one]
  have h_step_hyp_59630 : ∀ i ∈ I, ∀ P : Place L (S.K i), P.nat_deg_exists_lem (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (ArtinGaloisNs1820.combinatorics_graph_eq_lem_6374 (show ArtinGaloisNs1820 b.1 (M.v i) u from hi))
    have hrs : M.red i (u - IsAbelianHeightsLePred24 Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.core_arithmetic_eq_lem_7778 hu1 (val_fld_1682 i), hV.val_iff_lem_208]
    have coeff_ne_zero_of_val_lem : M.red i (u - IsAbelianHeightsLePred24 Ω l) ≠ 0 := (hV.core_arithmetic_iff_lem_1046 (le_of_eq (h_step_hyp_7080 i hi))).1 (h_step_hyp_7080 i hi)
    rw [h_step_hyp_24744, hV.core_arithmetic_ne_zero_lem_542 (h_step_hyp_7080 i hi), P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 coeff_ne_zero_of_val_lem, hrs] at hP
    rw [hrs] at coeff_ne_zero_of_val_lem
    have IsSumExistsPred28 : P.suppSumProdDef 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 IsSumExistsPred28
  have h_step_hyp_58940 : ∀ i ∈ I, ∀ P : Place L (S.K i), P.nat_deg_exists_lem (M.red i f) < 0 →
      (⟨i, P⟩ : S.CoreArithmeticNs3758) ∉ S.convexMeasureDef_14 ∧ (⟨i, P⟩ : S.CoreArithmeticNs3758) ≠ β ∧ (⟨i, P⟩ : S.CoreArithmeticNs3758) ≠ S.matrix_linear_eq_lem_3368 β := by
    intro i hi P hP
    have e := h_step_hyp_59630 i hi P hP
    have core_arithmetic_prop_lem_2620 : ∀ γ ∈ insert β (insert (S.matrix_linear_eq_lem_3368 β) S.convexMeasureDef_14), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => core_arithmetic_prop_lem_2620 _ (by simp [h]) e, fun h => core_arithmetic_prop_lem_2620 _ (by simp [h]) e,
      fun h => core_arithmetic_prop_lem_2620 _ (by simp [h]) e⟩
  let Z := (hC.val_fld_6160 Ω F f core_arithmetic_eq_zero_lem_46).toFinset
  have h_step_hyp_51620 : ∀ i ∈ I, ∀ P : Place L (S.K i), P.nat_deg_exists_lem (M.red i f) < 0 →
      P.nat_deg_exists_lem (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.nat_deg_exists_lem f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := h_step_hyp_58940 i hi P hP
    have h1 := k.MatrixLinearNs108 ht hM ⟨i, P⟩ core_arithmetic_eq_zero_lem_46
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.matrix_linear_eq_of_ideal_lem_72 ⟨i, P⟩ f 1 (by rw [one_smul]; exact h_mem_hyp_4020 i hi)
    rw [one_smul] at h2
    have h_eq_hyp_3362 : S.matrix_linear_eq_lem_3368 ⟨i, P⟩ = ⟨i, P⟩ := S.core_arithmetic_iff_lem_156.1 hn
    have h3 : M.card_le_of_mvpoly_poly_lem_20 ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.nat_deg_exists_lem f else 0 :=
      M.sum_mem_lem_364 hC _ core_arithmetic_eq_zero_lem_46
    have h4 : P.nat_deg_exists_lem (M.red i f) = M.card_le_of_mvpoly_poly_lem_20 ⟨i, P⟩ f := by
      unfold ComplexAnalyticNs64.card_le_of_mvpoly_poly_lem_20
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [ComplexAnalyticNs64.Over, h_eq_hyp_3362, or_self]
  have hbound : ∀ i ∈ I, ∀ P : Place L (S.K i), max 0 (-P.nat_deg_exists_lem (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.nat_deg_exists_lem f) else 0 := by
    intro i hi P
    by_cases hP : P.nat_deg_exists_lem (M.red i f) < 0
    · rw [max_eq_right (by omega), h_step_hyp_51620 i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := h_step_hyp_58940 i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have h_step_hyp_39078 : IsMatrixIffPred b.1 (core_arithmetic_eq_lem_2602 M I hI).v f := by
    intro w
    rw [artin_galois_iff_lem_186 hb k.val_fld_2446 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show ArtinGaloisNs1820 b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have IsPolyCoeffNatDegLePred6 := k.val_fld_6152 L Ω F b.1 (core_arithmetic_prop_lem_12 S I hI) (core_arithmetic_eq_lem_2602 M I hI) hb (artin_galois_prop_lem_946 hV I hI) f h_step_hyp_39078
  have h_step_hyp_60116 : ∀ i : (core_arithmetic_prop_lem_12 S I hI).ι, (core_arithmetic_eq_lem_2602 M I hI).red i f ≠ 0 := fun i =>
    (hV.core_arithmetic_iff_lem_1046 (le_of_eq (h_mem_hyp_4020 i.1 i.2))).1 (h_mem_hyp_4020 i.1 i.2)
  let T := (Finset.univ : Finset (core_arithmetic_prop_lem_12 S I hI).ι).sigma fun i =>
    (hC.val_fld_6160 L ((core_arithmetic_prop_lem_12 S I hI).K i) ((core_arithmetic_eq_lem_2602 M I hI).red i f) (h_step_hyp_60116 i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.nat_deg_exists_lem f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.nat_deg_exists_lem f) else 0 := by
    rw [← sum_mem_lem_134 hC core_arithmetic_eq_zero_lem_46, IsPolyCoeffNatDegLePred6]
    calc ∑ i : (core_arithmetic_prop_lem_12 S I hI).ι, (core_arithmetic_eq_lem_300 L ((core_arithmetic_eq_lem_2602 M I hI).red i f)).artinGaloisDef_748
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = IsCoreArithmeticEqPred10 I hI σ ∧ ¬M.Over x β then max 0 (-x.nat_deg_exists_lem f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [sum_mem_lem_134 hC (h_step_hyp_60116 i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = IsCoreArithmeticEqPred10 I hI σ ∧ ¬M.Over x β then max 0 (-x.nat_deg_exists_lem f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          witt_subspace_le_of_sum_lem_6 T (IsCoreArithmeticEqPred10 I hI) (inj_eq_lem_342 I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.nat_deg_exists_lem f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.suppSumProdDef 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.nat_deg_exists_lem f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.nat_deg_exists_lem f) else 0)
        + if ¬M.Over y β then max 0 (-y.nat_deg_exists_lem f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.nat_deg_exists_lem f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases h_step_hyp_54742 : x ∈ Z
    · have hz := key x h_step_hyp_54742
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.nat_deg_exists_lem f = 0 := by simpa [Z] using h_step_hyp_54742
      exact Or.inr (by omega)
  have h_mem_hyp_1946 : f ∈ M.CoreArithmeticNs16 β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hunit f h_mem_hyp_1946
  have polynomial_rings_eq_lem_148 : IsAbelianHeightsLePred24 Ω l ∈ M.CoreArithmeticNs16 β := M.core_arithmetic_mem_lem_1034 hC hV β (hb.abelian_heights_le_lem_6 l)
  by_cases h0 : M.ev β f = 0
  · right
    have h_mem_hyp_6 : 1 + IsAbelianHeightsLePred24 Ω l * f ∈ M.CoreArithmeticNs16 β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem polynomial_rings_eq_lem_148 h_mem_hyp_1946)
    obtain ⟨-, -, -, h_step_hyp_38134⟩ := hunit _ h_mem_hyp_6
    have h_eventually_hyp_10 : M.ev β (1 + IsAbelianHeightsLePred24 Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + IsAbelianHeightsLePred24 Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.zmod_le_lem_42 _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (val_fld_1682 _) (hvf _)),
          hV.zmod_le_lem_74 _ _ _ (val_fld_1682 _) (hvf _), hV.val_iff_lem_208, hV.ideal_iff_lem_106]
      have IsSumExistsPred28 := (hMod.value β f h_mem_hyp_1946).1
      have h1r : β.2.suppSumProdDef 1 (M.red β.1 f) := (β.2.matrix_linear_iff_lem_4 hC IsSumExistsPred28).1 h0
      have h2 : β.2.suppSumProdDef 1 (M.red β.1 (1 + IsAbelianHeightsLePred24 Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 (β.2.artin_galois_eq_lem_1500 hC.val_fld_270 l) h1r
      exact β.2.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h2
    have hinv := (h_step_hyp_38134.1 (by rw [h_eventually_hyp_10]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + IsAbelianHeightsLePred24 Ω l * f)⁻¹ := by
      have h1 : (u - IsAbelianHeightsLePred24 Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + IsAbelianHeightsLePred24 Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ core_arithmetic_eq_zero_lem_46, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem h_mem_hyp_1946 hinv
  · left
    have hinv := (matrix_linear_eq_of_mvpoly_poly_lem_12.1 h0).2
    rw [h_step_hyp_24744, inv_inv] at hinv
    have e : u = (u - IsAbelianHeightsLePred24 Ω l) + IsAbelianHeightsLePred24 Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv polynomial_rings_eq_lem_148

end ArtinGaloisNs794

theorem ArtinGaloisNs794 : IsMatrixLinearEqPred1940 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : LinearRecurrenceNs64 := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hV : CoreArithmeticNs1792 b.1 M.toCoreArithmeticNs3360 := hM.toCoreArithmeticNs1792
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.core_arithmetic_mem_lem_1034 hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.core_arithmetic_mem_lem_1034 hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact ArtinGaloisNs794.matrix_linear_ne_lem_12 k hR ht X b hM hu hc β

end Arithmetic2.Parshin.CoreArithmeticNs12
