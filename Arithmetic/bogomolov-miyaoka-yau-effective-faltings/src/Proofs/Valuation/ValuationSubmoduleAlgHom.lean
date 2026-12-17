import Proofs.IntermediateField.IntermediateFieldValuationDerivation32
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.AuxNs395

open Module AuxNs6291
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω}

theorem aux_lem_25010 (hK : AuxStruct41) (hB : AuxNs311 L t) (X : Frame Ω F) (b : aux_sym_3292 L t) {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (hM : AuxNs4937 b.1 M) {q : F} (hq : q ∈ X.R 2 0) {β : S.aux_sym_10325} {x : aux_sym_9762 Ω F}
    (hx : M.Over x β) : x.aux_decl_218 0 (q * M.gen X β ^ 2) := by
  by_cases aux_sym_2439 : q = 0
  · subst aux_sym_2439
    rw [zero_mul]
    exact Or.inl rfl
  have h := (hK.form.fld_2117 L Ω F t hB X b S M hM β 2 q).2.2.1 aux_sym_2439 x hx
  have hL := (hK.aux_sym_5632.aux_sym_3971 Ω F _ q).mp hq x
  refine Or.inr ?_
  rw [show M.gen X β ^ 2 = M.gen X β ^ (2 : ℤ) by norm_num, h]
  rcases hL with h0 | h1
  · exact absurd h0 aux_sym_2439
  · simp at h1
    omega

theorem finsupp_sum_eq_of_finset_lem_9 {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (s : Finset (aux_sym_9762 k K)) :
    (∑ P ∈ s, Finsupp.single P (1 : ℤ) : AuxNs84 k K).aux_sym_377 = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [AuxNs84.aux_sym_377]
  | insert P s hP ih =>
    rw [Finset.sum_insert hP, AuxNs84.aux_lem_25787, ih, Finset.card_insert_of_notMem hP]
    simp [AuxNs84.aux_sym_377, Finsupp.sum_single_index]
    ring

theorem aux_lem_17857 (hK : AuxStruct41) (hB : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (X : Frame Ω F) (b : aux_sym_3292 L t)
    {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} (hM : AuxNs6188 X b.1 M) (T : ∀ i, Finset (aux_sym_9762 L (S.K i)))
    (hT : ∀ i, ∀ P ∈ T i, (⟨i, P⟩ : S.aux_sym_10325) ∉ S.aux_decl_114) (hcard : ∀ i, 2 * S.d i < (T i).card)
    (y : S.aux_sym_10325 → aux_sym_9762 Ω F) (hy : ∀ β ∈ Finset.univ.sigma T, M.sp (y β) = β) {q : F} (hq : q ∈ X.R 2 0) :
    aux_sym_5384 X 2 b.1 q ≤ (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) := by
  have hC := hK.aux_sym_5632
  have hpre := hM.pre
  have := S.pos
  set m := (Finset.univ.sigma T).sup fun β => b.1 ((y β).val (q * M.gen X β ^ 2)) with hm
  have aux_sym_7077 := (hK.form.aux_sym_5384 L Ω F t hB X b S M hpre 2 (by norm_num) q hq).2
  by_contra hlt
  rw [not_le, aux_sym_7077] at hlt
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => M.aux_sym_4658 X 2 i q
  rw [hi] at hlt
  obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ (2 : ℤ))
  have h_step_41242 : M.aux_sym_4658 X 2 i q = b.1 c := hc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [h_step_41242, map_zero] at hlt
    exact absurd hlt (not_lt.mpr zero_le)
  have hbc : b.1 c ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  set q' := c⁻¹ • q with h_step_3753
  have hq' : q' ∈ X.R 2 0 := Submodule.smul_mem _ _ hq
  have hvf : ∀ j, M.aux_sym_4658 X 2 j q' = (b.1 c)⁻¹ * M.aux_sym_4658 X 2 j q := by
    intro j
    simp only [AuxStruct121.aux_sym_4658, h_step_3753, smul_div_assoc]
    rw [hM.toAuxStruct159.aux_eq_lem_1998, map_inv₀]
  have hle : ∀ j, M.aux_sym_4658 X 2 j q' ≤ 1 := by
    intro j
    rw [hvf]
    have hj := Finset.le_sup (f := fun i => M.aux_sym_4658 X 2 i q) (Finset.mem_univ j)
    rw [hi, h_step_41242] at hj
    calc (b.1 c)⁻¹ * M.aux_sym_4658 X 2 j q ≤ (b.1 c)⁻¹ * b.1 c := mul_le_mul' le_rfl hj
      _ = 1 := inv_mul_cancel₀ hbc
  have aux_sym_3753 : M.aux_sym_4658 X 2 i q' = 1 := by rw [hvf, h_step_41242, inv_mul_cancel₀ hbc]
  have h_step_6366 := ((hK.form.aux_sym_4531 L Ω F t hB hg X b S M hM).2.2.2.2 2 0
    (fun x hx => (hx (Finsupp.zero_apply)).elim)).1 q' hq' hle
  have hsk := hK.model.skel L S
  have hmem := ((hsk.2.2.2.2.2.1 2 (M.push 0) (M.aux_sym_8801 X 2 q')
    (fun β _ => by rw [M.aux_eq_zero_lem_553]; rfl)).mp h_step_6366).1 i
  rw [M.aux_eq_zero_lem_553, add_zero] at hmem
  have aux_sym_706 : M.aux_sym_8801 X 2 q' i ≠ 0 := (hM.toAuxStruct159.aux_iff_lem_2068 (hle i)).mp aux_sym_3753
  have aux_sym_6647 : ∀ P ∈ T i, 1 - 2 * (S.X i).K P ≤ P.aux_sym_61 (M.aux_sym_8801 X 2 q' i) := by
    intro P hP
    have h_step_47962 : (⟨i, P⟩ : S.aux_sym_10325) ∈ Finset.univ.sigma T := Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hP⟩
    have h_step_29713 := hT i P hP
    have h_step_19063 : S.aux_sym_2786 ⟨i, P⟩ = ⟨i, P⟩ := S.aux_iff_lem_272.mp h_step_29713
    have hx : M.Over (y ⟨i, P⟩) ⟨i, P⟩ := Or.inl (hy _ h_step_47962)
    obtain ⟨hv1, -, -, u, hu0, hu, -, h_step_23599⟩ := hK.form.fld_2117 L Ω F t hB X b S M hpre ⟨i, P⟩ 2 q'
    have aux_sym_2090 : q' * M.gen X ⟨i, P⟩ ^ 2 = q' * M.gen X ⟨i, P⟩ ^ (2 : ℤ) := by norm_num
    have h_step_15612 : q' * M.gen X ⟨i, P⟩ ^ 2 ∈ M.AuxStruct4 ⟨i, P⟩ := by
      refine ⟨fun x' hx' => aux_lem_25010 hK hB X b hpre hq' hx', ?_, ?_⟩
      · rw [aux_sym_2090, hv1]
        exact hle _
      · rw [h_step_19063, aux_sym_2090, hv1]
        exact hle _
    obtain ⟨aux_sym_1561, h_step_42453⟩ := hM.value ⟨i, P⟩ _ h_step_15612
    have h_step_41736 : b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2)) < 1 := by
      have hreg := aux_lem_25010 hK hB X b hpre hq hx
      rw [h_step_3753, smul_mul_assoc, (y ⟨i, P⟩).aux_lem_119 hC _ hreg, map_mul, map_inv₀]
      have hxm : b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ m :=
        Finset.le_sup (f := fun β => b.1 ((y β).val (q * M.gen X β ^ 2))) h_step_47962
      rw [h_step_41242] at hlt
      calc (b.1 c)⁻¹ * b.1 ((y ⟨i, P⟩).val (q * M.gen X ⟨i, P⟩ ^ 2)) ≤ (b.1 c)⁻¹ * m :=
            mul_le_mul' le_rfl hxm
        _ < (b.1 c)⁻¹ * b.1 c := mul_lt_mul_of_pos_left hlt (inv_pos.mpr (pos_iff_ne_zero.mpr hbc))
        _ = 1 := inv_mul_cancel₀ hbc
    have h_step_7558 : P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)) = 0 := by
      by_contra aux_sym_8036
      have h1 := h_step_42453 _ hx
      have h2 : b.1 (algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2)))) = 1 := b.aux_eq_lem_84 aux_sym_8036
      have h3 := Valuation.map_sub b.1 ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2))
        ((y ⟨i, P⟩).val (q' * M.gen X ⟨i, P⟩ ^ 2) -
          algebraMap L Ω (P.val (M.red i (q' * M.gen X ⟨i, P⟩ ^ 2))))
      rw [sub_sub_cancel, h2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt h3 (max_lt h_step_41736 h1))
    have h_step_30032 := h_step_23599 (hle i)
    rw [← aux_sym_2090] at h_step_30032
    change M.red i (q' * M.gen X ⟨i, P⟩ ^ 2) = M.aux_sym_8801 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u at h_step_30032
    rw [h_step_30032] at h_step_7558 aux_sym_1561
    have hgen := (hsk.2.2.1 ⟨i, P⟩)
    have hcusp : S.aux_sym_5043 i P = 0 := by simp [hsk.2.1 i P, h_step_29713]
    have hg0 : M.aux_sym_8801 X 2 q' i * S.gen ⟨i, P⟩ ^ (2 : ℤ) * u ≠ 0 :=
      mul_ne_zero (mul_ne_zero aux_sym_706 (zpow_ne_zero _ hgen.1)) hu0
    have h1 := (P.aux_iff_lem_8 hC aux_sym_1561).mp h_step_7558
    rw [P.aux_iff_lem_967 hg0] at h1
    have hM' := hC.aux_sym_7194 L (S.K i)
    rw [hM' P _ _ (mul_ne_zero aux_sym_706 (zpow_ne_zero _ hgen.1)) hu0, hM' P _ _ aux_sym_706 (zpow_ne_zero _ hgen.1),
      P.aux_eq_lem_11419 hC.aux_sym_7194 hgen.1] at h1
    change P.aux_sym_61 u = 0 at hu
    have h_step_14454 : P.aux_sym_61 (S.gen ⟨i, P⟩) = (S.X i).K P + S.aux_sym_5043 i P := hgen.2
    rw [h_step_14454, hcusp, hu] at h1
    omega
  have h_step_14446 : M.aux_sym_8801 X 2 q' i ∈ aux_sym_2217 L ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.aux_sym_5043 i - ∑ P ∈ T i, Finsupp.single P 1) := by
    rw [hC.aux_sym_3971 L (S.K i)]
    intro P
    have hP0 := (hC.aux_sym_3971 L (S.K i) _ _).mp hmem P
    refine Or.inr ?_
    have hs : (∑ P' ∈ T i, Finsupp.single P' (1 : ℤ)) P = if P ∈ T i then 1 else 0 := by
      rw [Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hs]
    split_ifs with hP
    · have h := aux_sym_6647 P hP
      have hcusp : S.aux_sym_5043 i P = 0 := by simp [hsk.2.1 i P, hT i P hP]
      omega
    · rcases hP0 with h | h
      · exact absurd h aux_sym_706
      · simp at h
        omega
  have aux_sym_8921 : ((2 : ℤ) • (S.X i).K + (2 : ℤ) • S.aux_sym_5043 i - ∑ P ∈ T i, Finsupp.single P 1).aux_sym_377 < 0 := by
    rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, AuxNs84.aux_lem_9692, finsupp_sum_eq_of_finset_lem_9]
    have hd : S.d i = ((S.X i).K + S.aux_sym_5043 i).aux_sym_377 := rfl
    rw [AuxNs84.aux_lem_25787] at hd
    have := hcard i
    omega
  rw [hC.fld_544 L (S.K i) _ aux_sym_8921] at h_step_14446
  exact aux_sym_706 ((Submodule.mem_bot L).mp h_step_14446)

end aux_sym_5167.AuxNs6225.AuxNs18.AuxNs395
