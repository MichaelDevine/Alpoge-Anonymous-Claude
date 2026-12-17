import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_5594

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_eq_lem_8372 {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (φ : aux_sym_9762 k K → ℤ)
    (D : AuxNs84 k K) (h : ∀ P, φ P = D P) : AuxNs84.auxDef_165 φ = D := by
  have hφ : φ = ⇑D := funext h
  subst hφ
  have hfin : (Function.support ⇑D).Finite :=
    D.support.finite_toSet.subset fun x hx =>
      Finsupp.mem_support_iff.mpr (Function.mem_support.mp hx)
  ext P
  rw [AuxNs84.aux_eq_lem_7444 _ hfin]

theorem sum_prod_eq_of_finset_lem_8 (φ : F → ℤ) (hmul : ∀ a a' : F, a ≠ 0 → a' ≠ 0 → φ (a * a') = φ a + φ a')
    (h1 : φ 1 = 0) {ι : Type} (s : Finset ι) (f : ι → F) (n : ι → ℤ) (hf : ∀ j ∈ s, f j ≠ 0) :
    φ (∏ j ∈ s, f j ^ n j) = ∑ j ∈ s, n j * φ (f j) := by
  have hinv : ∀ a : F, a ≠ 0 → φ a⁻¹ = -φ a := fun a ha => by
    have := hmul a a⁻¹ ha (inv_ne_zero ha)
    rw [mul_inv_cancel₀ ha, h1] at this
    omega
  have aux_sym_5406 : ∀ a : F, a ≠ 0 → ∀ m : ℕ, φ (a ^ m) = m * φ a := fun a ha m => by
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero _ ha) ha, ih]
      push_cast
      ring
  have h_step_9902 : ∀ a : F, a ≠ 0 → ∀ m : ℤ, φ (a ^ m) = m * φ a := fun a ha m => by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, aux_sym_5406 a ha]
    · rw [zpow_neg, zpow_natCast, hinv _ (pow_ne_zero _ ha), aux_sym_5406 a ha]
      ring
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert j s hj ih =>
    have hj0 := hf j (Finset.mem_insert_self j s)
    have hs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      hmul _ _ (zpow_ne_zero _ hj0)
        (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hs i hi)),
      h_step_9902 _ hj0, ih hs]

variable {S : AuxNs5357 L}

def aux_sym_111 (M : AuxStruct121 Ω F S) (β : S.aux_sym_10325) (x : aux_sym_9762 Ω F) : F :=
  M.par β - algebraMap Ω F (x.val (M.par β))

def aux_decl_517 (M : AuxStruct121 Ω F S) (E : AuxNs84 Ω F) (β : S.aux_sym_10325) : F :=
  ∏ x ∈ E.support.filter (fun x => M.sp x = β), aux_sym_111 M β x ^ (-E x)

variable [AuxNs699 Ω F] {t : Ω} {b : aux_sym_3292 L t} {M : AuxStruct121 Ω F S}

theorem aux_sym_9800 (k : AuxStruct41) (hB : AuxNs311 L t) (X : Frame Ω F) (hM : AuxNs4937 b.1 M) :
    AuxStruct59 M (M.gen X)⁻¹ ∧ aux_sym_2075 M (M.gen X)⁻¹ = X.K ∧
      ∀ i, auxDef_3817 M (M.gen X)⁻¹ i = S.d i ∧ nnrealISupDef M (M.gen X)⁻¹ i = M.v i (X.D (M.z i)) := by
  have hC := k.aux_sym_5632
  have hG := k.loc.aux_sym_1281 L Ω F t hB X b S M hM
  have hO := k.loc.fld_450 L Ω F t hB X b S M hM
  have h_step_55572 := k.loc.skel L S
  have hK := k.aux_decl_222 hB hM
  have hV := hM.toAuxStruct159
  have h_step_24935 : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.loc.vertex L Ω F t hB X b S M hM i).2.2
  have aux_sym_8036 : ∀ i, Nonempty (aux_sym_9762 L (S.K i)) := fun i => by
    have := hC.fld_2430 L (S.K i)
    infer_instance
  have hv1 : ∀ β : S.aux_sym_10325, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 := fun β => by
    have := (hG β).2.1
    unfold AuxStruct121.aux_sym_4658 at this
    rwa [zpow_neg_one, div_inv_eq_mul] at this
  have hg0 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := hv1 β
    rw [h, zero_mul, map_zero] at this
    exact zero_ne_one this
  have h_step_6200 : ∀ β : S.aux_sym_10325, M.v β.1 ((M.gen X)⁻¹ β) = M.v β.1 (X.D (M.z β.1)) := fun β => by
    rw [Pi.inv_apply, map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; exact hv1 β)
  have h_step_27057 : AuxStruct59 M (M.gen X)⁻¹ := by
    refine ⟨fun β => by rw [Pi.inv_apply]; exact inv_ne_zero (hg0 β), fun β => ?_,
      fun i P P' => (h_step_6200 ⟨i, P⟩).trans (h_step_6200 ⟨i, P'⟩).symm, ?_⟩
    · simp only [Pi.inv_apply]
      by_cases hn : β ∈ S.aux_decl_114
      · rw [(hO β hn).1, inv_neg, neg_div, div_self (inv_ne_zero (hg0 β))]
        have := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β (c := -1) (by rw [Valuation.map_neg, map_one])
        rwa [map_neg, map_one] at this
      · rw [S.aux_iff_lem_272.mp hn, div_self (inv_ne_zero (hg0 β))]
        have := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β (c := 1) (by rw [map_one])
        rwa [map_one] at this
    · refine X.K.support.finite_toSet.subset fun x hx => ?_
      simp only [Set.mem_ofPred_eq, Pi.inv_apply] at hx
      rw [x.aux_eq_lem_15486 hC.aux_sym_7194 (hg0 _), (hG (M.sp x)).1 x (M.aux_sym_9276 x)] at hx
      exact Finsupp.mem_support_iff.mpr fun h => hx (by simp [h])
  refine ⟨h_step_27057, ?_, fun i => ⟨?_, ?_⟩⟩
  · unfold aux_sym_2075
    refine aux_eq_lem_8372 _ _ fun x => ?_
    simp only [Pi.inv_apply]
    rw [x.aux_eq_lem_15486 hC.aux_sym_7194 (hg0 _), (hG (M.sp x)).1 x (M.aux_sym_9276 x), neg_neg]
  · obtain ⟨c, hc⟩ := hK.scale i (X.D (M.z i)) (h_step_24935 i)
    have hr0 : M.red i (c • X.D (M.z i)) ≠ 0 := (hV.aux_iff_lem_2068 hc.le).mp hc
    have e : auxDef_3210 M (M.gen X)⁻¹ i =
        (S.X i).K + S.aux_sym_5043 i - aux_decl_448 L (M.red i (c • X.D (M.z i))) := by
      unfold auxDef_3210
      refine aux_eq_lem_8372 _ _ fun P => ?_
      have h1 := hK.aux_sym_7718 (⟨i, P⟩ : S.aux_sym_10325) _ _ (hg0 ⟨i, P⟩) (inv_ne_zero (hg0 ⟨i, P⟩))
      rw [mul_inv_cancel₀ (hg0 _), ← map_one (algebraMap Ω F),
        hK.aux_sym_5399 _ 1 one_ne_zero] at h1
      have h2 := hK.aux_sym_7718 (⟨i, P⟩ : S.aux_sym_10325) _ _ (hg0 ⟨i, P⟩) (h_step_24935 i)
      have h3 := hK.aux_sym_7887 (⟨i, P⟩ : S.aux_sym_10325) _ 1 (by rw [one_smul]; exact hv1 ⟨i, P⟩)
      have h4 := hK.aux_sym_7887 (⟨i, P⟩ : S.aux_sym_10325) _ c hc
      have hrf : M.aux_sym_8801 X (-1) (M.gen X ⟨i, P⟩) i = M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) := by
        unfold AuxStruct121.aux_sym_8801
        rw [zpow_neg_one, div_inv_eq_mul]
      have h5 := (hG ⟨i, P⟩).2.2.2
      have hn1 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 :=
        (hV.aux_iff_lem_2068 (hv1 ⟨i, P⟩).le).mp (hv1 ⟨i, P⟩)
      have hsk := h_step_55572.2.2.1 ⟨i, P⟩
      simp only [one_smul] at h3
      change P.aux_sym_61 (M.aux_sym_8801 X (-1) (M.gen X ⟨i, P⟩) i / S.gen ⟨i, P⟩) = 0 at h5
      rw [hrf, P.aux_eq_lem_10546 hC.aux_sym_7194 hn1 hsk.1] at h5
      have h_step_51512 : P.aux_sym_61 (S.gen ⟨i, P⟩) = (S.X i).K P + S.aux_sym_5043 i P := hsk.2
      change M.aux_sym_120 Ω ⟨i, P⟩ (M.gen X ⟨i, P⟩ * X.D (M.z i)) =
        P.aux_sym_61 (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) at h3
      change M.aux_sym_120 Ω ⟨i, P⟩ (X.D (M.z i)) = P.aux_sym_61 (M.red i (c • X.D (M.z i))) at h4
      rw [Pi.inv_apply, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        aux_sym_171 hC.fld_2726 hr0]
      omega
    unfold auxDef_3817 AuxNs5357.d
    rw [e, AuxNs84.aux_lem_22815, hC.fld_2902 L (S.K i) _ hr0, sub_zero]
  · have := aux_sym_8036 i
    have e : (fun P : aux_sym_9762 L (S.K i) => M.v i ((M.gen X)⁻¹ ⟨i, P⟩)) =
        fun _ => M.v i (X.D (M.z i)) := funext fun P => h_step_6200 ⟨i, P⟩
    unfold nnrealISupDef
    rw [e]
    exact ciSup_const

theorem aux_sym_3108 (k : AuxStruct41) (hB : AuxNs311 L t) (X : Frame Ω F) (hM : AuxNs4937 b.1 M) (E : AuxNs84 Ω F)
    (hE : ∀ x, E x ≠ 0 → M.sp x ∉ S.aux_decl_114) : ∃ G, AuxStruct59 M G ∧ aux_sym_2075 M G = E ∧
      auxDef_3210 M G = M.push E ∧ (∀ i, nnrealISupDef M G i = 1) ∧ ∀ β ∈ S.aux_decl_114, G β = 1 := by
  have hC := k.aux_sym_5632
  have hK := k.aux_decl_222 hB hM
  have hV := hM.toAuxStruct159
  have aux_sym_8282 := k.loc.coord L Ω F t hB X b S M hM
  have aux_sym_8036 : ∀ i, Nonempty (aux_sym_9762 L (S.K i)) := fun i => by
    have := hC.fld_2430 L (S.K i)
    infer_instance
  have h_step_2091 : ∀ β x, M.Over x β → x.aux_sym_61 (aux_sym_111 M β x) = 1 := fun β x hx => ((aux_sym_8282 β).1 x hx).2
  have aux_sym_706 : ∀ β x, M.Over x β → aux_sym_111 M β x ≠ 0 := fun β x hx h => by
    have := h_step_2091 β x hx
    rw [h, aux_sym_9762.aux_sym_210] at this
    exact zero_ne_one this
  have hfv : ∀ β x, M.Over x β → M.v β.1 (aux_sym_111 M β x) = 1 := fun β x hx => by
    unfold aux_sym_111
    rw [Valuation.map_sub_eq_of_lt_left, (aux_sym_8282 β).2.2.1]
    rw [hV.ext, (aux_sym_8282 β).2.2.1]
    exact ((aux_sym_8282 β).1 x hx).1.1
  have h_step_34748 : ∀ β x, M.Over x β → M.aux_sym_120 Ω β (aux_sym_111 M β x) = 1 := fun β x hx => by
    rw [hK.aux_sym_7887 β _ 1 (by rw [one_smul]; exact hfv β x hx), one_smul]
    have hp := (aux_sym_8282 β).2.2.1
    have hc : M.v β.1 (algebraMap Ω F (x.val (M.par β))) < 1 := by
      rw [hV.ext]
      exact ((aux_sym_8282 β).1 x hx).1.1
    unfold aux_sym_111
    rw [hV.aux_eq_lem_5028 hp.le hc.le, (hV.aux_sym_2057 _ _ hc.le).mpr hc, sub_zero]
    exact (hM.par β).2.1
  have h_step_21126 : ∀ β x y, M.Over x β → M.Over y β → y ≠ x → y.aux_sym_61 (aux_sym_111 M β x) = 0 := by
    intro β x y hx hy hxy
    have hξ : y.val (M.par β) ≠ x.val (M.par β) := fun e =>
      hxy (((aux_sym_8282 β).2.1 _ ((aux_sym_8282 β).1 x hx).1).unique ⟨hy, e⟩ ⟨hx, rfl⟩)
    have h_step_26704 : y.val (M.par β) - x.val (M.par β) ≠ 0 := sub_ne_zero.mpr hξ
    have e : aux_sym_111 M β x = aux_sym_111 M β y + algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) := by
      unfold aux_sym_111
      rw [map_sub]
      ring
    have hc : algebraMap Ω F (y.val (M.par β) - x.val (M.par β)) ≠ 0 := (map_ne_zero _).mpr h_step_26704
    have hc0 := hC.fld_124 Ω F y _ h_step_26704
    rw [e, y.aux_eq_lem_2166 hC (aux_sym_706 β y hy) hc (by rw [h_step_2091 β y hy, hc0]; norm_num),
      h_step_2091 β y hy, hc0]
    rfl
  have hmem : ∀ β x, x ∈ E.support.filter (fun x => M.sp x = β) → M.Over x β :=
    fun β x hx => Or.inl (Finset.mem_filter.mp hx).2
  have aux_sym_989 : ∀ β, aux_decl_517 M E β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.mpr fun x hx => zpow_ne_zero _ (aux_sym_706 β x (hmem β x hx))
  have hbv : ∀ β : S.aux_sym_10325, M.v β.1 (aux_decl_517 M E β) = 1 := fun β => by
    unfold aux_decl_517
    rw [map_prod]
    exact Finset.prod_eq_one fun x hx => by rw [map_zpow₀, hfv β x (hmem β x hx), one_zpow]
  have h_step_1042 : ∀ β ∈ S.aux_decl_114, aux_decl_517 M E β = 1 := fun β hβ => by
    unfold aux_decl_517
    rw [Finset.filter_false_of_mem fun x hx h => hE x (Finsupp.mem_support_iff.mp hx)
      (by rw [h]; exact hβ),
      Finset.prod_empty]
  have h_step_15424 : ∀ β, aux_decl_517 M E (S.aux_sym_2786 β) = aux_decl_517 M E β := fun β => by
    by_cases hn : β ∈ S.aux_decl_114
    · rw [h_step_1042 β hn, h_step_1042 _ (S.aux_sym_1375.mpr hn)]
    · rw [S.aux_iff_lem_272.mp hn]
  have h_step_26828 : ∀ y : aux_sym_9762 Ω F, y.aux_sym_61 (aux_decl_517 M E (M.sp y)) = -E y := fun y => by
    unfold aux_decl_517
    rw [sum_prod_eq_of_finset_lem_8 y.aux_sym_61 (fun a a' ha ha' => hC.aux_sym_7194 Ω F y a a' ha ha') (y.aux_lem_603 hC.aux_sym_7194)
      _ _ _ fun x hx => aux_sym_706 _ x (hmem _ x hx)]
    rw [Finset.sum_eq_single y]
    · rw [h_step_2091 _ y (M.aux_sym_9276 y), mul_one]
    · intro x hx hxy
      rw [h_step_21126 _ x y (hmem _ x hx) (M.aux_sym_9276 y) (Ne.symm hxy), mul_zero]
    · intro hy
      have : E y = 0 := by
        by_contra h0
        exact hy (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, rfl⟩)
      rw [this, neg_zero, zero_mul]
  have h_step_35082 : ∀ β : S.aux_sym_10325, M.aux_sym_120 Ω β (aux_decl_517 M E β) =
      -∑ x ∈ E.support.filter (fun x => M.sp x = β), E x := fun β => by
    have h1 : M.aux_sym_120 Ω β 1 = 0 := by simpa using hK.aux_sym_5399 β 1 one_ne_zero
    unfold aux_decl_517
    rw [sum_prod_eq_of_finset_lem_8 (M.aux_sym_120 Ω β) (hK.aux_sym_7718 β) h1 _ _ _ fun x hx => aux_sym_706 _ x (hmem _ x hx),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx => by rw [h_step_34748 β x (hmem β x hx), mul_one]
  refine ⟨aux_decl_517 M E, ⟨aux_sym_989, fun β => ?_, fun i P P' => (hbv ⟨i, P⟩).trans (hbv ⟨i, P'⟩).symm, ?_⟩,
    ?_, ?_, fun i => ?_, h_step_1042⟩
  · rw [h_step_15424, div_self (aux_sym_989 β)]
    have := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β (c := 1) (by rw [map_one])
    rwa [map_one] at this
  · refine E.support.finite_toSet.subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx
    rw [h_step_26828, neg_ne_zero] at hx
    exact Finsupp.mem_support_iff.mpr hx
  · unfold aux_sym_2075
    exact aux_eq_lem_8372 _ _ fun x => by rw [h_step_26828, neg_neg]
  · funext i
    unfold auxDef_3210 AuxStruct121.push
    congr 1
    funext P
    rw [h_step_35082, neg_neg]
    unfold Finsupp.sum
    rw [Finset.sum_filter]
  · have := aux_sym_8036 i
    unfold nnrealISupDef
    exact (iSup_congr fun P => (hbv ⟨i, P⟩ : M.v i (aux_decl_517 M E ⟨i, P⟩) = 1)).trans ciSup_const

end aux_sym_5594

theorem aux_sym_5594 : auxDef_9876 := by
  intro k _ _ L Ω F _ _ _ _ _ _ t hB X b S M hM
  exact ⟨aux_sym_5594.aux_sym_9800 k hB X hM, fun E hE => aux_sym_5594.aux_sym_3108 k hB X hM E hE⟩

end aux_sym_5167.AuxNs6225.AuxNs36
