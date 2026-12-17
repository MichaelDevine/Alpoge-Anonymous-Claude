import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical


namespace AuxNs5285

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]

omit [AuxNs699 Ω F] in
theorem alg_hom_ne_lem_11 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have h1 := X.hD
  rw [h, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem finrank_ne_zero_lem (hC : AuxNs2638) (X : Frame Ω F) : finrank Ω⟮X.x⟯ F ≠ 0 := by
  have := (hC.aux_sym_5160 Ω F X.x (alg_hom_ne_lem_11 X)).1
  exact (Module.finrank_pos).ne'

theorem alg_hom_eq_zero_lem_4 (hC : AuxNs2638) {t : Ω} (ht : t ≠ 0) : aux_sym_6598 Ω ![(1 : F), algebraMap Ω F t] = 0 := by
  have aux_sym_8976 : ∀ P : aux_sym_9762 Ω F, low ![(1 : F), algebraMap Ω F t] P = 0 := by
    intro P
    unfold low
    have e : {n | ∃ i, ![(1 : F), algebraMap Ω F t] i ≠ 0 ∧ P.aux_sym_61 (![(1 : F), algebraMap Ω F t] i) = n} =
        {0} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, -, rfl⟩
        fin_cases i
        · simpa using P.aux_lem_603 hC.aux_sym_7194
        · simpa using hC.fld_124 Ω F P t ht
      · rintro rfl
        exact ⟨0, by simp, by simpa using P.aux_lem_603 hC.aux_sym_7194⟩
    rw [e, csInf_singleton]
  unfold aux_sym_6598 AuxNs84.auxDef_165
  simp only [aux_sym_8976, neg_zero]
  ext P
  split_ifs <;> rfl

theorem aux_eq_lem_5446 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : aux_sym_6360 (x ⊔ y) = min (aux_sym_6360 x) (aux_sym_6360 y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.mpr h, min_eq_right (aux_sym_6850 hx h)]
  · rw [sup_eq_left.mpr h, min_eq_left (aux_sym_6850 hy h)]

theorem aux_lem_31021 {t : Ω} (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {ι : Type} [Fintype ι] (a : ι → Ω) :
    AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (Finset.univ.sup fun i => b.1 (a i))) := by
  have key : ∀ A : Finset Ω, 0 ∉ A → AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (A.sup b.1)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sup_empty, bot_eq_zero', aux_sym_3619]
      exact aux_lem_23833
    | insert x A hx ih =>
      intro h0
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ Finset.mem_insert_self x A)
      have h_step_37854 : 0 ∉ A := fun e => h0 (Finset.mem_insert_of_mem e)
      have hpx := (aux_sym_6281.product x hx0).1
      rcases A.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · simpa using hpx
      have e : (fun b : aux_sym_3292 L t => aux_sym_6360 ((insert x A).sup b.1)) =
          fun b => min (aux_sym_6360 (b.1 x)) (aux_sym_6360 (A.sup b.1)) := by
        funext b
        rw [Finset.sup_insert]
        have h1 : 0 < b.1 x := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0)
        have hy0 : y ≠ 0 := fun e => h_step_37854 (e ▸ hy)
        have h2 : 0 < A.sup b.1 :=
          lt_of_lt_of_le (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0)) (Finset.le_sup hy)
        exact aux_eq_lem_5446 h1 h2
      rw [e]
      exact aux_sym_6281.map₂ (fun u v => min u v) _ _ (by simp) hpx (ih h_step_37854)
  have e : (fun b : aux_sym_3292 L t => aux_sym_6360 (Finset.univ.sup fun i => b.1 (a i))) =
      fun b => aux_sym_6360 (((Finset.univ.image a).filter (· ≠ 0)).sup b.1) := by
    funext b
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hi : a i = 0
      · simp [hi]
      · exact Finset.le_sup (f := b.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ i), hi⟩)
    · apply Finset.sup_le
      intro y hy
      obtain ⟨hy1, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.le_sup (f := fun i => b.1 (a i)) (Finset.mem_univ i)
  rw [e]
  exact key _ (by simp)

omit [AuxNs699 Ω F] in
theorem le_of_valuation_nnreal_lem_11 (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (c : Ω) {q : F} {a : ℝ≥0}
    (hq : aux_sym_5384 X n b q ≤ a) : aux_sym_5384 X n b (c • q) ≤ b c * a := by
  unfold aux_sym_5384 at hq ⊢
  have key : ∀ w z, AuxNs4021 b w z → w ((c • q) / X.D z ^ n) = b c * w (q / X.D z ^ n) := by
    intro w z hw
    rw [smul_div_assoc, hw.aux_eq_lem_9648]
  by_cases aux_sym_7917 : BddAbove {s | ∃ w z, AuxNs4021 b w z ∧ s = w (q / X.D z ^ n)}
  · apply csSup_le'
    rintro s ⟨w, z, hw, rfl⟩
    rw [key w z hw]
    exact mul_le_mul_of_nonneg_left ((le_csSup aux_sym_7917 ⟨w, z, hw, rfl⟩).trans hq) zero_le
  · by_cases hc : b c = 0
    · apply csSup_le'
      rintro s ⟨w, z, hw, rfl⟩
      simp [key w z hw, hc]
    · have hnb : ¬BddAbove {s | ∃ w z, AuxNs4021 b w z ∧ s = w ((c • q) / X.D z ^ n)} := by
        rintro ⟨M, hM⟩
        apply aux_sym_7917
        refine ⟨M / b c, ?_⟩
        rintro s ⟨w, z, hw, rfl⟩
        rw [le_div_iff₀ (pos_iff_ne_zero.mpr hc), mul_comm, ← key w z hw]
        exact hM ⟨w, z, hw, rfl⟩
      rw [csSup_of_not_bddAbove hnb, csSup_empty]
      exact bot_le

theorem aux_lem_2896 (hC : AuxNs2638) (X : Frame Ω F) (P : aux_sym_9762 Ω F) {q : F} (hq : q ∈ X.R 3 0) :
    P.aux_decl_218 0 (q / X.D P.aux_sym_350 ^ 3) := by
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have hw := X.aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 P hz
  have hK := hC.fld_1197 Ω F X P P.aux_sym_350 hz
  by_cases aux_sym_2439 : q = 0
  · left
    simp [aux_sym_2439]
  right
  rw [P.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_2439 (pow_ne_zero 3 hw), P.aux_lem_108 hC.aux_sym_7194 hw]
  have h := (hC.aux_sym_3971 Ω F (3 • X.K + 0) q).mp hq P
  rw [P.aux_iff_lem_967 aux_sym_2439] at h
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, hK] at h
  push_cast
  linarith

theorem aux_eq_lem_3228 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) (z : F) {f : F} (hf : P.aux_decl_218 0 f) :
    P.aux_decl_4 z 0 f = P.val f := by
  unfold aux_sym_9762.aux_decl_4
  rcases eq_or_ne f 0 with rfl | aux_sym_706
  · simp [aux_sym_9762.aux_sym_210, aux_sym_9762.aux_decl_320]
  have ho : 0 ≤ P.aux_sym_61 f := (P.aux_iff_lem_967 aux_sym_706).mp hf
  rcases ho.lt_or_eq with h | h
  · simp only [h, ↓reduceIte]
    exact (P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      (Or.inr (by rw [map_zero, sub_zero]; omega))).symm
  · simp only [show ¬(0 < P.aux_sym_61 f) by omega, ↓reduceIte, show (0 - P.aux_sym_61 f).toNat = 0 by omega]
    simp [aux_sym_9762.aux_decl_320, ← h]

theorem sum_lem_4 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.aux_decl_218 0 (f i)) : P.val (∑ i ∈ s, f i) = ∑ i ∈ s, P.val (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      (h a (Finset.mem_insert_self a s))
      (P.sum_mem_of_finset_lem_38 hC.aux_sym_3120 s 0 f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem aux_lem_253 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {f : F} (hf : f ≠ 0) (h0 : P.aux_sym_61 f = 0) :
    P.val f ≠ 0 := by
  intro aux_sym_6589
  have h := P.aux_sym_1310 hC.aux_sym_7926 (Or.inr h0.ge)
  rw [aux_sym_6589, map_zero, sub_zero] at h
  rcases h with h | h
  · exact hf h
  · omega

theorem aux_lem_580 (hC : AuxNs2638) (P : aux_sym_9762 Ω F) {f : F} (h : 0 < P.aux_sym_61 f) : P.val f = 0 :=
  P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr (by rw [map_zero, sub_zero]; omega))

theorem aux_le_lem_2064 (k : AuxStruct41) (aux_sym_3262 : AuxStruct222) {t : Ω} (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) {ρ r : ℕ}
    (E : Ext Ω F ρ r) (hc : AuxNs5102 L t E.X E.l E.k) (P : aux_sym_9762 Ω F) :
    (E.k : ℝ) ≤ aux_decl_372 L (fun q : E.l => q.1) t P := by
  have hC := k.aux_sym_5632
  have aux_sym_6281 := k.aux_sym_5298 ht
  have hz := P.aux_eq_lem_12895 hC.fld_1474
  have h_step_18726 := P.aux_ne_zero_lem_266 hC.fld_1474
  have hw := E.X.aux_ne_zero_lem_598 hC.fld_124 hC.aux_sym_4124 hC.fld_949 P hz
  set w := E.X.D P.aux_sym_350 with h_step_1823
  obtain ⟨b₀⟩ := k.aux_lem_18890 ht
  have hR : ∀ q ∈ E.l, q ∈ E.X.R 3 0 := fun q hq => ((hc b₀).1 q hq).1
  have aux_sym_1561 : ∀ q ∈ E.X.R 3 0, P.aux_decl_218 0 (q / w ^ 3) := fun q hq => aux_lem_2896 hC E.X P hq
  have h_step_26621 : ∀ q : F, q ≠ 0 → P.aux_sym_61 (q / w ^ 3) = P.aux_sym_61 q - 3 * P.aux_sym_61 w := by
    intro q hq
    rw [P.aux_eq_lem_10546 hC.aux_sym_7194 hq (pow_ne_zero 3 hw), P.aux_lem_108 hC.aux_sym_7194 hw]
    push_cast
    ring
  obtain ⟨C, hCX⟩ := k.family L Ω F t ht E.X
  obtain ⟨h, hh⟩ := k.height L Ω F t ht hg C P
  have aux_sym_8602 : 0 ≤ h := (k.sign L Ω F t ht hg C).2 P h hh
  obtain ⟨μ, hμ, hμs, rfl⟩ := hh
  rw [hCX] at hμ
  have hμ0 : ∀ b, μ b ≠ 0 := by
    intro b h0
    obtain ⟨s₀, -, -, hu⟩ := (hμ b).unit
    rw [h0] at hu
    simp at hu
  have hpos : ∀ b : aux_sym_3292 L t, 0 < max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 := fun b =>
    mul_pos (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
      (pow_pos (inv_pos.mpr (pos_iff_ne_zero.mpr (hμ0 b))) _)
  have S1 : ∀ b : aux_sym_3292 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      Finset.univ.sup fun q : E.l => b.1 (P.val (q.1 / w ^ 3)) := by
    intro b
    obtain ⟨s₀, hs₀, hn, hu⟩ := (hμ b).unit
    have hcf : AuxNs253.aux_decl_138 E.X 3 P.aux_sym_350 P 0 s₀ = P.val (s₀ / w ^ 3) := by
      unfold AuxNs253.aux_decl_138
      rw [zpow_ofNat]
      exact aux_eq_lem_3228 hC P _ (aux_sym_1561 s₀ hs₀)
    have aux_sym_1515 : b.1 (P.val (s₀ / w ^ 3)) = (μ b)⁻¹ ^ 3 := by
      rw [← hcf, inv_pow]
      exact eq_inv_of_mul_eq_one_left hu
    set c : Ω := if 1 < b.1 t then t ^ E.k else 1 with h_step_12036
    have hbc : b.1 c = max 1 (b.1 t) ^ E.k := by
      rw [h_step_12036]
      split_ifs with h1
      · rw [map_pow, max_eq_right h1.le]
      · rw [map_one, max_eq_left (not_lt.mp h1), one_pow]
    have hcs : c • s₀ ∈ E.X.R 3 0 := Submodule.smul_mem _ c hs₀
    have aux_sym_7077 : aux_sym_5384 E.X 3 b.1 (c • s₀) ≤ max 1 (b.1 t) ^ E.k := by
      have h' := le_of_valuation_nnreal_lem_11 E.X 3 b.1 c hn
      rwa [mul_one, hbc] at h'
    obtain ⟨aux_sym_8218, h_step_9736, hsum⟩ := (hc b).2 (c • s₀) hcs aux_sym_7077
    have e1 : P.val ((c • s₀) / w ^ 3) = c * P.val (s₀ / w ^ 3) := by
      rw [smul_div_assoc, Algebra.smul_def, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
        (P.aux_sym_1816 hC.fld_124 c) (aux_sym_1561 s₀ hs₀), P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    have e2 : P.val ((c • s₀) / w ^ 3) = ∑ q ∈ E.l, aux_sym_8218 q * P.val (q / w ^ 3) := by
      have h_step_12338 : ∀ q ∈ E.l, P.aux_decl_218 0 (aux_sym_8218 q • q / w ^ 3) := by
        intro q hq
        rw [smul_div_assoc, Algebra.smul_def]
        simpa using P.aux_sym_1014 hC.aux_sym_7194 (P.aux_sym_1816 hC.fld_124 (aux_sym_8218 q)) (aux_sym_1561 q (hR q hq))
      rw [hsum, Finset.sum_div, sum_lem_4 hC P _ _ h_step_12338]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [smul_div_assoc, Algebra.smul_def, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
        (P.aux_sym_1816 hC.fld_124 _) (aux_sym_1561 q (hR q hq)), P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    calc max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 = b.1 (P.val ((c • s₀) / w ^ 3)) := by
          rw [e1, map_mul, hbc, aux_sym_1515]
      _ ≤ _ := by
          rw [e2]
          apply Valuation.map_sum_le
          intro q hq
          rw [map_mul]
          calc b.1 (aux_sym_8218 q) * b.1 (P.val (q / w ^ 3)) ≤ 1 * b.1 (P.val (q / w ^ 3)) :=
                mul_le_mul_of_nonneg_right (h_step_9736 q) zero_le
            _ = b.1 (P.val (q / w ^ 3)) := one_mul _
            _ ≤ _ := Finset.le_sup (f := fun q : E.l => b.1 (P.val (q.1 / w ^ 3)))
                (Finset.mem_univ ⟨q, hq⟩)
  have aux_sym_8976 : low (fun q : E.l => q.1) P = 3 * P.aux_sym_61 w := by
    obtain ⟨q, -, hq⟩ := Finset.lt_sup_iff.mp (lt_of_lt_of_le (hpos b₀) (S1 b₀))
    have aux_sym_6589 : P.val (q.1 / w ^ 3) ≠ 0 := fun e => by simp [e] at hq
    have h_step_7558 : P.val (0 : F) = 0 := by simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 0
    have aux_sym_2439 : q.1 ≠ 0 := fun e => aux_sym_6589 (by rw [e, zero_div, h_step_7558])
    have aux_sym_1386 : P.aux_sym_61 q.1 = 3 * P.aux_sym_61 w := by
      have h0 : 0 ≤ P.aux_sym_61 (q.1 / w ^ 3) :=
        (P.aux_iff_lem_967 (div_ne_zero aux_sym_2439 (pow_ne_zero 3 hw))).mp (aux_sym_1561 q.1 (hR q.1 q.2))
      have h1 : ¬0 < P.aux_sym_61 (q.1 / w ^ 3) := fun h1 => aux_sym_6589 (aux_lem_580 hC P h1)
      have := h_step_26621 q.1 aux_sym_2439
      omega
    unfold low
    refine IsLeast.csInf_eq ⟨⟨q, aux_sym_2439, aux_sym_1386⟩, ?_⟩
    rintro n ⟨i, hi, rfl⟩
    dsimp only at hi ⊢
    have h0 : 0 ≤ P.aux_sym_61 (i.1 / w ^ 3) :=
      (P.aux_iff_lem_967 (div_ne_zero hi (pow_ne_zero 3 hw))).mp (aux_sym_1561 i.1 (hR i.1 i.2))
    have := h_step_26621 i.1 hi
    omega
  set v := P.aux_sym_350 ^ low (fun q : E.l => q.1) P / w ^ 3 with h_step_50439
  have aux_sym_10642 : v ≠ 0 := div_ne_zero (zpow_ne_zero _ h_step_18726) (pow_ne_zero 3 hw)
  have h_step_49580 : P.aux_sym_61 v = 0 := by
    rw [h_step_50439, P.aux_eq_lem_10546 hC.aux_sym_7194 (zpow_ne_zero _ h_step_18726) (pow_ne_zero 3 hw), P.aux_eq_lem_11419 hC.aux_sym_7194 h_step_18726,
      P.aux_lem_108 hC.aux_sym_7194 hw, hz, aux_sym_8976]
    push_cast
    ring
  have h_step_45863 : P.val v ≠ 0 := aux_lem_253 hC P aux_sym_10642 h_step_49580
  have aux_sym_7370 : ∀ b : aux_sym_3292 L t, max 1 (b.1 t) ^ E.k * (μ b)⁻¹ ^ 3 ≤
      aux_decl_367 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) := by
    intro b
    refine (S1 b).trans (Finset.sup_le fun q _ => ?_)
    have aux_sym_5010 : P.aux_decl_218 0 (q.1 / P.aux_sym_350 ^ low (fun q : E.l => q.1) P) := by
      by_cases aux_sym_2439 : q.1 = 0
      · left
        simp [aux_sym_2439]
      right
      have h0 : 0 ≤ P.aux_sym_61 (q.1 / w ^ 3) :=
        (P.aux_iff_lem_967 (div_ne_zero aux_sym_2439 (pow_ne_zero 3 hw))).mp (aux_sym_1561 q.1 (hR q.1 q.2))
      rw [P.aux_eq_lem_10546 hC.aux_sym_7194 aux_sym_2439 (zpow_ne_zero _ h_step_18726), P.aux_eq_lem_11419 hC.aux_sym_7194 h_step_18726, hz, aux_sym_8976]
      have := h_step_26621 q.1 aux_sym_2439
      omega
    have e : q.1 / w ^ 3 = q.1 / P.aux_sym_350 ^ low (fun q : E.l => q.1) P * v := by
      rw [h_step_50439]
      field_simp
    rw [e, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 aux_sym_5010 (Or.inr h_step_49580.ge), map_mul]
    exact mul_le_mul_of_nonneg_right
      (Finset.le_sup (f := fun i : E.l => b.1 (P.val (i.1 / P.aux_sym_350 ^ low (fun q : E.l => q.1) P)))
        (Finset.mem_univ q)) zero_le
  have aux_sym_9301 : ∀ b : aux_sym_3292 L t, aux_sym_6360 (aux_decl_367 (fun q : E.l => q.1) P b.1) + aux_sym_6360 (b.1 (P.val v)) ≤
      E.k * aux_sym_6360 (max 1 (b.1 t)) - 3 * aux_sym_6360 (μ b) := by
    intro b
    have h1 := aux_sym_6850 (hpos b) (aux_sym_7370 b)
    have aux_sym_8036 : aux_decl_367 (fun q : E.l => q.1) P b.1 * b.1 (P.val v) ≠ 0 := (lt_of_lt_of_le (hpos b) (aux_sym_7370 b)).ne'
    rw [aux_lem_10854 (left_ne_zero_of_mul aux_sym_8036) (right_ne_zero_of_mul aux_sym_8036),
      aux_lem_10854 (pow_ne_zero _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')
        (pow_ne_zero _ (inv_ne_zero (hμ0 b))), aux_lem_27474, aux_lem_27474, aux_eq_lem_503] at h1
    push_cast at h1
    linarith
  have hA : AuxNs46 (fun b : aux_sym_3292 L t => aux_sym_6360 (aux_decl_367 (fun q : E.l => q.1) P b.1)) := aux_lem_31021 aux_sym_6281 _
  obtain ⟨hB, aux_sym_6184⟩ := aux_sym_6281.product _ h_step_45863
  obtain ⟨hT, hTm, -⟩ := aux_sym_3262.fld_1828 L Ω t ht
  have hT' : AuxNs46 ((E.k : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (max 1 (b.1 t))) :=
    aux_sym_6281.map₂ (fun x _ => (E.k : ℝ) * x) _ _ (by simp) hT hT
  have hμ' : AuxNs46 ((3 : ℝ) • fun b : aux_sym_3292 L t => aux_sym_6360 (μ b)) :=
    aux_sym_6281.map₂ (fun x _ => (3 : ℝ) * x) _ _ (by simp) hμs hμs
  have hφ := aux_sym_6281.map₂ (· + ·) _ _ (by simp) hA hB
  have hψ := aux_sym_6281.map₂ (· - ·) _ _ (by simp) hT' hμ'
  have hmono := aux_sym_6281.fld_1035.mono aux_sym_6281.both hφ hψ fun b => by
    simpa [Pi.smul_apply, smul_eq_mul] using aux_sym_9301 b
  have e1 := aux_sym_6281.fld_1035.add _ _ hA hB
  have e2 := aux_sym_6281.fld_1035.aux_sym_60 aux_sym_6281.both hT' hμ'
  have aux_sym_7858 := aux_sym_6281.fld_1035.smul (E.k : ℝ) _ hT
  have aux_sym_755 := aux_sym_6281.fld_1035.smul (3 : ℝ) _ hμs
  simp only [Pi.add_def, Pi.sub_def] at e1 e2
  rw [e1, e2, aux_sym_7858, aux_sym_755, hTm, aux_sym_6184] at hmono
  unfold aux_decl_372
  nlinarith

end AuxNs5285

open AuxNs5285 in
theorem aux_sym_8379 : auxDef_2445 := by
  intro k aux_sym_3262 hH
  unfold AuxNs5285 linearMapAlgHomDef_5 auxDef_1259
  intro L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE K _ _ _ _ hx B hB
  obtain ⟨⟨h_step_17229, hl⟩, -⟩ := hH L Ω F t ht hg ρ r E η ξ hE
  have aux_sym_9449 : t ≠ 0 := fun h => ht.trans.ne_zero (h ▸ rfl)
  have aux_sym_446 : aux_sym_205 (algebraMap F K ∘ ![(1 : F), algebraMap Ω F t]) = aux_sym_347 K t := by
    unfold aux_sym_347
    congr 1
    ext i
    fin_cases i <;> simp [IsScalarTower.algebraMap_apply Ω F K]
  have h_step_23817 := (hB.aux_sym_5632 F E.X.x rfl (Fin 2) ![(1 : F), algebraMap Ω F t]
    (fun h => one_ne_zero (congrFun h 0))).fibre
  rw [aux_sym_446, alg_hom_eq_zero_lem_4 k.aux_sym_5632 aux_sym_9449, AuxNs84.aux_sym_377] at h_step_23817
  have hff : B (aux_sym_347 K t) (aux_sym_347 K t) = 0 := by
    have h0 : (finrank Ω⟮E.X.x⟯ F : ℝ) ≠ 0 := by exact_mod_cast finrank_ne_zero_lem k.aux_sym_5632 E.X
    simpa [h0] using h_step_23817
  have hon := hB.aux_sym_5632 F E.X.x rfl E.l (fun q : E.l => q.1) h_step_17229
  have aux_sym_8385 : ∀ D, B (aux_sym_9065 t K E) D = (1 / 3 : ℝ) * (B (aux_sym_205 (algebraMap F K ∘ fun q : E.l => q.1)) D -
      (E.k : ℝ) * B (aux_sym_347 K t) D) := by
    intro D
    simp only [aux_sym_9065, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def]
    push_cast
    ring
  refine ⟨fun D hD => ?_, hff, ?_⟩
  · have h := hon.alg_hom_fld_19 (E.k : ℝ) (aux_le_lem_2064 k aux_sym_3262 ht hg E hE.can) D hD
    rw [aux_sym_8385]
    linarith
  · rw [hB.symm, aux_sym_8385, hB.symm (aux_sym_347 K t) (aux_sym_347 K t), hff, hB.symm]
    have h := hon.fibre
    rw [hl, AuxNs84.aux_lem_9692, k.aux_sym_5632.fld_1093 Ω F E.X] at h
    push_cast at h
    linear_combination (1 / 3 : ℝ) * h

end aux_sym_5167.AuxNs6225.AuxNs18
