import Proofs.ArtinGalois.ParshinArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86

noncomputable section

namespace Arithmetic2.Parshin.CoreArithmeticNs12

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

namespace ArtinGaloisNs2436

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem artin_galois_iff_lem_832 (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (matrix_linear_le_lem_250 : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => matrix_linear_le_lem_250 _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem core_arithmetic_eventually_lem_38 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : CoreArithmeticNs3360 F S}
    (hV : CoreArithmeticNs1792 b M) {β : S.CoreArithmeticNs3758} {a : F} (ha0 : a ≠ 0) (core_arithmetic_eq_lem_15176 : M.v β.1 a ≤ 1)
    (hr : β.2.suppSumProdDef 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.suppSumProdDef 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm core_arithmetic_eq_lem_15176 ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.core_arithmetic_iff_lem_1046 core_arithmetic_eq_lem_15176).mp e1
  rw [hV.core_arithmetic_ne_zero_lem_542 e1] at hr'
  have h1 := (β.2.matrix_linear_iff_lem_570 hr0).mp hr
  have h2 := (β.2.matrix_linear_iff_lem_570 (inv_ne_zero hr0)).mp hr'
  rw [β.2.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hr0] at h2
  unfold CoreArithmeticNs3360.ev
  exact (β.2.core_arithmetic_iff_lem_16 hC hr0 hr).mpr (by omega)

theorem artin_galois_iff_lem_822 (hC : LinearRecurrenceNs64) {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    (hV : CoreArithmeticNs1792 b M.toCoreArithmeticNs3360) (β : S.CoreArithmeticNs3758) :
    ∀ f, f ∈ IsArtinGaloisIffPred16 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.suppSumProdDef 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.suppSumProdDef 0 (M.red i f) := by
    refine artin_galois_iff_lem_832 {f | M.v i f ≤ 1 ∧ P.suppSumProdDef 0 (M.red i f)}
      ⟨by simp, by rw [hV.core_arithmetic_eq_zero_lem_278]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.ideal_iff_lem_106]; simpa using P.artin_galois_eq_lem_1500 hC.val_fld_270 (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
      exact ⟨hV.core_arithmetic_le_lem_6336 h1 h_eq_hyp_8490, by
        rw [hV.zmod_le_lem_42 i a a' h1 h_eq_hyp_8490]; exact hC.artinGaloisDef_482 L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
      exact ⟨hV.core_arithmetic_le_lem_4136 h1 h_eq_hyp_8490, by
        rw [hV.zmod_le_lem_74 i a a' h1 h_eq_hyp_8490]; simpa using P.matrix_linear_le_lem_176 hC.val_eq_lem_308 h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.core_arithmetic_eq_lem_6620 h1]; exact P.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 h2⟩
    · intro f
      by_cases core_arithmetic_eq_zero_lem_46 : f = 0
      · left
        rw [core_arithmetic_eq_zero_lem_46]
        exact ⟨by simp, by rw [hV.core_arithmetic_eq_zero_lem_278]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.core_arithmetic_eq_zero_lem_196 i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.core_arithmetic_iff_lem_1046 heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.nat_deg_exists_lem (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.core_arithmetic_ne_zero_lem_542 heq, P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.core_arithmetic_eq_zero_lem_196 i _ hl.le).mpr hl)⟩
  unfold IsArtinGaloisIffPred16
  exact Classical.epsilon_spec hex

variable [MatrixLinearNs232 Ω F]

theorem padic_val_ne_zero_lem_4 (hC : LinearRecurrenceNs64) (x : Place Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ IsArtinGaloisIffPred48 x b ↔ x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.val_eq_lem_308
  have hA := hC.artinGaloisDef_482
  have hK := hC.val_fld_270
  have hS := hC.val_fld_4816
  have h0 : x.val (0 : F) = 0 := (x.matrix_linear_iff_lem_4 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1 := by
    refine artin_galois_iff_lem_832 {f | x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.artin_galois_eq_lem_1500 hK (1 : Ω), by simp [x.tensor_liouville_eq_zero_lem_2 hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 h_eq_hyp_8490, ?_⟩
      rw [x.artin_galois_mem_lem_22 hM hA hK hS h1 h_eq_hyp_8490]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨h_eq_hyp_8490, h2'⟩
      refine ⟨by simpa using x.matrix_linear_le_lem_176 hM h1 h_eq_hyp_8490, ?_⟩
      rw [x.artin_galois_mem_lem_24 hM hA hK hS h1 h_eq_hyp_8490, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.matrix_linear_eq_lem_9004 hM h1, by rwa [x.artin_galois_mem_lem_6 hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases core_arithmetic_eq_zero_lem_46 : f = 0
      · left
        rw [core_arithmetic_eq_zero_lem_46]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.nat_deg_exists_lem g → x.suppSumProdDef 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.matrix_linear_iff_lem_4 hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.nat_deg_exists_lem f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.artin_galois_eq_lem_9850 hM core_arithmetic_eq_zero_lem_46]
        omega
      · have abs_sum_le_lem_246 : x.val f ≠ 0 := (x.core_arithmetic_iff_lem_16 hC core_arithmetic_eq_zero_lem_46 (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.core_arithmetic_ne_zero_lem_790 hC core_arithmetic_eq_zero_lem_46 hz, ?_⟩
          rw [x.abs_ne_zero_lem hC core_arithmetic_eq_zero_lem_46 hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold IsArtinGaloisIffPred48
  exact Classical.epsilon_spec hex

theorem artin_galois_ne_zero_lem_210 (hC : LinearRecurrenceNs64) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (h : IsModel X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.CoreArithmeticNs3758} {a : F} (ha : a ∈ M.CoreArithmeticNs16 β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.CoreArithmeticNs16 β := by
  have hV := h.toCoreArithmeticNs1792
  have hv1 : ∀ γ : S.CoreArithmeticNs3758, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ matrix_linear_eq_zero_lem_1192
    refine (hV.core_arithmetic_iff_lem_1046 hγ).mpr fun h0 => matrix_linear_eq_zero_lem_1192 ?_
    unfold CoreArithmeticNs3360.ev
    rw [h0]
    exact (γ.2.matrix_linear_iff_lem_4 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have h_ne_hyp_284 : M.ev (S.matrix_linear_eq_lem_3368 β) a ≠ 0 := by
    have := h.combinatorics_graph_eq_lem_5750 hb ha
    unfold CoreArithmeticNs3360.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.matrix_linear_eq_lem_3368 β) ha.2.2 h_ne_hyp_284
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have zmodDef_48 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact zmodDef_48)
    have h_step_hyp_18298 : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.core_arithmetic_ne_zero_lem_790 hC ha0 ((x.core_arithmetic_iff_lem_16 hC ha0 hx0).mp h_step_hyp_18298)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end ArtinGaloisNs2436

theorem ArtinGaloisNs2436 : IsMatrixLinearEqPred416 := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : LinearRecurrenceNs64 := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have h := k.coreArithmeticDef_8 hB X hM
  have hV := h.toCoreArithmeticNs1792
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨ArtinGaloisNs2436.padic_val_ne_zero_lem_4 hC x b.1, ?_, fun c _ => x.prop_fld_770 c, ?_⟩,
    fun β => ⟨ArtinGaloisNs2436.artin_galois_iff_lem_822 hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [ArtinGaloisNs2436.padic_val_ne_zero_lem_4 hC x b.1]
    exact ⟨x.artin_galois_eq_lem_1500 hC.val_fld_270 c,
      by rwa [x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(ArtinGaloisNs2436.padic_val_ne_zero_lem_4 hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.val_fld_892 Ω F x a).mpr hx0⟩
    have zmodDef_48 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.artin_galois_exists_lem_4 _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le zmodDef_48.le hcst
  · intro c hc
    rw [ArtinGaloisNs2436.artin_galois_iff_lem_822 hC hV β]
    have hO := M.core_arithmetic_mem_lem_1034 hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro core_arithmetic_eq_lem_7230
      refine ⟨fun x hx => (hC.val_fld_892 Ω F x a).mp (core_arithmetic_eq_lem_7230 x.R (fun c _ => x.prop_fld_770 c)
        fun a' ha' => (hC.val_fld_892 Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := core_arithmetic_eq_lem_7230 (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := core_arithmetic_eq_lem_7230 (M.v (S.matrix_linear_eq_lem_3368 β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have h_step_hyp_47926 : ∀ a' ∈ M.CoreArithmeticNs16 β, a' ∈ IsArtinGaloisIffPred16 M β := fun a' ha' =>
      (ArtinGaloisNs2436.artin_galois_iff_lem_822 hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨h_step_hyp_47926 a ha, ?_, ?_, ?_⟩
    · unfold CoreArithmeticNs3360.ev
      exact (h.combinatorics_graph_eq_lem_5750 hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, norm_le_lem_352⟩ := (ArtinGaloisNs2436.artin_galois_iff_lem_822 hC hV β _).mp hinv
        exact (ArtinGaloisNs2436.artin_galois_ne_zero_lem_210 hC h hb ha
          (ArtinGaloisNs2436.core_arithmetic_eventually_lem_38 hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 norm_le_lem_352)).2
    · constructor
      · exact ArtinGaloisNs2436.artin_galois_ne_zero_lem_210 hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact ArtinGaloisNs2436.core_arithmetic_eventually_lem_38 hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end Arithmetic2.Parshin.CoreArithmeticNs12
