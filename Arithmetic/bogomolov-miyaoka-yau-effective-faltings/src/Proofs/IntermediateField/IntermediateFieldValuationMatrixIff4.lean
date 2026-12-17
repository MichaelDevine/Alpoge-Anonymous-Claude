import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_8467

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem aux_iff_lem_1987 (s : Set F) (h0 : (0 : F) ∈ s) (h1 : (1 : F) ∈ s)
    (aux_sym_1264 : ∀ a a', a ∈ s → a' ∈ s → a + a' ∈ s) (hmul : ∀ a a', a ∈ s → a' ∈ s → a * a' ∈ s)
    (hneg : ∀ a, a ∈ s → -a ∈ s) (hinv : ∀ a, a ∈ s ∨ a⁻¹ ∈ s) :
    ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ f ∈ s :=
  ⟨{ carrier := s, zero_mem' := h0, one_mem' := h1, add_mem' := fun ha hb => aux_sym_1264 _ _ ha hb,
     mul_mem' := fun ha hb => hmul _ _ ha hb, neg_mem' := fun ha => hneg _ ha,
     mem_or_inv_mem' := hinv }, fun _ => Iff.rfl⟩

theorem aux_ne_zero_lem_276 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct285 F S}
    (hV : AuxStruct159 b M) {β : S.aux_sym_10325} {a : F} (ha0 : a ≠ 0) (aux_sym_6589 : M.v β.1 a ≤ 1)
    (hr : β.2.aux_decl_218 0 (M.red β.1 a)) (hv' : M.v β.1 a⁻¹ ≤ 1) (hr' : β.2.aux_decl_218 0 (M.red β.1 a⁻¹)) :
    M.ev β a ≠ 0 := by
  have hpos : 0 < M.v β.1 a := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  rw [map_inv₀] at hv'
  have e1 : M.v β.1 a = 1 := le_antisymm aux_sym_6589 ((inv_le_one₀ hpos).mp hv')
  have hr0 : M.red β.1 a ≠ 0 := (hV.aux_iff_lem_2068 aux_sym_6589).mp e1
  rw [hV.aux_eq_lem_11444 e1] at hr'
  have h1 := (β.2.aux_iff_lem_967 hr0).mp hr
  have h2 := (β.2.aux_iff_lem_967 (inv_ne_zero hr0)).mp hr'
  rw [β.2.aux_eq_lem_15486 hC.aux_sym_7194 hr0] at h2
  unfold AuxStruct285.ev
  exact (β.2.aux_iff_lem_31 hC hr0 hr).mpr (by omega)

theorem iff_of_valuation_nnreal_lem_9 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    (hV : AuxStruct159 b M.toAuxStruct285) (β : S.aux_sym_10325) :
    ∀ f, f ∈ auxDef_2326 M β ↔ M.v β.1 f ≤ 1 ∧ β.2.aux_decl_218 0 (M.red β.1 f) := by
  obtain ⟨i, P⟩ := β
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ M.v i f ≤ 1 ∧ P.aux_decl_218 0 (M.red i f) := by
    refine aux_iff_lem_1987 {f | M.v i f ≤ 1 ∧ P.aux_decl_218 0 (M.red i f)}
      ⟨by simp, by rw [hV.aux_eq_zero_lem_566]; exact Or.inl rfl⟩
      ⟨by simp, by rw [hV.aux_lem_22769]; simpa using P.aux_sym_1816 hC.fld_124 (1 : L)⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
      exact ⟨hV.aux_le_lem_9934 h1 h_step_48525, by
        rw [hV.aux_sym_3771 i a a' h1 h_step_48525]; exact hC.aux_sym_3120 L (S.K i) P 0 _ _ h2 h2'⟩
    · rintro a a' ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
      exact ⟨hV.aux_le_lem_6363 h1 h_step_48525, by
        rw [hV.aux_sym_6601 i a a' h1 h_step_48525]; simpa using P.aux_sym_1014 hC.aux_sym_7194 h2 h2'⟩
    · rintro a ⟨h1, h2⟩
      exact ⟨by rwa [Valuation.map_neg], by rw [hV.aux_eq_lem_4339 h1]; exact P.aux_sym_7075 hC.aux_sym_7194 h2⟩
    · intro f
      by_cases aux_sym_706 : f = 0
      · left
        rw [aux_sym_706]
        exact ⟨by simp, by rw [hV.aux_eq_zero_lem_566]; exact Or.inl rfl⟩
      rcases lt_trichotomy (M.v i f) 1 with hlt | heq | hgt
      · left
        exact ⟨hlt.le, Or.inl ((hV.aux_sym_2057 i f hlt.le).mpr hlt)⟩
      · have hr0 : M.red i f ≠ 0 := (hV.aux_iff_lem_2068 heq.le).mp heq
        have hinv : M.v i f⁻¹ = 1 := by rw [map_inv₀, heq, inv_one]
        rcases le_or_gt 0 (P.aux_sym_61 (M.red i f)) with hp | hp
        · left
          exact ⟨heq.le, Or.inr hp⟩
        · right
          refine ⟨hinv.le, Or.inr ?_⟩
          rw [hV.aux_eq_lem_11444 heq, P.aux_eq_lem_15486 hC.aux_sym_7194 hr0]
          omega
      · right
        have hl : M.v i f⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
        exact ⟨hl.le, Or.inl ((hV.aux_sym_2057 i _ hl.le).mpr hl)⟩
  unfold auxDef_2326
  exact Classical.epsilon_spec hex

variable [AuxNs699 Ω F]

theorem aux_lem_13497 (hC : AuxNs2638) (x : aux_sym_9762 Ω F) (b : Valuation Ω ℝ≥0) :
    ∀ f, f ∈ valuationNnrealDef_9 x b ↔ x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1 := by
  have hM := hC.aux_sym_7194
  have hA := hC.aux_sym_3120
  have hK := hC.fld_124
  have hS := hC.aux_sym_7926
  have h0 : x.val (0 : F) = 0 := (x.aux_iff_lem_8 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have hex : ∃ V : ValuationSubring F, ∀ f, f ∈ V ↔ x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1 := by
    refine aux_iff_lem_1987 {f | x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1} ⟨Or.inl rfl, by simp [h0]⟩
      ⟨by simpa using x.aux_sym_1816 hK (1 : Ω), by simp [x.aux_lem_319 hC]⟩ ?_ ?_ ?_ ?_
    · rintro a a' ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
      refine ⟨hA Ω F x 0 _ _ h1 h_step_48525, ?_⟩
      rw [x.aux_lem_530 hM hA hK hS h1 h_step_48525]
      exact (Valuation.map_add _ _ _).trans (max_le h2 h2')
    · rintro a a' ⟨h1, h2⟩ ⟨h_step_48525, h2'⟩
      refine ⟨by simpa using x.aux_sym_1014 hM h1 h_step_48525, ?_⟩
      rw [x.aux_lem_585 hM hA hK hS h1 h_step_48525, map_mul]
      exact mul_le_one' h2 h2'
    · rintro a ⟨h1, h2⟩
      exact ⟨x.aux_sym_7075 hM h1, by rwa [x.aux_eq_lem_77 hC h1, Valuation.map_neg]⟩
    · intro f
      by_cases aux_sym_706 : f = 0
      · left
        rw [aux_sym_706]
        exact ⟨Or.inl rfl, by simp [h0]⟩
      have key : ∀ g : F, 0 < x.aux_sym_61 g → x.aux_decl_218 0 g ∧ b (x.val g) ≤ 1 := fun g hp =>
        ⟨Or.inr hp.le, by rw [(x.aux_iff_lem_8 hC (Or.inr hp.le)).mpr (Or.inr (by omega))]; simp⟩
      rcases lt_trichotomy (x.aux_sym_61 f) 0 with hn | hz | hp
      · right
        apply key
        rw [x.aux_eq_lem_15486 hM aux_sym_706]
        omega
      · have aux_sym_10642 : x.val f ≠ 0 := (x.aux_iff_lem_31 hC aux_sym_706 (Or.inr hz.ge)).mpr hz
        rcases le_or_gt (b (x.val f)) 1 with hb1 | hb1
        · left
          exact ⟨Or.inr hz.ge, hb1⟩
        · right
          refine ⟨x.aux_lem_32867 hC aux_sym_706 hz, ?_⟩
          rw [x.aux_sym_63 hC aux_sym_706 hz, map_inv₀]
          exact (inv_lt_one_of_one_lt₀ hb1).le
      · left
        exact key f hp
  unfold valuationNnrealDef_9
  exact Classical.epsilon_spec hex

theorem ne_zero_of_valuation_alg_hom_lem_3 (hC : AuxNs2638) {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L}
    {M : AuxStruct121 Ω F S} (h : AuxNs6188 X b M) (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    {β : S.aux_sym_10325} {a : F} (ha : a ∈ M.AuxStruct4 β) (he : M.ev β a ≠ 0) : a ≠ 0 ∧ a⁻¹ ∈ M.AuxStruct4 β := by
  have hV := h.toAuxStruct159
  have hv1 : ∀ γ : S.aux_sym_10325, M.v γ.1 a ≤ 1 → M.ev γ a ≠ 0 → M.v γ.1 a = 1 := by
    intro γ hγ aux_sym_7719
    refine (hV.aux_iff_lem_2068 hγ).mpr fun h0 => aux_sym_7719 ?_
    unfold AuxStruct285.ev
    rw [h0]
    exact (γ.2.aux_iff_lem_8 hC (Or.inl rfl)).mpr (Or.inl rfl)
  have e1 := hv1 β ha.2.1 he
  have h_step_34659 : M.ev (S.aux_sym_2786 β) a ≠ 0 := by
    have := h.eq_of_valuation_alg_hom_lem_11 hb ha
    unfold AuxStruct285.ev at he ⊢
    rwa [← this]
  have e2 := hv1 (S.aux_sym_2786 β) ha.2.2 h_step_34659
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at e1
  refine ⟨ha0, fun x hx => ?_, ?_, ?_⟩
  · have hx0 := ha.1 x hx
    have aux_sym_1515 := (h.value β a ha).2 x hx
    have hb1 : b (algebraMap L Ω (β.2.val (M.red β.1 a))) = 1 := hb _ he
    have hxv : b (x.val a) = 1 := by
      rw [← hb1]
      exact Valuation.map_eq_of_sub_lt b (by rw [hb1]; exact aux_sym_1515)
    have h_step_16173 : x.val a ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxv
      exact zero_ne_one hxv
    exact x.aux_lem_32867 hC ha0 ((x.aux_iff_lem_31 hC ha0 hx0).mp h_step_16173)
  · rw [map_inv₀, e1, inv_one]
  · rw [map_inv₀, e2, inv_one]

end aux_sym_8467

theorem aux_sym_8467 : auxDef_3407 := by
  intro k L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC : AuxNs2638 := k.aux_sym_5632
  have h := k.aux_sym_21 hB X hM
  have hV := h.toAuxStruct159
  have hb : ∀ c : L, c ≠ 0 → b.1 (algebraMap L Ω c) = 1 := fun c hc => b.2.1 c hc
  refine ⟨fun x => ⟨aux_sym_8467.aux_lem_13497 hC x b.1, ?_, fun c _ => x.alg_hom_fld_13 c, ?_⟩,
    fun β => ⟨aux_sym_8467.iff_of_valuation_nnreal_lem_9 hC hV β, ?_, ?_, ?_⟩⟩
  · intro c hc
    rw [aux_sym_8467.aux_lem_13497 hC x b.1]
    exact ⟨x.aux_sym_1816 hC.fld_124 c,
      by rwa [x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]⟩
  · intro β hx a ha
    have hx0 := ha.1 x hx
    refine ⟨(aux_sym_8467.aux_lem_13497 hC x b.1 a).mpr ⟨hx0, ?_⟩, (hC.aux_sym_1768 Ω F x a).mpr hx0⟩
    have aux_sym_1515 := (h.value β a ha).2 x hx
    have hcst : b.1 (algebraMap L Ω (β.2.val (M.red β.1 a))) ≤ 1 := b.alg_hom_le_lem _
    calc b.1 (x.val a)
        = b.1 ((x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) +
            algebraMap L Ω (β.2.val (M.red β.1 a))) := by rw [sub_add_cancel]
      _ ≤ max (b.1 (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))))
            (b.1 (algebraMap L Ω (β.2.val (M.red β.1 a)))) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le aux_sym_1515.le hcst
  · intro c hc
    rw [aux_sym_8467.iff_of_valuation_nnreal_lem_9 hC hV β]
    have hO := M.alg_hom_mem_of_valuation_nnreal_lem_2 hC hV β hc
    exact ⟨hO.2.1, (h.value β _ hO).1⟩
  · intro a
    constructor
    · intro ha V _ hV'
      exact hV' a ha
    · intro aux_sym_3246
      refine ⟨fun x hx => (hC.aux_sym_1768 Ω F x a).mp (aux_sym_3246 x.R (fun c _ => x.alg_hom_fld_13 c)
        fun a' ha' => (hC.aux_sym_1768 Ω F x a').mpr (ha'.1 x hx)), ?_, ?_⟩
      · have := aux_sym_3246 (M.v β.1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.1)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
      · have := aux_sym_3246 (M.v (S.aux_sym_2786 β).1).valuationSubring
          (fun c hc => by rw [Valuation.mem_valuationSubring_iff, hV.ext]; exact hc)
          (fun a' ha' => (Valuation.mem_valuationSubring_iff _ _).mpr ha'.2.2)
        exact (Valuation.mem_valuationSubring_iff _ _).mp this
  · intro a ha
    have h_step_42392 : ∀ a' ∈ M.AuxStruct4 β, a' ∈ auxDef_2326 M β := fun a' ha' =>
      (aux_sym_8467.iff_of_valuation_nnreal_lem_9 hC hV β a').mpr ⟨ha'.2.1, (h.value β a' ha').1⟩
    refine ⟨h_step_42392 a ha, ?_, ?_, ?_⟩
    · unfold AuxStruct285.ev
      exact (h.eq_of_valuation_alg_hom_lem_11 hb ha).symm
    · intro hinv
      by_cases ha0 : a = 0
      · rw [ha0, inv_zero]
        exact (M.ring hC β).zero_mem
      · obtain ⟨hi1, aux_sym_3241⟩ := (aux_sym_8467.iff_of_valuation_nnreal_lem_9 hC hV β _).mp hinv
        exact (aux_sym_8467.ne_zero_of_valuation_alg_hom_lem_3 hC h hb ha
          (aux_sym_8467.aux_ne_zero_lem_276 hC hV ha0 ha.2.1 (h.value β a ha).1 hi1 aux_sym_3241)).2
    · constructor
      · exact aux_sym_8467.ne_zero_of_valuation_alg_hom_lem_3 hC h hb ha
      · rintro ⟨ha0, hinv⟩
        exact aux_sym_8467.aux_ne_zero_lem_276 hC hV ha0 ha.2.1 (h.value β a ha).1 hinv.2.1 (h.value β _ hinv).1

end aux_sym_5167.AuxNs6225.AuxNs36
