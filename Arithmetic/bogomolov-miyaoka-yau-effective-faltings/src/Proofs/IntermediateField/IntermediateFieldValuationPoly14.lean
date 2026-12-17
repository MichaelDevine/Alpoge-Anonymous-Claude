import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : AuxNs5357 L} {V : AuxStruct285 F S} {β : S.aux_sym_10325}

theorem aux_lem_3412 (hV : AuxStruct159 b V) {a : F} (h : V.v β.1 a < 1) : V.AuxNs6466 β a :=
  ⟨h.le, Or.inl ((hV.aux_sym_2057 _ _ h.le).2 h)⟩

theorem aux_lem_9417 {a : F} (h : V.AuxNs6466 β a) : V.aux_sym_8954 a β := β.2.aux_lem_27824 (by norm_num) h.2

theorem aux_iff_lem_1017 (hC : AuxNs2638) {a : F} : V.AuxNs6466 β a ↔ V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, aux_lem_9417 h, (β.2.aux_iff_lem_8 hC (aux_lem_9417 h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.aux_iff_lem_8 hC h.2.1).1 h.2.2⟩⟩

theorem aux_lem_21568 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a a' : F} (h : V.AuxNs6466 β a) (h' : V.AuxNs6466 β a') :
    V.AuxNs6466 β (a + a') :=
  ⟨hV.aux_le_lem_9934 h.1 h'.1, by rw [hV.aux_sym_3771 _ _ _ h.1 h'.1]; exact hC.aux_sym_3120 _ _ _ _ _ _ h.2 h'.2⟩

theorem aux_lem_6051 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a a' : F} (h : V.AuxNs6466 β a) (h' : V.AuxNs6466 β a') :
    V.AuxNs6466 β (a - a') :=
  ⟨hV.aux_le_lem_7799 h.1 h'.1, by rw [hV.aux_eq_lem_5028 h.1 h'.1]; exact β.2.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h.2 h'.2⟩

theorem aux_lem_16572 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a a' : F} (h : V.AuxNs6466 β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.aux_sym_8954 a' β) : V.AuxNs6466 β (a * a') :=
  ⟨hV.aux_le_lem_6363 h.1 h1, by rw [hV.aux_sym_6601 _ _ _ h.1 h1]; simpa using β.2.aux_sym_1014 hC.aux_sym_7194 h.2 h2⟩

theorem alg_hom_le_lem_30 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.aux_sym_8954 (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold AuxStruct285.aux_sym_8954
  rw [hV.alg_hom_eq_lem_282 (hb.aux_le_lem_15 l) hl]
  exact β.2.aux_sym_1816 hC.fld_124 l

theorem aux_lem_9901 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.aux_sym_8954 a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.aux_sym_8954 (a + a') β :=
  ⟨hV.aux_le_lem_9934 h.1 h'.1, by
    unfold AuxStruct285.aux_sym_8954; rw [hV.aux_sym_3771 _ _ _ h.1 h'.1]; exact hC.aux_sym_3120 _ _ _ _ _ _ h.2 h'.2⟩

theorem aux_lem_30819 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.aux_sym_8954 a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.aux_sym_8954 (a * a') β :=
  ⟨hV.aux_le_lem_6363 h.1 h'.1, by
    unfold AuxStruct285.aux_sym_8954; rw [hV.aux_sym_6601 _ _ _ h.1 h'.1]; simpa using β.2.aux_sym_1014 hC.aux_sym_7194 h.2 h'.2⟩

theorem alg_hom_iff_lem_44 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {c : Ω} :
    V.AuxNs6466 β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => aux_lem_3412 hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.alg_hom_eq_lem_282 (hb.aux_le_lem_15 l) hl] at h2
  simpa [β.2.eq_zero_of_alg_hom_lem_28 hC.fld_124 h2] using hl

theorem aux_lem_10898 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) : ¬V.AuxNs6466 β 1 := by
  simpa using (alg_hom_iff_lem_44 (β := β) (c := 1) hC hb hV).not

theorem aux_lem_26386 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β) (h' : ¬V.AuxNs6466 β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.aux_sym_8954 a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (aux_lem_3412 hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.aux_iff_lem_2068 h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold AuxStruct285.aux_sym_8954
  rw [hV.aux_eq_lem_11444 h1]
  refine β.2.aux_lem_32867 hC h0 ?_
  have h2 := (β.2.aux_iff_lem_967 h0).1 h.2
  have h3 : ¬(1 ≤ β.2.aux_sym_61 (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem aux_lem_27851 (hC : AuxNs2638) (hV : AuxStruct159 b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.aux_sym_8954 a β) : V.AuxNs6466 β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.aux_iff_lem_2068 h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.aux_eq_lem_11444 h, β.2.aux_eq_lem_15486 hC.aux_sym_7194 h0]
  have : ¬(0 ≤ β.2.aux_sym_61 (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem aux_lem_30433 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β) :
    V.AuxNs6466 β (a - aux_sym_2745 Ω (V.ev β a)) := by
  have h1 : V.v β.1 (aux_sym_2745 Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.aux_le_lem_15 _
  refine ⟨hV.aux_le_lem_7799 h.1 h1, ?_⟩
  rw [hV.aux_eq_lem_5028 h.1 h1, hV.aux_sym_4371]
  exact β.2.alg_hom_lem_99 hC h.2

theorem alg_hom_iff_lem_65 (hC : AuxNs2638) (hb : AuxNs2722 L b) (hV : AuxStruct159 b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.aux_sym_8954 a β)
    (c : Ω) : V.AuxNs6466 β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← alg_hom_iff_lem_44 (β := β) hC hb hV, map_sub]
  have h1 := aux_lem_30433 hC hb hV h
  exact ⟨fun h2 => by simpa using aux_lem_6051 hC hV h1 h2, fun h2 => by simpa using aux_lem_6051 hC hV h1 h2⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
