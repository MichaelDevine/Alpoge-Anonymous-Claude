import Proofs.IntermediateField.IntermediateFieldValuationPoly13
import Proofs.Valuation.ValuationRingHomAlgHomEq

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open scoped NNReal Classical

theorem sum_eq_of_finset_lem_29 {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem sum_eq_lem_378 {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem sum_eq_lem_128 {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (hC : AuxNs2638) (C : aux_sym_9762 k F → Prop)
include hC

theorem aux_lem_19470 {a : F} (ha : a ≠ 0) : {x | C x ∧ x.aux_sym_61 a ≠ 0}.Finite :=
  (hC.fld_2726 k F a ha).subset fun _ h => h.2

theorem aux_lem_11892 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.aux_sym_61 (a * a') = ∑ᶠ (x) (_ : C x), x.aux_sym_61 a + ∑ᶠ (x) (_ : C x), x.aux_sym_61 a' := by
  rw [← sum_eq_lem_128 C (aux_lem_19470 hC C ha) (aux_lem_19470 hC C ha')]
  simp only [hC.aux_sym_7194 k F _ a a' ha ha']

theorem alg_hom_eq_zero_lem_7 {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.aux_sym_61 (algebraMap k F c) = 0 := by
  simp [hC.fld_124 k F _ c hc]

theorem aux_le_lem_6204 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.aux_decl_218 0 a) {y : aux_sym_9762 k F} (hy : C y) :
    y.aux_sym_61 a ≤ ∑ᶠ (x) (_ : C x), x.aux_sym_61 a := by
  rw [sum_eq_of_finset_lem_29 C _ (insert y (aux_lem_19470 hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : aux_sym_9762 k F => x.aux_sym_61 a) (fun x hx => ?_) (by simp [hy])
  exact (x.aux_iff_lem_967 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem aux_le_lem_10130 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.aux_decl_218 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.aux_sym_61 a := by
  rw [sum_eq_of_finset_lem_29 C _ (aux_lem_19470 hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.aux_iff_lem_967 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem aux_lem_24872 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : aux_sym_9762 k F, ¬x.aux_decl_218 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.fld_1799 k F a h
  exact ha c hc

omit hC in
theorem of_alg_hom_lem_203 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := AuxNs699.fld_78 (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.aux_sym_5167.AuxNs6291.AuxNs2722.aux_le_lem_15 (h : AuxNs2722 L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.aux_sym_5167.AuxNs6291.AuxNs2722.aux_le_lem_1249 (h : AuxNs2722 L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.aux_le_lem_15 l)

theorem _root_.aux_sym_5167.AuxNs6291.AuxNs2722.aux_eq_lem_8815 (h : AuxNs2722 L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra aux_sym_8036
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 aux_sym_8036)] at this
  exact lt_irrefl _ this

theorem _root_.aux_sym_5167.AuxNs6291.AuxNs2722.iff_of_alg_hom_lem_24 (h : AuxNs2722 L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.aux_sym_5167.AuxNs6291.AuxNs2722.aux_lem_595 (h : AuxNs2722 L b) : Infinite L := by
  have := h.char
  infer_instance

theorem iff_of_valuation_nnreal_lem_6 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    valuationNnrealFinsetDef_2 v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [valuationNnrealFinsetDef_2]

theorem le_of_valuation_nnreal_lem_3 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ valuationNnrealFinsetDef_2 v a :=
  iff_of_valuation_nnreal_lem_6.1 le_rfl i

theorem iff_of_valuation_nnreal_lem_8 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    valuationNnrealFinsetDef_2 v a < s ↔ ∀ i, v i a < s := by simp [valuationNnrealFinsetDef_2, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : AuxNs5357 L} (V : AuxStruct285 F S)

theorem aux_eq_lem_14890 (β : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) : V.Loc (S.aux_sym_2786 β) C = V.Loc β C := by
  ext a
  simp only [AuxStruct285.Loc, Set.mem_setOf_eq, S.aux_sym_5386 β]
  tauto

theorem aux_lem_29850 {f : F} {β : S.aux_sym_10325} (h : V.aux_sym_8954 f β) : V.AuxNs6868 Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem aux_lem_13780 {f : F} {β β' : S.aux_sym_10325} (h : V.AuxNs6868 Ω f β β') : V.AuxNs6868 Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem aux_lem_8169 {f : F} {β β' β'' : S.aux_sym_10325} (h : V.AuxNs6868 Ω f β β') (h' : V.AuxNs6868 Ω f β' β'') :
    V.AuxNs6868 Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def valuationSubringDef [AuxNs699 Ω F] (hC : AuxNs2638) (β : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.aux_sym_1014 hC.aux_sym_7194 (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.aux_sym_1816 hC.fld_124 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.aux_sym_3120 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.aux_sym_7075 hC.aux_sym_7194 (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem alg_hom_mem_lem_27 [AuxNs699 Ω F] (hC : AuxNs2638) (hV : AuxStruct159 b V) (β : S.aux_sym_10325) (C : aux_sym_9762 Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.aux_sym_1816 hC.fld_124 c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem aux_eq_lem_10310 (hb : AuxNs2722 L b) {β : S.aux_sym_10325} {C : aux_sym_9762 Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.aux_sym_2786 β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.aux_sym_2786 β) a := by
  obtain ⟨x, hx⟩ := h.aux_sym_6565
  exact hb.aux_eq_lem_8815 ((h.value a ha).2 x hx) ((h'.value a (by rwa [aux_eq_lem_14890])).2 x hx)

end aux_sym_5167.AuxNs6291.AuxNs6813
