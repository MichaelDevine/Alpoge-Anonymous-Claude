import Proofs.ArtinGalois.ArtinGaloisNs3152SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open scoped NNReal Classical

theorem sum_mem_lem_402 {α : Type} (C : α → Prop) (φ : α → ℤ) (s : Finset α) (hs : ∀ x, C x → φ x ≠ 0 → x ∈ s) :
    ∑ᶠ (x) (_ : C x), φ x = ∑ x ∈ s with C x, φ x := by
  refine finsum_cond_eq_sum_of_cond_iff φ fun {x} hx => ?_
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨hs x h hx, h⟩, fun h => h.2⟩

theorem sum_eq_lem_1090 {α : Type} {C C' : α → Prop} {φ ψ : α → ℤ} (h : ∀ x, φ x ≠ 0 ∨ ψ x ≠ 0 → (C x ↔ C' x))
    (h' : ∀ x, C x → C' x → φ x = ψ x) : ∑ᶠ (x) (_ : C x), φ x = ∑ᶠ (x) (_ : C' x), ψ x := by
  refine finsum_congr fun x => ?_
  by_cases h1 : C x <;> by_cases h2 : C' x
  · simp [h1, h2, h' x h1 h2]
  · have : φ x = 0 := by by_contra h0; exact h2 ((h x (Or.inl h0)).1 h1)
    simp [h2, this]
  · have : ψ x = 0 := by by_contra h0; exact h1 ((h x (Or.inr h0)).2 h2)
    simp [h1, this]
  · simp [h1, h2]

theorem sum_eq_of_abs_lem_4 {α : Type} (C : α → Prop) {φ ψ : α → ℤ} (h : {x | C x ∧ φ x ≠ 0}.Finite)
    (h' : {x | C x ∧ ψ x ≠ 0}.Finite) :
    ∑ᶠ (x) (_ : C x), (φ x + ψ x) = ∑ᶠ (x) (_ : C x), φ x + ∑ᶠ (x) (_ : C x), ψ x :=
  finsum_mem_add_distrib' (s := {x | C x}) h h'

section Count
variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (hC : LinearRecurrenceNs64) (C : Place k F → Prop)
include hC

theorem abs_sum_ne_zero_lem_6 {a : F} (ha : a ≠ 0) : {x | C x ∧ x.nat_deg_exists_lem a ≠ 0}.Finite :=
  (hC.val_fld_6160 k F a ha).subset fun _ h => h.2

theorem core_arithmetic_eq_lem_9190 {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem (a * a') = ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem a + ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem a' := by
  rw [← sum_eq_of_abs_lem_4 C (abs_sum_ne_zero_lem_6 hC C ha) (abs_sum_ne_zero_lem_6 hC C ha')]
  simp only [hC.val_eq_lem_308 k F _ a a' ha ha']

theorem core_arithmetic_ne_zero_lem_214 {c : k} (hc : c ≠ 0) : ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem (algebraMap k F c) = 0 := by
  simp [hC.val_fld_270 k F _ c hc]

theorem core_arithmetic_le_lem_4054 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.suppSumProdDef 0 a) {y : Place k F} (hy : C y) :
    y.nat_deg_exists_lem a ≤ ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem a := by
  rw [sum_mem_lem_402 C _ (insert y (abs_sum_ne_zero_lem_6 hC C ha).toFinset) fun x h1 h2 => by simp [h1, h2]]
  refine Finset.single_le_sum (f := fun x : Place k F => x.nat_deg_exists_lem a) (fun x hx => ?_) (by simp [hy])
  exact (x.matrix_linear_iff_lem_570 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem core_arithmetic_le_lem_6458 {a : F} (ha : a ≠ 0) (hp : ∀ x, C x → x.suppSumProdDef 0 a) : 0 ≤ ∑ᶠ (x) (_ : C x), x.nat_deg_exists_lem a := by
  rw [sum_mem_lem_402 C _ (abs_sum_ne_zero_lem_6 hC C ha).toFinset fun x h1 h2 => by simp [h1, h2]]
  exact Finset.sum_nonneg fun x hx => (x.matrix_linear_iff_lem_570 ha).1 (hp x (Finset.mem_filter.1 hx).2)

theorem matrix_linear_exists_lem_1142 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : ∃ x : Place k F, ¬x.suppSumProdDef 0 a := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := hC.val_fld_4084 k F a h
  exact ha c hc

omit hC in
theorem core_arithmetic_eq_lem_23400 {a : F} (ha : ∀ c : k, a ≠ algebraMap k F c) : Transcendental k a := by
  intro h
  have := MatrixLinearNs232.val_fld_182 (k := k) (F := F)
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 h1
  exact ha c hc.symm

end Count

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem _root_.Arithmetic2.CoreArithmeticNs3662.CoreArithmeticCountNs.abelian_heights_le_lem_6 (h : CoreArithmeticCountNs L b) (l : L) : b (algebraMap L Ω l) ≤ 1 := by
  by_cases hl : l = 0
  · simp [hl]
  · exact (h.const l hl).le

theorem _root_.Arithmetic2.CoreArithmeticNs3662.CoreArithmeticCountNs.core_arithmetic_le_lem_884 (h : CoreArithmeticCountNs L b) {c : Ω} {l : L} (hc : b (c - algebraMap L Ω l) < 1) :
    b c ≤ 1 := by
  simpa using b.map_add_le hc.le (h.abelian_heights_le_lem_6 l)

theorem _root_.Arithmetic2.CoreArithmeticNs3662.CoreArithmeticCountNs.core_arithmetic_le_lem_3692 (h : CoreArithmeticCountNs L b) {c : Ω} {l l' : L}
    (hc : b (c - algebraMap L Ω l) < 1) (hc' : b (c - algebraMap L Ω l') < 1) : l = l' := by
  by_contra coeff_ne_zero_of_val_lem
  have := b.map_sub_lt hc' hc
  rw [sub_sub_sub_cancel_left, ← map_sub, h.const _ (sub_ne_zero.2 coeff_ne_zero_of_val_lem)] at this
  exact lt_irrefl _ this

theorem _root_.Arithmetic2.CoreArithmeticNs3662.CoreArithmeticCountNs.core_arithmetic_iff_lem_628 (h : CoreArithmeticCountNs L b) {c : Ω} {l : L}
    (hc : b (c - algebraMap L Ω l) < 1) : b c = 1 ↔ l ≠ 0 := by
  constructor
  · rintro h1 rfl
    simp [h1] at hc
  · intro hl
    have := b.map_add_eq_of_lt_right (x := c - algebraMap L Ω l) (y := algebraMap L Ω l) (by rwa [h.const l hl])
    simpa [h.const l hl] using this

theorem _root_.Arithmetic2.CoreArithmeticNs3662.CoreArithmeticCountNs.core_arithmetic_eq_lem_294 (h : CoreArithmeticCountNs L b) : Infinite L := by
  have := h.char
  infer_instance

theorem core_arithmetic_iff_lem_324 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} :
    coreArithmeticDef_744 v a ≤ s ↔ ∀ i, v i a ≤ s := by simp [coreArithmeticDef_744]

theorem core_arithmetic_iff_lem_194 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) (i : ι) : v i a ≤ coreArithmeticDef_744 v a :=
  core_arithmetic_iff_lem_324.1 le_rfl i

theorem core_arithmetic_iff_lem_974 {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0} {a : F} {s : ℝ≥0} (hs : 0 < s) :
    coreArithmeticDef_744 v a < s ↔ ∀ i, v i a < s := by simp [coreArithmeticDef_744, Finset.sup_lt_iff (show (⊥ : ℝ≥0) < s from hs)]

variable {S : MatrixLinearNs2202 L} (V : CoreArithmeticNs3360 F S)

theorem core_arithmetic_eq_lem_23090 (β : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) : V.Loc (S.matrix_linear_eq_lem_3368 β) C = V.Loc β C := by
  ext a
  simp only [CoreArithmeticNs3360.Loc, Set.mem_setOf_eq, S.prop_fld_1118 β]
  tauto

theorem core_arithmetic_eq_lem_23088 {f : F} {β : S.CoreArithmeticNs3758} (h : V.MatrixLinearNs2330 f β) : V.CoreArithmeticNs3992 Ω f β β := ⟨h, h, fun _ _ => rfl⟩

variable {V} in
theorem core_arithmetic_eq_lem_10634 {f : F} {β β' : S.CoreArithmeticNs3758} (h : V.CoreArithmeticNs3992 Ω f β β') : V.CoreArithmeticNs3992 Ω f β' β :=
  ⟨h.2.1, h.1, fun a ha => (h.2.2 a ha).symm⟩

variable {V} in
theorem core_arithmetic_prop_lem_946 {f : F} {β β' β'' : S.CoreArithmeticNs3758} (h : V.CoreArithmeticNs3992 Ω f β β') (h' : V.CoreArithmeticNs3992 Ω f β' β'') :
    V.CoreArithmeticNs3992 Ω f β β'' := ⟨h.1, h'.2.1, fun a ha => (h.2.2 a ha).trans (h'.2.2 a ha)⟩

def coreArithmeticDef_346 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (β : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) : Subring F where
  carrier := V.Loc β C
  mul_mem' ha hb := ⟨fun x hx => by simpa using x.matrix_linear_le_lem_176 hC.val_eq_lem_308 (ha.1 x hx) (hb.1 x hx),
    by rw [map_mul]; exact mul_le_one' ha.2.1 hb.2.1, by rw [map_mul]; exact mul_le_one' ha.2.2 hb.2.2⟩
  one_mem' := ⟨fun x _ => by simpa using x.artin_galois_eq_lem_1500 hC.val_fld_270 1, by simp, by simp⟩
  add_mem' ha hb := ⟨fun x hx => hC.artinGaloisDef_482 _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
    Valuation.map_add_le _ ha.2.1 hb.2.1, Valuation.map_add_le _ ha.2.2 hb.2.2⟩
  zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp, by simp⟩
  neg_mem' ha := ⟨fun x hx => x.matrix_linear_eq_lem_9004 hC.val_eq_lem_308 (ha.1 x hx), by simpa using ha.2.1, by simpa using ha.2.2⟩

theorem matrix_linear_mem_lem_1210 [MatrixLinearNs232 Ω F] (hC : LinearRecurrenceNs64) (hV : CoreArithmeticNs1792 b V) (β : S.CoreArithmeticNs3758) (C : Place Ω F → Prop) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ V.Loc β C :=
  ⟨fun x _ => x.artin_galois_eq_lem_1500 hC.val_fld_270 c, by rwa [hV.ext], by rwa [hV.ext]⟩

variable {V} in
theorem core_arithmetic_eq_lem_15978 (hb : CoreArithmeticCountNs L b) {β : S.CoreArithmeticNs3758} {C : Place Ω F → Prop} (h : V.Germ b β C)
    (h' : V.Germ b (S.matrix_linear_eq_lem_3368 β) C) {a : F} (ha : a ∈ V.Loc β C) : V.ev β a = V.ev (S.matrix_linear_eq_lem_3368 β) a := by
  obtain ⟨x, hx⟩ := h.core_arithmetic_le_of_exp_norm_lem
  exact hb.core_arithmetic_le_lem_3692 ((h.value a ha).2 x hx) ((h'.value a (by rwa [core_arithmetic_eq_lem_23090])).2 x hx)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
