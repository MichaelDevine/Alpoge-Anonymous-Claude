import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldDerivation4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace aux_sym_8266.V.WeierstrassNumberFieldNs3

open Polynomial WeierstrassCurve.Affine NumberField Height

noncomputable section

section Basic

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma eval_eq_lem_16 (l x : F) : (f l).eval x = x * (x - 1) * (x - l) := by
  simp [f]

lemma eval_eq_lem_128 (l x : F) : (derivative (f l)).eval x = 3 * x ^ 2 + 2 * aux_decl_67 l * x + l := by
  simp [f, aux_decl_67, derivative_mul]
  ring

lemma aux_le_lem_10694 (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (auxDef_8330 l C).ncard ≤ aux_sym_61 l C := by
  unfold aux_sym_61
  calc (auxDef_8330 l C).ncard ≤ (C : Set (aux_sym_7379 l).toAffine.Point).ncard :=
        Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    _ = Nat.card C := (Nat.card_coe_set_eq _).symm

lemma aux_lem_24202 (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] :
    (auxDef_8330 l C).Finite :=
  (Set.toFinite (C : Set (aux_sym_7379 l).toAffine.Point)).sdiff

lemma aux_lem_281 (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] : 0 < aux_sym_61 l C :=
  Nat.card_pos

lemma aux_eq_zero_lem_981 (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    {T : (aux_sym_7379 l).toAffine.Point} (hT : T ∈ C) : aux_sym_61 l C • T = 0 := by
  have h := congrArg Subtype.val (card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩))
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h
  exact h

end Basic

section Sums

variable {F : Type} [Field F]

lemma sum_le_lem_49 (w : AbsoluteValue F ℝ) {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F)
    (B : ℝ) (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ s.ncard * B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs, Set.ncard_eq_toFinset_card s hs]
  calc w (∑ i ∈ hs.toFinset, g i) ≤ ∑ i ∈ hs.toFinset, w (g i) := w.sum_le _ _
    _ ≤ ∑ i ∈ hs.toFinset, B := Finset.sum_le_sum (fun i hi => hB i (hs.mem_toFinset.mp hi))
    _ = hs.toFinset.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

lemma sum_le_lem_93 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    {α : Type*} {s : Set α} (hs : s.Finite) (g : α → F) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, w (g i) ≤ B) : w (∑ᶠ i ∈ s, g i) ≤ B := by
  rw [finsum_mem_eq_finite_toFinset_sum g hs]
  exact Finset.sum_induction _ (fun z => w z ≤ B)
    (fun a b ha hb => (hna a b).trans (max_le ha hb)) (by simpa using hB0)
    (fun i hi => hB i (hs.mem_toFinset.mp hi))

lemma aux_le_lem_10628 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a + b) ≤ B :=
  (hna a b).trans (max_le ha hb)

lemma aux_le_lem_2990 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {a b : F}
    {B : ℝ} (ha : w a ≤ B) (hb : w b ≤ B) : w (a - b) ≤ B := by
  rw [sub_eq_add_neg]
  exact aux_le_lem_10628 w hna ha (by rwa [AbsoluteValue.map_neg])

lemma aux_le_lem_7540 (w : AbsoluteValue F ℝ) {a b : F} {A B : ℝ} (ha : w a ≤ A) (hb : w b ≤ B)
    (hA : 0 ≤ A) : w (a * b) ≤ A * B := by
  rw [map_mul]
  exact mul_le_mul ha hb (w.nonneg _) hA

lemma aux_le_lem_8929 (w : AbsoluteValue F ℝ) {a : F} {A : ℝ} (ha : w a ≤ A) (k : ℕ) :
    w (a ^ k) ≤ A ^ k := by
  rw [map_pow]
  exact pow_le_pow_left₀ (w.nonneg _) ha k

lemma aux_le_lem_6433 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) [k.AtLeastTwo]
    {a : F} {B : ℝ} (ha : w a ≤ B) : w ((OfNat.ofNat k : F) * a) ≤ B := by
  have h : w ((k : F) * a) ≤ B := by
    rw [map_mul]
    calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
      _ = B := one_mul B
  exact h

lemma aux_le_lem_7981 (w : AbsoluteValue F ℝ) (hint : ∀ k : ℕ, w (k : F) ≤ 1) (k : ℕ) {a : F} {B : ℝ}
    (ha : w a ≤ B) : w ((k : F) * a) ≤ B := by
  rw [map_mul]
  calc w (k : F) * w a ≤ 1 * B := mul_le_mul (hint k) ha (w.nonneg _) zero_le_one
    _ = B := one_mul B

end Sums

def valuationDef_3 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation aux_sym_1797 Γ₀) (l : aux_sym_1797), l ≠ 0 → l ≠ 1 →
    ∀ (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (aux_sym_10735 T) * v (n : aux_sym_1797) ^ 2 ≤ max 1 (v l)

def complexNormDef_7 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖aux_sym_10735 T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

section AuxNs2209

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

def valuationNnrealDef_2 (w : FinitePlace F) : Valuation F NNReal where
  toFun x := ⟨w x, w.val.nonneg x⟩
  map_zero' := NNReal.eq (map_zero w)
  map_one' := NNReal.eq (map_one w)
  map_mul' x y := NNReal.eq (map_mul w x y)
  map_add_le_max' x y := by
    have h : w (x + y) ≤ max (w x) (w y) := w.add_le x y
    rcases le_total (w x) (w y) with hxy | hxy
    · have h2 : w (x + y) ≤ w y := h.trans (max_eq_right hxy).le
      exact le_max_of_le_right (NNReal.coe_le_coe.mp h2)
    · have h2 : w (x + y) ≤ w x := h.trans (max_eq_left hxy).le
      exact le_max_of_le_left (NNReal.coe_le_coe.mp h2)

lemma nnreal_eq_of_place_lem (w : FinitePlace F) (x : F) : ((valuationNnrealDef_2 w x : NNReal) : ℝ) = w x := rfl

lemma le_of_place_lem_4 (hC : valuationDef_3) (w : FinitePlace F) {l : F} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    {T : (aux_sym_7379 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_step_29166 : n • T = 0) (hT : T ≠ 0) :
    w (aux_sym_10735 T) * w (n : F) ^ 2 ≤ max 1 (w l) := by
  have h := NNReal.coe_le_coe.mpr (hC F NNReal (valuationNnrealDef_2 w) l h_step_17229 aux_sym_2961 T n hn h_step_29166 hT)
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_max, NNReal.coe_one, nnreal_eq_of_place_lem] at h
  exact h

lemma aux_sym_166 {K : Type} [Field K] [DecidableEq K] {W₁ W₂ : WeierstrassCurve K} (h : W₁ = W₂)
    (T : W₁.toAffine.Point) (n : ℕ) :
    ∃ T' : W₂.toAffine.Point, aux_sym_10735 T' = aux_sym_10735 T ∧ (n • T = 0 → n • T' = 0) ∧ (T ≠ 0 → T' ≠ 0) := by
  subst h
  exact ⟨T, rfl, id, id⟩

lemma aux_eq_lem_5140 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    (T : (aux_sym_7379 l).toAffine.Point) : aux_sym_10735 (aux_sym_10091 l L T) = algebraMap F L (aux_sym_10735 T) := by
  cases T with
  | zero => simp [aux_sym_10735, aux_sym_10091]; rfl
  | some x y h => rfl

lemma aux_ne_zero_lem_916 (l : F) (L : Type) [Field L] [Algebra F L] [DecidableEq L]
    {T : (aux_sym_7379 l).toAffine.Point} (hT : T ≠ 0) : aux_sym_10091 l L T ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h => exact Point.some_ne_zero _

lemma le_of_place_lem_3 (hC : complexNormDef_7) (w : InfinitePlace F) {l : F} (h_step_17229 : l ≠ 0) (aux_sym_2961 : l ≠ 1)
    {T : (aux_sym_7379 l).toAffine.Point} {n : ℕ} (hn : 0 < n) (h_step_29166 : n • T = 0) (hT : T ≠ 0) :
    w (aux_sym_10735 T) ≤ 15 * (n : ℝ) ^ 2 * max 1 (w l) := by
  let _ : Algebra F ℂ := w.embedding.toAlgebra
  have hE : (aux_sym_7379 l).baseChange ℂ = aux_sym_7379 (w.embedding l) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, aux_sym_7379, aux_decl_67,
      RingHom.algebraMap_toAlgebra, map_zero, map_neg, map_add, map_one]
  obtain ⟨T', hx', hn', hT'⟩ := aux_sym_166 hE (aux_sym_10091 l ℂ T) n
  have h0 : w.embedding l ≠ 0 := (_root_.map_ne_zero _).mpr h_step_17229
  have h1 : w.embedding l ≠ 1 := by
    intro h
    apply aux_sym_2961
    apply w.embedding.injective
    rw [h, map_one]
  have hnb : n • aux_sym_10091 l ℂ T = 0 := by rw [← map_nsmul, h_step_29166, map_zero]
  have hc := hC (w.embedding l) h0 h1 T' n hn (hn' hnb) (hT' (aux_ne_zero_lem_916 l ℂ hT))
  rw [hx', aux_eq_lem_5140, RingHom.algebraMap_toAlgebra, w.norm_embedding_eq, w.norm_embedding_eq] at hc
  exact hc

end AuxNs2209

section AuxNs985

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
  (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point)

lemma aux_sym_5281 (hn : (aux_sym_61 l C : F) ≠ 0) :
    P l C = (aux_decl_67 l - 3 * aux_sym_10903 l C) * (3 * (aux_sym_61 l C : F))⁻¹ + l := by
  unfold P p
  field_simp

lemma aux_eq_lem_4855 (hn : (aux_sym_61 l C : F) ≠ 0) :
    Q l C = (aux_decl_67 l ^ 2 - 3 * (l - 5 * aux_decl_162 l C)) * ((3 * (aux_sym_61 l C : F))⁻¹) ^ 2 := by
  unfold Q
  field_simp
  ring

lemma aux_sym_3438 (hn : (aux_sym_61 l C : F) ≠ 0) :
    R l C = (2 * aux_decl_67 l ^ 3 - 9 * (aux_decl_67 l * (l - 5 * aux_decl_162 l C)) -
        27 * (4 * (aux_decl_67 l * aux_decl_162 l C) + 7 * aux_decl_177 l C)) * (6 * (aux_sym_61 l C : F))⁻¹ *
        ((3 * (aux_sym_61 l C : F))⁻¹) ^ 2 := by
  unfold R
  field_simp
  ring

end AuxNs985

section h_step_44058

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma aux_le_lem_1335 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) (l : F) (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C]
    (X ι : ℝ) (hX : 1 ≤ X) (hι : 1 ≤ ι) (hl : w l ≤ X) (hx : ∀ T ∈ auxDef_8330 l C, w (aux_sym_10735 T) ≤ X)
    (h_step_27707 : w ((3 * (aux_sym_61 l C : F))⁻¹) ≤ ι) (h_step_12527 : w ((6 * (aux_sym_61 l C : F))⁻¹) ≤ ι)
    (aux_sym_1930 : (aux_sym_61 l C : F) ≠ 0) :
    w (P l C) ≤ X * ι ∧ w (Q l C) ≤ X ^ 2 * ι ^ 2 ∧ w (R l C) ≤ X ^ 3 * ι ^ 3 := by
  have h_step_54353 : 0 ≤ X := by linarith
  have aux_sym_3055 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have aux_sym_2090 : w (aux_decl_67 l) ≤ X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    exact aux_le_lem_10628 w hna aux_sym_3055 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ T ∈ auxDef_8330 l C, w ((derivative (f l)).eval (aux_sym_10735 T)) ≤ X ^ 2 := by
    intro T hT
    have h_step_14262 := hx T hT
    rw [eval_eq_lem_128]
    refine aux_le_lem_10628 w hna (aux_le_lem_10628 w hna ?_ ?_) (hl.trans hX2)
    · exact aux_le_lem_6433 w hint 3 (aux_le_lem_8929 w h_step_14262 2)
    · exact (aux_le_lem_7540 w (aux_le_lem_6433 w hint 2 aux_sym_2090) h_step_14262 h_step_54353).trans_eq (by ring)
  have hf : ∀ T ∈ auxDef_8330 l C, w ((f l).eval (aux_sym_10735 T)) ≤ X ^ 3 := by
    intro T hT
    have h_step_14262 := hx T hT
    rw [eval_eq_lem_16]
    exact (aux_le_lem_7540 w (aux_le_lem_7540 w h_step_14262 (aux_le_lem_2990 w hna h_step_14262 aux_sym_3055) h_step_54353) (aux_le_lem_2990 w hna h_step_14262 hl)
      (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ auxDef_8330 l C,
      w (2 * (f l).eval (aux_sym_10735 T) + aux_sym_10735 T * (derivative (f l)).eval (aux_sym_10735 T)) ≤ X ^ 3 := by
    intro T hT
    refine aux_le_lem_10628 w hna (aux_le_lem_6433 w hint 2 (hf T hT)) ?_
    exact (aux_le_lem_7540 w (hx T hT) (hf' T hT) h_step_54353).trans_eq (by ring)
  have hsx : w (aux_sym_10903 l C) ≤ X := sum_le_lem_93 w hna (aux_lem_24202 l C) _ X h_step_54353 hx
  have aux_sym_799 : w (aux_decl_162 l C) ≤ X ^ 2 :=
    sum_le_lem_93 w hna (aux_lem_24202 l C) _ _ (by positivity) hf'
  have aux_sym_4050 : w (aux_decl_177 l C) ≤ X ^ 3 :=
    sum_le_lem_93 w hna (aux_lem_24202 l C) _ _ (by positivity) ht
  have h_step_20083 : w (l - 5 * aux_decl_162 l C) ≤ X ^ 2 := aux_le_lem_2990 w hna (hl.trans hX2) (aux_le_lem_6433 w hint 5 aux_sym_799)
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_5281 l C aux_sym_1930]
    refine aux_le_lem_10628 w hna (aux_le_lem_7540 w (aux_le_lem_2990 w hna aux_sym_2090 (aux_le_lem_6433 w hint 3 hsx)) h_step_27707 h_step_54353) ?_
    exact hl.trans (le_mul_of_one_le_right h_step_54353 hι)
  · rw [aux_eq_lem_4855 l C aux_sym_1930]
    exact aux_le_lem_7540 w (aux_le_lem_2990 w hna (aux_le_lem_8929 w aux_sym_2090 2) (aux_le_lem_6433 w hint 3 h_step_20083))
      (aux_le_lem_8929 w h_step_27707 2) (by positivity)
  · rw [aux_sym_3438 l C aux_sym_1930]
    have e1 : w (2 * aux_decl_67 l ^ 3) ≤ X ^ 3 := aux_le_lem_6433 w hint 2 (aux_le_lem_8929 w aux_sym_2090 3)
    have e2 : w (9 * (aux_decl_67 l * (l - 5 * aux_decl_162 l C))) ≤ X ^ 3 :=
      aux_le_lem_6433 w hint 9 ((aux_le_lem_7540 w aux_sym_2090 h_step_20083 h_step_54353).trans_eq (by ring))
    have aux_sym_7858 : w (27 * (4 * (aux_decl_67 l * aux_decl_162 l C) + 7 * aux_decl_177 l C)) ≤ X ^ 3 :=
      aux_le_lem_6433 w hint 27 (aux_le_lem_10628 w hna (aux_le_lem_6433 w hint 4
        ((aux_le_lem_7540 w aux_sym_2090 aux_sym_799 h_step_54353).trans_eq (by ring))) (aux_le_lem_6433 w hint 7 aux_sym_4050))
    have hA := aux_le_lem_2990 w hna (aux_le_lem_2990 w hna e1 e2) aux_sym_7858
    exact (aux_le_lem_7540 w (aux_le_lem_7540 w hA h_step_12527 (by positivity)) (aux_le_lem_8929 w h_step_27707 2)
      (by positivity)).trans_eq (by ring)

end h_step_44058

section h_step_33059

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

lemma aux_eq_lem_2757 (w : AbsoluteValue F ℝ) (aux_sym_1276 : ∀ k : ℕ, w (k : F) = k) (k : ℕ) [k.AtLeastTwo]
    (a : F) : w ((OfNat.ofNat k : F) * a) = (OfNat.ofNat k : ℝ) * w a := by
  show w ((k : F) * a) = (k : ℝ) * w a
  rw [map_mul, aux_sym_1276]

lemma aux_le_lem_8965 (w : AbsoluteValue F ℝ) (a b : F) : w (a - b) ≤ w a + w b := by
  rw [sub_eq_add_neg]
  exact (w.add_le _ _).trans_eq (by rw [AbsoluteValue.map_neg])

lemma aux_le_lem_886 (w : AbsoluteValue F ℝ) (aux_sym_1276 : ∀ k : ℕ, w (k : F) = k) (l : F)
    (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C] (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X)
    (hx : ∀ T ∈ auxDef_8330 l C, w (aux_sym_10735 T) ≤ X) (aux_sym_1930 : (aux_sym_61 l C : F) ≠ 0) :
    w (P l C) ≤ 3 * X ∧ w (Q l C) ≤ 15 * X ^ 2 ∧ w (R l C) ≤ 110 * X ^ 3 := by
  set N : ℝ := (aux_sym_61 l C : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_cast.mpr (aux_lem_281 l C)
  have h_step_54353 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_step_31342 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have h_step_49564 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN1
  have h_step_30438 : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN1
  have h_step_35341 : w (aux_sym_61 l C : F) = N := aux_sym_1276 _
  have hcard : ((auxDef_8330 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast aux_le_lem_10694 l C
  have hsum : ∀ (g : (aux_sym_7379 l).toAffine.Point → F) (B : ℝ), 0 ≤ B → (∀ T ∈ auxDef_8330 l C, w (g T) ≤ B) →
      w (∑ᶠ T ∈ auxDef_8330 l C, g T) ≤ N * B := fun g B hB h =>
    (sum_le_lem_49 w (aux_lem_24202 l C) g B h).trans (mul_le_mul_of_nonneg_right hcard hB)
  have aux_sym_2090 : w (aux_decl_67 l) ≤ 2 * X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ T ∈ auxDef_8330 l C, w ((derivative (f l)).eval (aux_sym_10735 T)) ≤ 8 * X ^ 2 := by
    intro T hT
    have h_step_14262 := hx T hT
    rw [eval_eq_lem_128]
    have e1 := w.add_le (3 * aux_sym_10735 T ^ 2 + 2 * aux_decl_67 l * aux_sym_10735 T) l
    have e2 := w.add_le (3 * aux_sym_10735 T ^ 2) (2 * aux_decl_67 l * aux_sym_10735 T)
    rw [aux_eq_lem_2757 w aux_sym_1276 3, map_mul, aux_eq_lem_2757 w aux_sym_1276 2, map_pow] at e2
    have p1 : w (aux_sym_10735 T) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) h_step_14262 2
    have p2 : w (aux_decl_67 l) * w (aux_sym_10735 T) ≤ (2 * X) * X := mul_le_mul aux_sym_2090 h_step_14262 (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ T ∈ auxDef_8330 l C, w ((f l).eval (aux_sym_10735 T)) ≤ 4 * X ^ 3 := by
    intro T hT
    have h_step_14262 := hx T hT
    rw [eval_eq_lem_16]
    have aux_sym_1323 : w (aux_sym_10735 T - 1) ≤ 2 * X := by
      have := aux_le_lem_8965 w (aux_sym_10735 T) 1
      rw [map_one] at this
      linarith
    have aux_sym_1492 : w (aux_sym_10735 T - l) ≤ 2 * X := by
      have := aux_le_lem_8965 w (aux_sym_10735 T) l
      linarith
    exact (aux_le_lem_7540 w (aux_le_lem_7540 w h_step_14262 aux_sym_1323 h_step_54353) aux_sym_1492 (by positivity)).trans_eq (by ring)
  have ht : ∀ T ∈ auxDef_8330 l C,
      w (2 * (f l).eval (aux_sym_10735 T) + aux_sym_10735 T * (derivative (f l)).eval (aux_sym_10735 T)) ≤ 16 * X ^ 3 := by
    intro T hT
    have e := w.add_le (2 * (f l).eval (aux_sym_10735 T)) (aux_sym_10735 T * (derivative (f l)).eval (aux_sym_10735 T))
    rw [aux_eq_lem_2757 w aux_sym_1276 2, map_mul] at e
    have p := mul_le_mul (hx T hT) (hf' T hT) (w.nonneg _) h_step_54353
    have := hf T hT
    nlinarith
  have hsx : w (aux_sym_10903 l C) ≤ N * X := hsum _ X h_step_54353 hx
  have aux_sym_799 : w (aux_decl_162 l C) ≤ N * (8 * X ^ 2) := hsum _ _ (by positivity) hf'
  have aux_sym_4050 : w (aux_decl_177 l C) ≤ N * (16 * X ^ 3) := hsum _ _ (by positivity) ht
  have h3 : w ((3 * (aux_sym_61 l C : F))⁻¹) = (3 * N)⁻¹ := by
    rw [map_inv₀, aux_eq_lem_2757 w aux_sym_1276 3, h_step_35341]
  have aux_sym_10106 : w ((6 * (aux_sym_61 l C : F))⁻¹) = (6 * N)⁻¹ := by
    rw [map_inv₀, aux_eq_lem_2757 w aux_sym_1276 6, h_step_35341]
  have h_step_20083 : w (l - 5 * aux_decl_162 l C) ≤ X + 40 * N * X ^ 2 := by
    have := aux_le_lem_8965 w l (5 * aux_decl_162 l C)
    rw [aux_eq_lem_2757 w aux_sym_1276 5] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [aux_sym_5281 l C aux_sym_1930]
    have e1 := w.add_le ((aux_decl_67 l - 3 * aux_sym_10903 l C) * (3 * (aux_sym_61 l C : F))⁻¹) l
    rw [map_mul, h3] at e1
    have e2 := aux_le_lem_8965 w (aux_decl_67 l) (3 * aux_sym_10903 l C)
    rw [aux_eq_lem_2757 w aux_sym_1276 3] at e2
    have aux_sym_7858 : w (aux_decl_67 l - 3 * aux_sym_10903 l C) * (3 * N)⁻¹ ≤ 2 * X := by
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [aux_eq_lem_4855 l C aux_sym_1930, map_mul, map_pow, h3]
    have e1 := aux_le_lem_8965 w (aux_decl_67 l ^ 2) (3 * (l - 5 * aux_decl_162 l C))
    rw [aux_eq_lem_2757 w aux_sym_1276 3, map_pow] at e1
    have p1 : w (aux_decl_67 l) ^ 2 ≤ (2 * X) ^ 2 := pow_le_pow_left₀ (w.nonneg _) aux_sym_2090 2
    have e2 : w (aux_decl_67 l ^ 2 - 3 * (l - 5 * aux_decl_162 l C)) ≤ 127 * N * X ^ 2 := by nlinarith
    have aux_sym_7858 : 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 ≤ 15 * X ^ 2 := by
      rw [show 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 = 127 / 9 * X ^ 2 * N⁻¹ by field_simp; norm_num]
      have : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
      have : 0 ≤ N⁻¹ := by positivity
      nlinarith
    calc _ ≤ 127 * N * X ^ 2 * ((3 * N)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ _ := aux_sym_7858
  · rw [aux_sym_3438 l C aux_sym_1930, map_mul, map_mul, map_pow, h3, aux_sym_10106]
    have e1 := aux_le_lem_8965 w (2 * aux_decl_67 l ^ 3 - 9 * (aux_decl_67 l * (l - 5 * aux_decl_162 l C)))
      (27 * (4 * (aux_decl_67 l * aux_decl_162 l C) + 7 * aux_decl_177 l C))
    have e2 := aux_le_lem_8965 w (2 * aux_decl_67 l ^ 3) (9 * (aux_decl_67 l * (l - 5 * aux_decl_162 l C)))
    have aux_sym_7858 := w.add_le (4 * (aux_decl_67 l * aux_decl_162 l C)) (7 * aux_decl_177 l C)
    rw [aux_eq_lem_2757 w aux_sym_1276 27] at e1
    rw [aux_eq_lem_2757 w aux_sym_1276 2, aux_eq_lem_2757 w aux_sym_1276 9, map_pow, map_mul] at e2
    rw [aux_eq_lem_2757 w aux_sym_1276 4, aux_eq_lem_2757 w aux_sym_1276 7, map_mul] at aux_sym_7858
    have p1 : w (aux_decl_67 l) ^ 3 ≤ (2 * X) ^ 3 := pow_le_pow_left₀ (w.nonneg _) aux_sym_2090 3
    have p2 : w (aux_decl_67 l) * w (l - 5 * aux_decl_162 l C) ≤ (2 * X) * (X + 40 * N * X ^ 2) :=
      mul_le_mul aux_sym_2090 h_step_20083 (w.nonneg _) (by positivity)
    have aux_sym_838 : w (aux_decl_67 l) * w (aux_decl_162 l C) ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul aux_sym_2090 aux_sym_799 (w.nonneg _) (by positivity)
    have aux_sym_755 : w (2 * aux_decl_67 l ^ 3 - 9 * (aux_decl_67 l * (l - 5 * aux_decl_162 l C)) -
        27 * (4 * (aux_decl_67 l * aux_decl_162 l C) + 7 * aux_decl_177 l C)) ≤ 5506 * N * X ^ 3 := by nlinarith
    have aux_sym_6595 : 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 ≤ 110 * X ^ 3 := by
      rw [show 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 = 5506 / 54 * X ^ 3 * (N ^ 2)⁻¹ by
        field_simp; norm_num]
      have : (N ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hN1)
      have : 0 ≤ (N ^ 2)⁻¹ := by positivity
      have : 0 ≤ X ^ 3 := by positivity
      nlinarith
    calc _ ≤ 5506 * N * X ^ 3 * (6 * N)⁻¹ * ((3 * N)⁻¹) ^ 2 := by
          gcongr
      _ ≤ _ := aux_sym_6595

end h_step_33059

section h_step_7905

lemma log_lem_12 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_step_33515 : K ≤ 6 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (6 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_step_17156 : (16 : ℝ) * Real.log (6 * (n : ℝ)) = Real.log ((6 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_step_17156]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_step_33515 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

lemma log_le_lem_506 (n : ℕ) (hn : 0 < n) (K : ℝ) (hK : 0 < K) (h_step_33515 : K ≤ 2 ^ 16) (e : ℕ) (he : e ≤ 16) :
    Real.log (K * (n : ℝ) ^ e) ≤ 16 * Real.log (2 * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h_step_17156 : (16 : ℝ) * Real.log (2 * (n : ℝ)) = Real.log ((2 * (n : ℝ)) ^ 16) := by
    rw [Real.log_pow]; norm_num
  rw [h_step_17156]
  apply Real.log_le_log (by positivity)
  rw [mul_pow]
  exact mul_le_mul h_step_33515 (pow_le_pow_right₀ hn1 he) (by positivity) (by positivity)

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma le_of_place_lem_93 (v : FinitePlace F) (k : ℕ) : v (k : F) ≤ 1 := by
  simpa using aux_sym_8266.G.IntermediateFieldNumberFieldNs39.le_of_place_lem_70 v (k : ℤ)

lemma finrank_log_le_lem_10 (l : F) :
    logHeight₁ (a l) ≤ 2 * logHeight₁ l + (Module.finrank ℚ F : ℝ) * Real.log 4 := by
  have e0 : a l = (2 * l * (l - 1))⁻¹ := by unfold a; rw [one_div]
  rw [e0, logHeight₁_inv]
  have h1 := logHeight₁_mul_le (2 * l) (l - 1)
  have h2 := logHeight₁_mul_le (2 : F) l
  have h3 := logHeight₁_sub_le l (1 : F)
  have h4 := logHeight₁_add_le (1 : F) 1
  rw [logHeight₁_one] at h3 h4
  rw [one_add_one_eq_two] at h4
  rw [totalWeight_eq_finrank] at h3 h4
  have h_step_20334 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h_step_20334]
  linarith

theorem aux_lem_16429 (h_step_31245 : valuationDef_3) (h_step_10688 : complexNormDef_7) : numberFieldFinrankLogDef_57 := by
  intro F _ _ _ l h_step_17229 aux_sym_2961 C _
  have hn : 0 < aux_sym_61 l C := aux_lem_281 l C
  have aux_sym_1930 : (aux_sym_61 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (aux_sym_61 l C : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 5 → F := ![l, 1, P l C, Q l C, R l C] with hy
  set c : ℝ := 400000 * (aux_sym_61 l C : ℝ) ^ 6 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (aux_sym_61 l C : ℝ) ^ 6 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 5),
      v (y i) ≤ max 1 (v l) ^ 3 * ((v ((6 * aux_sym_61 l C : ℕ) : F))⁻¹) ^ 9 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    have hcast : ((6 * aux_sym_61 l C : ℕ) : F) = 6 * (aux_sym_61 l C : F) := by push_cast; ring
    rw [hcast]
    set ι := (v (6 * (aux_sym_61 l C : F)))⁻¹ with hι
    have hpos : 0 < v (6 * (aux_sym_61 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) aux_sym_1930)
    have hnpos : 0 < v (aux_sym_61 l C : F) := FinitePlace.pos_iff.mpr aux_sym_1930
    have h_step_30656 : 0 < v (3 * (aux_sym_61 l C : F)) :=
      FinitePlace.pos_iff.mpr (mul_ne_zero (by norm_num) aux_sym_1930)
    have h_step_35943 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      have := le_of_place_lem_93 v (6 * aux_sym_61 l C)
      push_cast at this
      exact this
    have h_step_11825 : v (6 * (aux_sym_61 l C : F)) ≤ v (3 * (aux_sym_61 l C : F)) := by
      rw [show (6 : F) * (aux_sym_61 l C : F) = 2 * (3 * (aux_sym_61 l C : F)) by ring, map_mul]
      have := le_of_place_lem_93 v 2
      push_cast at this
      nlinarith [v.val.nonneg (3 * (aux_sym_61 l C : F))]
    have h_step_2952 : v (6 * (aux_sym_61 l C : F)) ≤ v (aux_sym_61 l C : F) := by
      rw [map_mul]
      have := le_of_place_lem_93 v 6
      push_cast at this
      nlinarith [v.val.nonneg (aux_sym_61 l C : F)]
    have h_step_27707 : v ((3 * (aux_sym_61 l C : F))⁻¹) ≤ ι := by
      rw [map_inv₀, hι]; exact inv_anti₀ hpos h_step_11825
    have h_step_12527 : v ((6 * (aux_sym_61 l C : F))⁻¹) ≤ ι := by rw [map_inv₀]
    have h_step_50328 : (v (aux_sym_61 l C : F))⁻¹ ≤ ι := by rw [hι]; exact inv_anti₀ hpos h_step_2952
    have hx : ∀ T ∈ auxDef_8330 l C, v (aux_sym_10735 T) ≤ m * ι ^ 2 := by
      intro T hT
      have h := le_of_place_lem_4 h_step_31245 v h_step_17229 aux_sym_2961 hn (aux_eq_zero_lem_981 l C hT.1) hT.2
      have h2 : v (aux_sym_10735 T) ≤ m * ((v (aux_sym_61 l C : F))⁻¹) ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact h
      exact h2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h_step_50328 2) (by positivity))
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_step_35943)
    obtain ⟨hP, hQ, hR⟩ := aux_le_lem_1335 v.val (fun x y => v.add_le x y) (le_of_place_lem_93 v) l C (m * ι ^ 2) ι
      hX h_step_35943 (hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_35943))) hx h_step_27707 h_step_12527 aux_sym_1930
    have mon : ∀ a b : ℕ, a ≤ 3 → b ≤ 9 → m ^ a * ι ^ b ≤ m ^ 3 * ι ^ 9 := fun a b ha hb =>
      mul_le_mul (pow_le_pow_right₀ hm1 ha) (pow_le_pow_right₀ h_step_35943 hb) (by positivity)
        (by positivity)
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ m ^ 1 * ι ^ 0 by simpa using hlm).trans (mon 1 0 (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      simpa using mon 0 0 (by norm_num) (by norm_num)
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ m ^ 1 * ι ^ 3 by
        refine hP.trans_eq ?_; ring).trans (mon 1 3 (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ m ^ 2 * ι ^ 6 by
        refine hQ.trans_eq ?_; ring).trans (mon 2 6 (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ m ^ 3 * ι ^ 9 by
        refine hR.trans_eq ?_; ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 5), v (y i) ≤ c * max 1 (v l) ^ 3 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (aux_sym_61 l C : ℝ) with hN
    set X : ℝ := 15 * N ^ 2 * m with h_step_37235
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_step_37235]; nlinarith
    have hx : ∀ T ∈ auxDef_8330 l C, v (aux_sym_10735 T) ≤ X := fun T hT =>
      le_of_place_lem_3 h_step_10688 v h_step_17229 aux_sym_2961 hn (aux_eq_zero_lem_981 l C hT.1) hT.2
    obtain ⟨hP, hQ, hR⟩ := aux_le_lem_886 v.val (fun k => InfinitePlace.map_natCast v k) l C X hX
      (hlm.trans (by rw [h_step_37235]; nlinarith)) hx aux_sym_1930
    have h_step_32709 : ∀ e : ℕ, e ≤ 6 → N ^ e ≤ N ^ 6 := fun e he => pow_le_pow_right₀ hN1 he
    have aux_sym_1236 : ∀ e : ℕ, e ≤ 3 → m ^ e ≤ m ^ 3 := fun e he => pow_le_pow_right₀ hm1 he
    have aux_sym_7610 : ∀ (K : ℝ) (a b : ℕ), 0 ≤ K → K ≤ 400000 → a ≤ 6 → b ≤ 3 →
        K * N ^ a * m ^ b ≤ c * m ^ 3 := by
      intro K a b hK0 hK hab h_step_51704
      rw [hc]
      have h1 := h_step_32709 a hab
      have h2 := aux_sym_1236 b h_step_51704
      have : 0 ≤ N ^ a := by positivity
      have : 0 ≤ m ^ b := by positivity
      calc K * N ^ a * m ^ b ≤ 400000 * N ^ 6 * m ^ 3 := by gcongr
        _ = _ := rfl
    fin_cases i
    · show v l ≤ _
      exact (show v l ≤ 1 * N ^ 0 * m ^ 1 by simpa using hlm).trans
        (aux_sym_7610 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (1 : F) ≤ _
      exact (show v (1 : F) ≤ 1 * N ^ 0 * m ^ 0 by simp).trans
        (aux_sym_7610 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (P l C) ≤ _
      exact (show v (P l C) ≤ 45 * N ^ 2 * m ^ 1 by
        refine hP.trans_eq ?_; rw [h_step_37235]; ring).trans
        (aux_sym_7610 45 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (Q l C) ≤ _
      exact (show v (Q l C) ≤ 3375 * N ^ 4 * m ^ 2 by
        refine hQ.trans_eq ?_; rw [h_step_37235]; ring).trans
        (aux_sym_7610 3375 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    · show v (R l C) ≤ _
      exact (show v (R l C) ≤ 371250 * N ^ 6 * m ^ 3 by
        refine hR.trans_eq ?_; rw [h_step_37235]; ring).trans
        (aux_sym_7610 371250 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hG := aux_sym_8266.G.aux_lem_881 F (Fin 5) y l 3 9 (6 * aux_sym_61 l C) c (by omega) hc1 hfin hinf
  set u : Fin 6 → F := ![1, 1, a l, 1, 1, 1] with hu
  set aux_sym_2875 : Fin 6 → F := ![1, l, 1, P l C, Q l C, R l C] with h_step_33581
  have e1 : auxDef_13820 l C = u * aux_sym_2875 := by
    funext i; fin_cases i <;> simp [auxDef_13820, hu, h_step_33581]
  have e2 : aux_sym_2875 = aux_sym_8266.G.optionDef_69 y ∘ finSuccEquiv 5 := by
    funext i; fin_cases i <;> simp [h_step_33581, hy, aux_sym_8266.G.optionDef_69, finSuccEquiv] <;> rfl
  have aux_sym_7858 : u = ![a l, 1] ∘ (![1, 1, 0, 1, 1, 1] : Fin 6 → Fin 2) := by
    funext i; fin_cases i <;> rfl
  have hsplit : logHeight (auxDef_13820 l C) ≤ logHeight₁ (a l) + logHeight (aux_sym_8266.G.optionDef_69 y) := by
    rw [e1]
    refine (logHeight_mul_le u aux_sym_2875).trans (add_le_add ?_ (le_of_eq ?_))
    · rw [aux_sym_7858, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    · rw [e2, logHeight_comp_equiv]
  have hA := finrank_log_le_lem_10 l
  have hb1 := aux_sym_8266.G.number_field_finrank_eq_lem F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have aux_sym_6653 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log 4 + Real.log c ≤ 16 * Real.log (6 * (aux_sym_61 l C : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity), hc, ← mul_assoc]
    exact log_lem_12 (aux_sym_61 l C) hn _ (by norm_num) (by norm_num) 6 (by norm_num)
  have hcast : (((6 * aux_sym_61 l C : ℕ) : ℝ)) = 6 * (aux_sym_61 l C : ℝ) := by push_cast; ring
  rw [hcast] at hG
  rw [div_le_iff₀ aux_sym_6653]
  have hm := mul_le_mul_of_nonneg_left hL aux_sym_6653.le
  rw [hb1] at hA hG
  push_cast at hG
  nlinarith [hsplit, hA, hG, hm]

end h_step_7905

def sumDef_175 : Prop :=
  ∀ (aux_sym_1797 : Type) [Field aux_sym_1797] [CharZero aux_sym_1797] [DecidableEq aux_sym_1797] (l : aux_sym_1797) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (aux_sym_7379 l).toAffine.Point) [Finite C], aux_sym_390 l hl ∉ C →
      aux_sym_9676 l C = (aux_sym_61 l C : aux_sym_1797) * l +
        ∑ᶠ T ∈ auxDef_8330 l C, (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl) + 3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2)

section h_step_37905

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

lemma aux_eq_zero_lem_1121 (l : F) (hl : l ≠ 0) : aux_sym_390 l hl + aux_sym_390 l hl = 0 := by
  unfold aux_sym_390
  exact Point.add_of_Y_eq rfl (by simp [WeierstrassCurve.Affine.negY, aux_sym_7379])

theorem aux_lem_32986 (h_step_31245 : valuationDef_3) (h_step_10688 : complexNormDef_7) (h_step_17493 : sumDef_175) : numberFieldLogDef_16 := by
  intro F _ _ _ l hl aux_sym_2961 C _ he0
  have hn : 0 < aux_sym_61 l C := aux_lem_281 l C
  have aux_sym_1930 : (aux_sym_61 l C : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hN1 : (1 : ℝ) ≤ (aux_sym_61 l C : ℝ) := Nat.one_le_cast.mpr hn
  have h_step_266 := aux_eq_zero_lem_1121 l hl
  have h_step_25845 : -aux_sym_390 l hl = aux_sym_390 l hl := neg_eq_of_add_eq_zero_right h_step_266
  have hS : ∀ T ∈ auxDef_8330 l C, (2 * aux_sym_61 l C) • (T + aux_sym_390 l hl) = 0 ∧ T + aux_sym_390 l hl ≠ 0 := by
    intro T hT
    refine ⟨?_, ?_⟩
    · rw [nsmul_add, mul_nsmul' T, aux_eq_zero_lem_981 l C hT.1, nsmul_zero, zero_add, mul_nsmul,
        two_nsmul, h_step_266, nsmul_zero]
    · intro h
      apply he0
      have h2 := eq_neg_of_add_eq_zero_left h
      rw [h_step_25845] at h2
      rw [← h2]
      exact hT.1
  have h2n : 0 < 2 * aux_sym_61 l C := by omega
  have aux_sym_2022 := h_step_17493 F l hl aux_sym_2961 C he0
  set y : Fin 1 → F := ![aux_sym_9676 l C] with hy
  set c : ℝ := 28800 * (aux_sym_61 l C : ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (aux_sym_61 l C : ℝ) ^ 5 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have hfin : ∀ (v : FinitePlace F) (i : Fin 1),
      v (y i) ≤ max 1 (v l) ^ 2 * ((v ((2 * aux_sym_61 l C : ℕ) : F))⁻¹) ^ 4 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set ι := (v ((2 * aux_sym_61 l C : ℕ) : F))⁻¹ with hι
    have hpos : 0 < v ((2 * aux_sym_61 l C : ℕ) : F) :=
      FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr h2n.ne')
    have h_step_35943 : 1 ≤ ι := by
      rw [hι, one_le_inv₀ hpos]
      exact le_of_place_lem_93 v _
    have h_step_54353 : 0 ≤ m * ι ^ 2 := by positivity
    have hX : 1 ≤ m * ι ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_step_35943)
    have hX2 : m * ι ^ 2 ≤ (m * ι ^ 2) ^ 2 := by nlinarith
    have h_step_43164 : v l ≤ m * ι ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_35943))
    have hx : ∀ T ∈ auxDef_8330 l C, v (aux_sym_10735 (T + aux_sym_390 l hl)) ≤ m * ι ^ 2 := by
      intro T hT
      have h := le_of_place_lem_4 h_step_31245 v hl aux_sym_2961 h2n (hS T hT).1 (hS T hT).2
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hna : ∀ x y : F, v.val (x + y) ≤ max (v.val x) (v.val y) := fun x y => v.add_le x y
    have aux_sym_3055 : v.val 1 ≤ m * ι ^ 2 := by rw [map_one]; exact hX
    have aux_sym_2090 : v.val (aux_decl_67 l) ≤ m * ι ^ 2 := by
      unfold aux_decl_67
      rw [AbsoluteValue.map_neg]
      exact aux_le_lem_10628 v.val hna aux_sym_3055 h_step_43164
    fin_cases i
    show v (aux_sym_9676 l C) ≤ _
    rw [aux_sym_2022]
    refine (aux_le_lem_10628 v.val hna (aux_le_lem_7981 v.val (le_of_place_lem_93 v) _ (h_step_43164.trans hX2))
      (sum_le_lem_93 v.val hna (aux_lem_24202 l C) _ _ (by positivity) ?_)).trans_eq (by ring)
    intro T hT
    exact aux_le_lem_10628 v.val hna ((aux_le_lem_7540 v.val (aux_le_lem_6433 v.val (le_of_place_lem_93 v) 2 aux_sym_2090) (hx T hT)
      h_step_54353).trans_eq (by ring)) (aux_le_lem_6433 v.val (le_of_place_lem_93 v) 3 (aux_le_lem_8929 v.val (hx T hT) 2))
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 1), v (y i) ≤ c * max 1 (v l) ^ 2 := by
    intro v i
    set m := max 1 (v l) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v l ≤ m := le_max_right _ _
    set N : ℝ := (aux_sym_61 l C : ℝ) with hN
    set X : ℝ := 60 * N ^ 2 * m with h_step_37235
    have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_step_37235]; nlinarith
    have h_step_54353 : 0 ≤ X := by linarith
    have h_step_43164 : v l ≤ X := hlm.trans (by rw [h_step_37235]; nlinarith)
    have hx : ∀ T ∈ auxDef_8330 l C, v (aux_sym_10735 (T + aux_sym_390 l hl)) ≤ X := by
      intro T hT
      have h := le_of_place_lem_3 h_step_10688 v hl aux_sym_2961 h2n (hS T hT).1 (hS T hT).2
      rw [h_step_37235, hN]
      push_cast at h
      linarith
    have aux_sym_1276 : ∀ k : ℕ, v.val (k : F) = k := fun k => InfinitePlace.map_natCast v k
    have aux_sym_2090 : v.val (aux_decl_67 l) ≤ 2 * X := by
      unfold aux_decl_67
      rw [AbsoluteValue.map_neg]
      have := v.val.add_le 1 l
      rw [map_one] at this
      have : v.val l ≤ X := h_step_43164
      linarith
    have h_step_12338 : ∀ T ∈ auxDef_8330 l C,
        v.val (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl) + 3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2) ≤ 7 * X ^ 2 := by
      intro T hT
      have e := v.val.add_le (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl)) (3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2)
      rw [map_mul, aux_eq_lem_2757 v.val aux_sym_1276 2, aux_eq_lem_2757 v.val aux_sym_1276 3, map_pow] at e
      have h_step_14262 : v.val (aux_sym_10735 (T + aux_sym_390 l hl)) ≤ X := hx T hT
      have p1 : v.val (aux_sym_10735 (T + aux_sym_390 l hl)) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (v.val.nonneg _) h_step_14262 2
      have p2 : v.val (aux_decl_67 l) * v.val (aux_sym_10735 (T + aux_sym_390 l hl)) ≤ 2 * X * X :=
        mul_le_mul aux_sym_2090 h_step_14262 (v.val.nonneg _) (by positivity)
      nlinarith
    have hcard : ((auxDef_8330 l C).ncard : ℝ) ≤ N := by rw [hN]; exact_mod_cast aux_le_lem_10694 l C
    have hsum := (sum_le_lem_49 v.val (aux_lem_24202 l C) _ _ h_step_12338).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
    fin_cases i
    show v (aux_sym_9676 l C) ≤ _
    rw [aux_sym_2022]
    have e := v.val.add_le ((aux_sym_61 l C : F) * l)
      (∑ᶠ T ∈ auxDef_8330 l C, (2 * aux_decl_67 l * aux_sym_10735 (T + aux_sym_390 l hl) + 3 * aux_sym_10735 (T + aux_sym_390 l hl) ^ 2))
    rw [map_mul, aux_sym_1276] at e
    have p1 : N * v.val l ≤ N * X := mul_le_mul_of_nonneg_left h_step_43164 (by positivity)
    have p2 : N * X ≤ N * X ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have aux_sym_838 : 8 * N * X ^ 2 = c * m ^ 2 := by rw [h_step_37235, hc]; ring
    show v.val _ ≤ _
    nlinarith
  have hG := aux_sym_8266.G.aux_lem_881 F (Fin 1) y l 2 4 (2 * aux_sym_61 l C) c (by omega) hc1 hfin hinf
  have h1 : logHeight₁ (aux_sym_9676 l C) ≤ logHeight (aux_sym_8266.G.optionDef_69 y) := by
    rw [logHeight₁_eq_logHeight]
    have : ![aux_sym_9676 l C, 1] = aux_sym_8266.G.optionDef_69 y ∘ (![some 0, none] : Fin 2 → Option (Fin 1)) := by
      funext i; fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hbg := aux_sym_8266.G.number_field_finrank_eq_lem F (aux_sym_9676 l C)
  have hbl := aux_sym_8266.G.number_field_finrank_eq_lem F l
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have aux_sym_6653 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have hL : Real.log c ≤ 16 * Real.log (2 * (aux_sym_61 l C : ℝ)) := by
    rw [hc]
    exact log_le_lem_506 (aux_sym_61 l C) hn _ (by norm_num) (by norm_num) 5 (by norm_num)
  have hcast : (((2 * aux_sym_61 l C : ℕ) : ℝ)) = 2 * (aux_sym_61 l C : ℝ) := by push_cast; ring
  rw [hcast, hbl] at hG
  rw [hbg] at h1
  push_cast at hG
  have hm := mul_le_mul_of_nonneg_left hL aux_sym_6653.le
  apply le_of_mul_le_mul_left _ aux_sym_6653
  nlinarith [h1, hG, hm]

end h_step_37905

end

end aux_sym_8266.V.WeierstrassNumberFieldNs3
