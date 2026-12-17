import Mathlib
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField
import Proofs.Weierstrass.WeierstrassPolyMatrixIff
import Proofs.Weierstrass.WeierstrassSubmoduleLinIndep
import Proofs.Weierstrass.WeierstrassNumberFieldPlaceEq6
import Proofs.Weierstrass.WeierstrassValuationPolyLe2
import Proofs.Weierstrass.WeierstrassPolyComplexEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq14

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma le_of_complex_lem_41 {l : ℂ} (Λ : AuxNs420 l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.aux_sym_7333]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma aux_ne_zero_lem_863 {l : ℂ} (Λ : AuxNs420 l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := aux_sym_8266.aux_sym_6392.aux_lem_18034 Λ.L1 (l + aux_decl_67 l / 3)
    have hns := aux_sym_8266.aux_sym_6392.WeierstrassSubmoduleNs.of_complex_lem_644 Λ.L1 (aux_decl_67 l) hz
    rw [aux_sym_8266.aux_sym_6392.U.eq_of_complex_lem_876 Λ.L1 l Λ.aux_sym_10249] at hns
    have hx : aux_sym_8266.aux_sym_6392.U.aux_sym_2846 Λ.L1 (aux_decl_67 l) z = l := by
      simp only [aux_sym_8266.aux_sym_6392.U.aux_sym_2846, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [aux_sym_7379, aux_decl_67] at he hd
    have hy : aux_sym_8266.aux_sym_6392.U.aux_sym_10031 Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : aux_sym_8266.aux_sym_6392.U.aux_sym_10031 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : aux_sym_8266.aux_sym_6392.U.aux_sym_10031 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

namespace aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma eq_zero_of_weierstrass_complex_lem (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma aux_lem_1843 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (aux_sym_7379 lF).map (algebraMap F ℂ) = aux_sym_7379 l := by
  simp only [WeierstrassCurve.map, aux_sym_7379, aux_decl_67, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma complex_ne_zero_of_intermediate_field_lem (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (aux_sym_7379 l).toAffine.Point) (hT : T ≠ 0) (hx : aux_sym_10735 T ∈ F) (hy : aux_sym_8266.V.aux_sym_3429 T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ aux_sym_2593 : (aux_sym_7379 lF).toAffine.Point, ((aux_sym_10735 aux_sym_2593 : F) : ℂ) = aux_sym_10735 T ∧ n • aux_sym_2593 = 0 ∧ aux_sym_2593 ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := aux_lem_1843 F lF hl
    have hF : (aux_sym_7379 lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (aux_sym_7379 lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((aux_sym_7379 lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (aux_sym_8266.V.aux_sym_10091 lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact eq_zero_of_weierstrass_complex_lem ((aux_sym_7379 lF).baseChange ℂ) (aux_sym_7379 l) hW x y _ h n hn

lemma intermediate_field_complex_mem_lem_2 (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (h_step_38964 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin h_step_38964
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma aux_le_lem_8495 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have h_step_19514 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [h_step_19514, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have aux_sym_838 : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) aux_sym_838)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma aux_le_lem_9202 (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have h_step_19514 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [h_step_19514, AbsoluteValue.map_neg]
    calc w (a * r ^ 2 + b * r + c) ≤ w (a * r ^ 2 + b * r) + w c := w.add_le _ _
      _ ≤ w (a * r ^ 2) + w (b * r) + w c := by linarith [w.add_le (a * r ^ 2) (b * r)]
      _ = _ := by rw [map_mul, map_mul, map_pow]
  rw [map_pow] at e
  have ha := w.nonneg a; have hb := w.nonneg b; have hc := w.nonneg c
  have h2 : w r ≤ w r ^ 2 := by nlinarith
  have h3 : 1 ≤ w r ^ 2 := by nlinarith
  have e2 : w r * w r ^ 2 ≤ (w a + w b + w c) * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right e2 (by positivity)
  linarith

end Bounds

end

end aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

namespace aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassNumberFieldNs3

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def AuxNs238 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l)

def aux_sym_7370 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l))

lemma aux_le_lem_4362 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (AuxNs238 s x l) ≤ X ^ 2 ∧ w (aux_sym_7370 s x l) ≤ X ^ 3 := by
  have h_step_54353 : 0 ≤ X := by linarith
  have aux_sym_3055 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have aux_sym_2090 : w (aux_decl_67 l) ≤ X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    exact aux_le_lem_10628 w hna aux_sym_3055 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine aux_le_lem_10628 w hna (aux_le_lem_10628 w hna ?_ ?_) (hl.trans hX2)
    · exact aux_le_lem_6433 w hint 3 (aux_le_lem_8929 w hxi 2)
    · exact (aux_le_lem_7540 w (aux_le_lem_6433 w hint 2 aux_sym_2090) hxi h_step_54353).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (aux_le_lem_7540 w (aux_le_lem_7540 w hxi (aux_le_lem_2990 w hna hxi aux_sym_3055) h_step_54353) (aux_le_lem_2990 w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨sum_le_lem_93 w hna hs _ _ (by positivity) hf', ?_⟩
  refine sum_le_lem_93 w hna hs _ _ (by positivity) fun i hi => ?_
  refine aux_le_lem_10628 w hna (aux_le_lem_6433 w hint 2 (hf i hi)) ?_
  exact (aux_le_lem_7540 w (hx i hi) (hf' i hi) h_step_54353).trans_eq (by ring)

lemma aux_le_lem_2979 (w : AbsoluteValue F ℝ) (aux_sym_1276 : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (AuxNs238 s x l) ≤ N * (8 * X ^ 2) ∧ w (aux_sym_7370 s x l) ≤ N * (16 * X ^ 3) := by
  have h_step_54353 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (sum_le_lem_49 w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have aux_sym_2090 : w (aux_decl_67 l) ≤ 2 * X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * aux_decl_67 l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * aux_decl_67 l * x i)
    rw [aux_eq_lem_2757 w aux_sym_1276 3, map_mul, aux_eq_lem_2757 w aux_sym_1276 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (aux_decl_67 l) * w (x i) ≤ (2 * X) * X := mul_le_mul aux_sym_2090 hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have aux_sym_1323 : w (x i - 1) ≤ 2 * X := by
      have := aux_le_lem_8965 w (x i) 1
      rw [map_one] at this
      linarith
    have aux_sym_1492 : w (x i - l) ≤ 2 * X := by
      have := aux_le_lem_8965 w (x i) l
      linarith
    exact (aux_le_lem_7540 w (aux_le_lem_7540 w hxi aux_sym_1323 h_step_54353) aux_sym_1492 (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l))
  rw [aux_eq_lem_2757 w aux_sym_1276 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * aux_decl_67 l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) h_step_54353
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure AuxNs297 (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * aux_decl_67 l * t1 - 7 * t2

lemma aux_sym_9206 (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma aux_le_lem_9638 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : AuxNs297 l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (aux_sym_7047 l r i.succ) ≤ X ^ 3 := by
  have h_step_54353 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_step_31342 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have aux_sym_3055 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have aux_sym_2090 : w (aux_decl_67 l) ≤ X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    exact aux_le_lem_10628 w hna aux_sym_3055 hl
  have aux_sym_7858 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact aux_sym_2090.trans (hX2.trans h_step_31342)
  have aux_sym_755 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (aux_le_lem_2990 w hna (hl.trans hX2) (aux_le_lem_6433 w hint 5 h1)).trans h_step_31342
  have aux_sym_6595 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine aux_le_lem_2990 w hna ?_ (aux_le_lem_6433 w hint 7 h2)
    have : w (-4 * aux_decl_67 l * t1) = w (4 * (aux_decl_67 l * t1)) := by
      rw [show (-4 : F) * aux_decl_67 l * t1 = -(4 * (aux_decl_67 l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact aux_le_lem_6433 w hint 4 ((aux_le_lem_7540 w aux_sym_2090 h1 h_step_54353).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    aux_le_lem_8495 w hna (one_le_pow₀ hX) aux_sym_7858 aux_sym_755 aux_sym_6595 (aux_sym_9206 r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans h_step_31342)
  · show w (-(1 + l)) ≤ _
    exact (show w (aux_decl_67 l) ≤ X by exact aux_sym_2090).trans (hX2.trans h_step_31342)
  · exact aux_sym_7858
  · exact aux_sym_755
  · exact aux_sym_6595
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma aux_le_lem_1774 (w : AbsoluteValue F ℝ) (aux_sym_1276 : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : AuxNs297 l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (aux_sym_7047 l r i.succ) ≤ 220 * N * X ^ 3 := by
  have h_step_54353 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_step_31342 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have aux_sym_2090 : w (aux_decl_67 l) ≤ 2 * X := by
    unfold aux_decl_67
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have aux_sym_7858 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact aux_sym_2090
  have aux_sym_755 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := aux_le_lem_8965 w l (5 * t1)
    rw [aux_eq_lem_2757 w aux_sym_1276 5] at this
    linarith
  have aux_sym_6595 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := aux_le_lem_8965 w (-4 * aux_decl_67 l * t1) (7 * t2)
    rw [aux_eq_lem_2757 w aux_sym_1276 7] at this
    have h4 : w (-4 * aux_decl_67 l * t1) = 4 * (w (aux_decl_67 l) * w t1) := by
      rw [show (-4 : F) * aux_decl_67 l * t1 = -(4 * (aux_decl_67 l * t1)) by ring, AbsoluteValue.map_neg,
        aux_eq_lem_2757 w aux_sym_1276 4, map_mul]
    have p : w (aux_decl_67 l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul aux_sym_2090 h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := aux_le_lem_9202 w (aux_sym_9206 r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have h_step_34892 : X ≤ N * X ^ 3 := hX2.trans (h_step_31342.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (aux_decl_67 l) ≤ 2 * X := aux_sym_2090
    unfold aux_decl_67 at this
    nlinarith
  · show w (-(r 0 + r 1 + r 2)) ≤ _; nlinarith
  · show w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ _
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  · show w (-(r 0 * r 1 * r 2)) ≤ _; nlinarith
  · exact hr 0
  · exact hr 1
  · exact hr 2

end Entries

end

end aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

namespace aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

open Polynomial WeierstrassCurve.Affine aux_sym_8266.V.WeierstrassNumberFieldNs3 NumberField

noncomputable section

lemma eq_of_poly_lem_65 {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma poly_prod_lem {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_le_lem_629 : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have h_step_24143 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h_step_24143
  exact le_of_lt (this.trans (by norm_num))

theorem aux_lem_1517 (h_step_55493 : aux_sym_8266.aux_sym_6392.U.complexDef_602) : aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7.numberFieldPolyFinrankDef_25 := by
  intro l Λ K1 _ _ ι l1 r aux_sym_2961 hg
  obtain ⟨h_step_17229, h_step_52680⟩ := aux_ne_zero_lem_863 Λ
  have h_step_14446 := le_of_complex_lem_41 Λ
  set aux_sym_2711 := aux_sym_8266.aux_sym_6392.U.weierstrassComplexDef_26 Λ.L1 Λ.L2 (aux_decl_67 l) (aux_sym_7379 l) with h_step_29206
  haveI : Finite aux_sym_2711 := (aux_sym_8266.aux_sym_6392.aux_lem_31213 l Λ.L1 Λ.L2 Λ.aux_sym_10249 h_step_14446).1
  have h_step_26621 : aux_sym_61 l aux_sym_2711 = Λ.N := aux_sym_8266.aux_sym_6392.aux_lem_3737 l Λ.L1 Λ.L2 Λ.M Λ.aux_sym_10249 Λ.aux_sym_7333 Λ.hM1
  have h_step_46364 : Λ.aux_sym_3081 2 = g l aux_sym_2711 := by
    have hb : Λ.aux_sym_7739 2 = Λ.L2 := by simp [AuxNs420.aux_sym_7739]
    rw [AuxNs420.aux_sym_3081, hb]
    exact aux_sym_8266.aux_sym_6392.aux_lem_22098 l Λ.L1 Λ.L2 Λ.aux_sym_10249 h_step_14446
  have hn : 0 < aux_sym_61 l aux_sym_2711 := aux_lem_281 l aux_sym_2711
  rw [h_step_46364, poly_prod_lem] at hg
  obtain ⟨aux_sym_514, hc1, hc0⟩ := eq_of_poly_lem_65 _ _ _ _ _ _ hg
  have h_step_38520 : IsAlgebraic ℚ l := by
    rw [← aux_sym_2961]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have h_step_40667 : ∀ T ∈ auxDef_8330 l aux_sym_2711, IsIntegral ℚ (aux_sym_10735 T) ∧ IsIntegral ℚ (aux_sym_8266.V.aux_sym_3429 T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have h_step_29166 := aux_eq_zero_lem_981 l aux_sym_2711 hT.1
      have hfo : addOrderOf (Point.some x y h : (aux_sym_7379 l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, h_step_29166⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := h_step_55493 l h_step_38520 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := aux_sym_10735 '' auxDef_8330 l aux_sym_2711 ∪ aux_sym_8266.V.aux_sym_3429 '' auxDef_8330 l aux_sym_2711 with hS
  have h_step_39743 : S.Finite := ((aux_lem_24202 l aux_sym_2711).image _).union ((aux_lem_24202 l aux_sym_2711).image _)
  have h_step_420 : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (h_step_40667 T hT).1
    · exact (h_step_40667 T hT).2
  obtain ⟨F, hfd, h_step_34988, h_step_2522⟩ := intermediate_field_complex_mem_lem_2 K1 ι S h_step_39743 h_step_420
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F h_step_34988
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with h_step_28314
  have h_step_46597 : (lF : ℂ) = l := aux_sym_2961
  have h_step_39598 : lF ≠ 0 := by
    intro h; apply h_step_17229; rw [← h_step_46597, h]; rfl
  have h_step_633 : lF ≠ 1 := by
    intro h; apply h_step_52680; rw [← h_step_46597, h]; rfl
  let aux_sym_10451 : (aux_sym_7379 l).toAffine.Point → F := fun T =>
    @dite _ (aux_sym_10735 T ∈ F) (Classical.propDecidable _) (fun h => ⟨aux_sym_10735 T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ auxDef_8330 l aux_sym_2711, ((aux_sym_10451 T : F) : ℂ) = aux_sym_10735 T := by
    intro T hT
    simp only [aux_sym_10451]
    split
    · rfl
    · next h => exact absurd (h_step_2522 (Or.inl ⟨T, hT, rfl⟩)) h
  have h_step_31441 : ∀ T ∈ auxDef_8330 l aux_sym_2711, ∃ aux_sym_2593 : (aux_sym_7379 lF).toAffine.Point,
      aux_sym_10735 aux_sym_2593 = aux_sym_10451 T ∧ aux_sym_61 l aux_sym_2711 • aux_sym_2593 = 0 ∧ aux_sym_2593 ≠ 0 := by
    intro T hT
    obtain ⟨aux_sym_2593, h1, h2, h3⟩ := complex_ne_zero_of_intermediate_field_lem F lF h_step_46597 T hT.2 (h_step_2522 (Or.inl ⟨T, hT, rfl⟩))
      (h_step_2522 (Or.inr ⟨T, hT, rfl⟩)) _ (aux_eq_zero_lem_981 l aux_sym_2711 hT.1)
    exact ⟨aux_sym_2593, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set h_step_4135 : F := AuxNs238 (auxDef_8330 l aux_sym_2711) aux_sym_10451 lF with h_step_36386
  set h_step_53160 : F := aux_sym_7370 (auxDef_8330 l aux_sym_2711) aux_sym_10451 lF with h_step_21277
  have h_step_34767 := aux_lem_24202 l aux_sym_2711
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have h_step_24359 : (h_step_4135 : ℂ) = aux_decl_162 l aux_sym_2711 := by
    rw [h_step_36386, AuxNs238, aux_decl_162, finsum_mem_eq_finite_toFinset_sum _ h_step_34767,
      finsum_mem_eq_finite_toFinset_sum _ h_step_34767, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_eq_lem_128]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, aux_decl_67]
    simp only [hA, hxF T hT, h_step_46597]
  have h_step_39357 : (h_step_53160 : ℂ) = aux_decl_177 l aux_sym_2711 := by
    rw [h_step_21277, aux_sym_7370, aux_decl_177, finsum_mem_eq_finite_toFinset_sum _ h_step_34767,
      finsum_mem_eq_finite_toFinset_sum _ h_step_34767, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [eval_eq_lem_128, eval_eq_lem_16]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, aux_decl_67]
    simp only [hA, hxF T hT, h_step_46597]
  set aux_sym_4399 : Fin 3 → F := fun i => φ (r i) with h_step_26005
  have hR : AuxNs297 lF h_step_4135 h_step_53160 aux_sym_4399 := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, aux_decl_67]
      simp only [hA, h_step_26005, hφ, h_step_46597]
      have h := aux_sym_514
      simp only [aux_decl_67] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, aux_decl_67]
      simp only [hA, h_step_26005, hφ, h_step_46597, h_step_24359]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, aux_decl_67]
      simp only [hA, h_step_26005, hφ, h_step_46597, h_step_24359, h_step_39357]
      have h := hc0
      simp only [aux_decl_67] at h
      linear_combination -h
  have aux_sym_8036 : aux_sym_7047 l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have aux_sym_8842 := aux_sym_8266.G.number_field_finrank_ne_zero_lem K1 F φ (Fin 9) (aux_sym_7047 l1 r) aux_sym_8036
  have aux_sym_5060 : (fun i => φ (aux_sym_7047 l1 r i)) = aux_sym_7047 lF aux_sym_4399 := by
    funext i
    fin_cases i <;> simp [aux_sym_7047, h_step_26005, h_step_28314]
  rw [aux_sym_5060] at aux_sym_8842
  rw [← aux_sym_8842, ← (aux_sym_8266.G.ring_hom_eq_lem_32 K1 F φ l1), ← h_step_26621]
  set N : ℕ := aux_sym_61 l aux_sym_2711 with h_step_50861
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => aux_sym_7047 lF aux_sym_4399 i.succ with hy
  have he : aux_sym_7047 lF aux_sym_4399 = aux_sym_8266.G.optionDef_69 y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [aux_sym_8266.G.optionDef_69, aux_sym_7047]
    | succ j => simp [aux_sym_8266.G.optionDef_69, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have aux_sym_6804 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr aux_sym_6804
    set ι' := (v (N : F))⁻¹ with hι'
    have h_step_35943 : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (le_of_place_lem_93 v N)
    have hx : ∀ T ∈ auxDef_8330 l aux_sym_2711, v (aux_sym_10451 T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨aux_sym_2593, h1, h2, h3⟩ := h_step_31441 T hT
      have h := le_of_place_lem_4 aux_sym_8266.C.aux_lem_7645 v h_step_39598 h_step_633 hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_step_35943)
    have h_step_43164 : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_35943))
    obtain ⟨h1, h2⟩ := aux_le_lem_4362 v.val (fun x y => v.add_le x y) (le_of_place_lem_93 v) (auxDef_8330 l aux_sym_2711) h_step_34767 aux_sym_10451 lF
      (m * ι' ^ 2) hX h_step_43164 hx
    have := aux_le_lem_9638 v.val (fun x y => v.add_le x y) (le_of_place_lem_93 v) hR (m * ι' ^ 2) hX h_step_43164 h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with h_step_37235
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_step_37235]; nlinarith
    have h_step_43164 : v lF ≤ X := hlm.trans (by rw [h_step_37235]; nlinarith)
    have hx : ∀ T ∈ auxDef_8330 l aux_sym_2711, v (aux_sym_10451 T) ≤ X := by
      intro T hT
      obtain ⟨aux_sym_2593, h1, h2, h3⟩ := h_step_31441 T hT
      have h := le_of_place_lem_3 aux_sym_8266.C.aux_lem_22969 v h_step_39598 h_step_633 hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((auxDef_8330 l aux_sym_2711).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast aux_le_lem_10694 l aux_sym_2711
    obtain ⟨h1, h2⟩ := aux_le_lem_2979 v.val (fun k => InfinitePlace.map_natCast v k) (auxDef_8330 l aux_sym_2711) h_step_34767
      aux_sym_10451 lF N X hcard hX h_step_43164 hx
    have := aux_le_lem_1774 v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX h_step_43164 h1 h2 i
    refine this.trans ?_
    rw [h_step_37235, hc]
    have aux_sym_1236 : 0 ≤ m ^ 3 := by positivity
    have aux_sym_8366 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := aux_sym_8266.G.aux_lem_881 F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := aux_sym_8266.G.number_field_finrank_eq_lem F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have aux_sym_6653 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have h_step_47768 : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_le_lem_629
  have h_step_33088 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ aux_sym_6653]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [h_step_47768]; linarith) aux_sym_6653.le
  nlinarith [hG, hm]

end

end aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_1517 (h_step_55493 : aux_sym_8266.aux_sym_6392.U.complexDef_602) : aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs7.numberFieldPolyFinrankDef_25 :=
  aux_sym_8266.aux_sym_6392.WeierstrassIntermediateFieldNs.aux_lem_1517 h_step_55493

end aux_sym_8266.aux_sym_6392
