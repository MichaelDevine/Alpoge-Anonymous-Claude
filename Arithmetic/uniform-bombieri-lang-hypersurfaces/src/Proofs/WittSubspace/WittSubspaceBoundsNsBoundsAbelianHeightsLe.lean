import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs524PolyProdStruct
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.AbelianHeights.AbelianHeightsNs260AbelianHeightsEq
import Proofs.WittSubspace.WittSubspaceBasicNsBasicAbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs342AbsLe816
import Proofs.AbelianHeights.AbelianHeightsNs342NormLe910
import Proofs.WittSubspace.WittSubspaceNs956InfPlaceFin
import Proofs.WittSubspace.GInfPlaceProd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma abelian_heights_le_lem_410 {l : ℂ} (Λ : AbelianHeightsNs22 l) : Λ.L1.lattice ≤ Λ.L2.lattice := by
  unfold PeriodPair.lattice
  rw [Submodule.span_le]
  intro z hz
  rcases hz with rfl | hz
  · rw [Λ.prop_fld_1538]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))
  · rw [Set.mem_singleton_iff.mp hz, Λ.hM1]
    exact Submodule.add_mem _
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₁_mem_lattice _))
      (by rw [← zsmul_eq_mul]; exact Submodule.smul_mem _ _ (PeriodPair.ω₂_mem_lattice _))

lemma abelian_heights_ne_zero_lem_288 {l : ℂ} (Λ : AbelianHeightsNs22 l) : l ≠ 0 ∧ l ≠ 1 := by
  have key : ¬ (l = 0 ∨ l = 1) := by
    intro hl
    obtain ⟨z, hz, hwp⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_1746 Λ.L1 (l + polynomial_rings_le_lem_2 l / 3)
    have hns := AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs260.abelian_heights_prop_lem_518 Λ.L1 (polynomial_rings_le_lem_2 l) hz
    rw [AbelianHeightsNs446.MatrixLinearNs1640.U.abelian_heights_eq_lem_2520 Λ.L1 l Λ.logExpDef_12] at hns
    have hx : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238 Λ.L1 (polynomial_rings_le_lem_2 l) z = l := by
      simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_238, hwp]; ring
    rw [hx] at hns
    rw [nonsingular_iff', equation_iff'] at hns
    obtain ⟨he, hd⟩ := hns
    simp only [CoreArithmeticNs2748, polynomial_rings_le_lem_2] at he hd
    have hy : AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 Λ.L1 z = 0 := by
      rcases hl with rfl | rfl
      · have : AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
      · have : AbelianHeightsNs446.MatrixLinearNs1640.U.derivDef_122 Λ.L1 z ^ 2 = 0 := by linear_combination he
        exact pow_eq_zero_iff (n := 2) (by norm_num)           |>.mp this
    rw [hy] at hd
    rcases hl with rfl | rfl <;> norm_num at hd
  exact ⟨fun h => key (Or.inl h), fun h => key (Or.inr h)⟩

end

end AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

namespace AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

open Polynomial WeierstrassCurve.Affine

noncomputable section

lemma witt_subspace_eq_zero_lem_82 (W₁ W₂ : WeierstrassCurve ℂ) (hW : W₁ = W₂) (x y : ℂ)
    (h1 : W₁.toAffine.Nonsingular x y) (h2 : W₂.toAffine.Nonsingular x y) (n : ℕ)
    (hn : n • (Point.some x y h2 : W₂.toAffine.Point) = 0) :
    n • (Point.some x y h1 : W₁.toAffine.Point) = 0 := by
  subst hW
  exact hn

lemma artin_galois_eq_lem_554 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l) :
    (CoreArithmeticNs2748 lF).map (algebraMap F ℂ) = CoreArithmeticNs2748 l := by
  simp only [WeierstrassCurve.map, CoreArithmeticNs2748, polynomial_rings_le_lem_2, map_zero, map_neg, map_add, map_one,
    IntermediateField.algebraMap_apply, hl]

lemma witt_subspace_ne_zero_lem_54 (F : IntermediateField ℚ ℂ) (lF : F) {l : ℂ} (hl : (lF : ℂ) = l)
    (T : (CoreArithmeticNs2748 l).toAffine.Point) (hT : T ≠ 0) (hx : wittSubspaceDef_1026 T ∈ F) (hy : AbelianHeightsNs446.V.absDef_186 T ∈ F) (n : ℕ)
    (hn : n • T = 0) :
    ∃ IsSuppCoeffTotDegExistsPred : (CoreArithmeticNs2748 lF).toAffine.Point, ((wittSubspaceDef_1026 IsSuppCoeffTotDegExistsPred : F) : ℂ) = wittSubspaceDef_1026 T ∧ n • IsSuppCoeffTotDegExistsPred = 0 ∧ IsSuppCoeffTotDegExistsPred ≠ 0 := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have hx' : x ∈ F := hx
    have hy' : y ∈ F := hy
    have hW := artin_galois_eq_lem_554 F lF hl
    have hF : (CoreArithmeticNs2748 lF).toAffine.Nonsingular (⟨x, hx'⟩ : F) ⟨y, hy'⟩ := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := (CoreArithmeticNs2748 lF).toAffine)
        (f := algebraMap F ℂ) (algebraMap F ℂ).injective]
      show ((CoreArithmeticNs2748 lF).map (algebraMap F ℂ)).toAffine.Nonsingular x y
      rw [hW]
      exact h
    refine ⟨.some _ _ hF, rfl, ?_, Point.some_ne_zero _⟩
    have hinj : Function.Injective (AbelianHeightsNs446.V.complexAnalyticDef_134 lF ℂ) := Point.map_injective _
    apply hinj
    rw [map_nsmul, map_zero]
    exact witt_subspace_eq_zero_lem_82 ((CoreArithmeticNs2748 lF).baseChange ℂ) (CoreArithmeticNs2748 l) hW x y _ h n hn

lemma witt_subspace_mem_lem_220 (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (S : Set ℂ)
    (hS : S.Finite) (h_card_hyp_122 : ∀ x ∈ S, IsIntegral ℚ x) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ (∀ a, ι a ∈ F) ∧ S ⊆ F := by
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin h_card_hyp_122
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv.finiteDimensional
  refine ⟨ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S, inferInstance, ?_, ?_⟩
  · intro a
    exact (le_sup_left : ι.toRatAlgHom.fieldRange ≤ _) ⟨a, rfl⟩
  · intro x hx
    exact (le_sup_right : IntermediateField.adjoin ℚ S ≤ _) (IntermediateField.subset_adjoin ℚ S hx)

section Bounds

variable {F : Type} [Field F]

lemma witt_subspace_le_lem_1060 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y)) {r a b c : F}
    {B : ℝ} (hB : 1 ≤ B) (ha : w a ≤ B) (hb : w b ≤ B) (hc : w c ≤ B)
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ B := by
  by_contra hr
  rw [not_le] at hr
  have h1 : 1 < w r := lt_of_le_of_lt hB hr
  have h_le_hyp_5428 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ B * w r ^ 2 := by
    rw [h_le_hyp_5428, AbsoluteValue.map_neg]
    have p1 : w (a * r ^ 2) ≤ B * w r ^ 2 := by
      rw [map_mul, map_pow]; exact mul_le_mul_of_nonneg_right ha (by positivity)
    have p2 : w (b * r) ≤ B * w r ^ 2 := by
      rw [map_mul]
      have : w r ≤ w r ^ 2 := by nlinarith
      calc w b * w r ≤ B * w r := mul_le_mul_of_nonneg_right hb (w.nonneg _)
        _ ≤ B * w r ^ 2 := mul_le_mul_of_nonneg_left this (by linarith)
    have core_arithmetic_ne_zero_lem_70 : w c ≤ B * w r ^ 2 := by
      have : 1 ≤ w r ^ 2 := by nlinarith
      nlinarith
    exact (hna _ _).trans (max_le ((hna _ _).trans (max_le p1 p2)) core_arithmetic_ne_zero_lem_70)
  rw [map_pow] at e
  have hpos : 0 < w r ^ 2 := by positivity
  have : w r * w r ^ 2 ≤ B * w r ^ 2 := by nlinarith
  have := le_of_mul_le_mul_right this hpos
  linarith

lemma witt_subspace_le_lem_1154 (w : AbsoluteValue F ℝ) {r a b c : F}
    (h : r ^ 3 + a * r ^ 2 + b * r + c = 0) : w r ≤ 1 + w a + w b + w c := by
  by_cases hr : w r ≤ 1
  · have := w.nonneg a; have := w.nonneg b; have := w.nonneg c; linarith
  rw [not_le] at hr
  have h_le_hyp_5428 : r ^ 3 = -(a * r ^ 2 + b * r + c) := by linear_combination h
  have e : w (r ^ 3) ≤ w a * w r ^ 2 + w b * w r + w c := by
    rw [h_le_hyp_5428, AbsoluteValue.map_neg]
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

end AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

namespace AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.WittSubspaceBasicNs

noncomputable section

section Entries

variable {F : Type} [Field F] [CharZero F] [DecidableEq F]

def ArtinGaloisNs46 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l)

def CoreArithmeticNs2740 {α : Type*} (s : Set α) (x : α → F) (l : F) : F :=
  ∑ᶠ i ∈ s, (2 * (x i * (x i - 1) * (x i - l)) + x i * (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l))

lemma witt_subspace_le_lem_554 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {α : Type*} (s : Set α) (hs : s.Finite) (x : α → F) (l : F)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (ArtinGaloisNs46 s x l) ≤ X ^ 2 ∧ w (CoreArithmeticNs2740 s x l) ≤ X ^ 3 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have abelianHeightsDef_260 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    exact witt_subspace_le_lem_1334 w hna abelianHeightsDef_260 hl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l) ≤ X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    refine witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_1334 w hna ?_ ?_) (hl.trans hX2)
    · exact witt_subspace_le_lem_818 w hint 3 (abelian_heights_le_lem_990 w hxi 2)
    · exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_818 w hint 2 matrix_linear_eq_lem_2406) hxi h_step_hyp_61424).trans_eq (by ring)
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_964 w hxi (witt_subspace_le_lem_360 w hna hxi abelianHeightsDef_260) h_step_hyp_61424) (witt_subspace_le_lem_360 w hna hxi hl)
      (by positivity)).trans_eq (by ring)
  refine ⟨sum_le_lem_330 w hna hs _ _ (by positivity) hf', ?_⟩
  refine sum_le_lem_330 w hna hs _ _ (by positivity) fun i hi => ?_
  refine witt_subspace_le_lem_1334 w hna (witt_subspace_le_lem_818 w hint 2 (hf i hi)) ?_
  exact (witt_subspace_le_lem_964 w (hx i hi) (hf' i hi) h_step_hyp_61424).trans_eq (by ring)

lemma witt_subspace_le_of_ncard_lem (w : AbsoluteValue F ℝ) (log_height_abs_le_lem : ∀ k : ℕ, w (k : F) = k) {α : Type*} (s : Set α)
    (hs : s.Finite) (x : α → F) (l : F) (N X : ℝ) (hN : (s.ncard : ℝ) ≤ N) (hX : 1 ≤ X)
    (hl : w l ≤ X) (hx : ∀ i ∈ s, w (x i) ≤ X) :
    w (ArtinGaloisNs46 s x l) ≤ N * (8 * X ^ 2) ∧ w (CoreArithmeticNs2740 s x l) ≤ N * (16 * X ^ 3) := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hsum : ∀ (g : α → F) (B : ℝ), 0 ≤ B → (∀ i ∈ s, w (g i) ≤ B) →
      w (∑ᶠ i ∈ s, g i) ≤ N * B := fun g B hB h =>
    (ncard_sum_le_lem_2 w hs g B h).trans (mul_le_mul_of_nonneg_right hN hB)
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ 2 * X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have hf' : ∀ i ∈ s, w (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l) ≤ 8 * X ^ 2 := by
    intro i hi
    have hxi := hx i hi
    have e1 := w.add_le (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i) l
    have e2 := w.add_le (3 * x i ^ 2) (2 * polynomial_rings_le_lem_2 l * x i)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 3, map_mul, witt_subspace_eq_lem_538 w log_height_abs_le_lem 2, map_pow] at e2
    have p1 : w (x i) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (w.nonneg _) hxi 2
    have p2 : w (polynomial_rings_le_lem_2 l) * w (x i) ≤ (2 * X) * X := mul_le_mul matrix_linear_eq_lem_2406 hxi (w.nonneg _) (by linarith)
    nlinarith
  have hf : ∀ i ∈ s, w (x i * (x i - 1) * (x i - l)) ≤ 4 * X ^ 3 := by
    intro i hi
    have hxi := hx i hi
    have witt_subspace_eq_lem_336 : w (x i - 1) ≤ 2 * X := by
      have := witt_subspace_ne_zero_lem_258 w (x i) 1
      rw [map_one] at this
      linarith
    have core_arithmetic_exists_lem_182 : w (x i - l) ≤ 2 * X := by
      have := witt_subspace_ne_zero_lem_258 w (x i) l
      linarith
    exact (witt_subspace_le_lem_964 w (witt_subspace_le_lem_964 w hxi witt_subspace_eq_lem_336 h_step_hyp_61424) core_arithmetic_exists_lem_182 (by positivity)).trans_eq (by ring)
  refine ⟨hsum _ _ (by positivity) hf', hsum _ _ (by positivity) fun i hi => ?_⟩
  have e := w.add_le (2 * (x i * (x i - 1) * (x i - l))) (x i * (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l))
  rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 2] at e
  have em := map_mul w (x i) (3 * x i ^ 2 + 2 * polynomial_rings_le_lem_2 l * x i + l)
  have p := mul_le_mul (hx i hi) (hf' i hi) (w.nonneg _) h_step_hyp_61424
  have := hf i hi
  have e2 : (OfNat.ofNat 2 : ℝ) = 2 := rfl
  nlinarith

structure MatrixLinearNs100 (l t1 t2 : F) (r : Fin 3 → F) : Prop where
  c2 : -(r 0 + r 1 + r 2) = -(1 + l)
  c1 : r 0 * r 1 + r 0 * r 2 + r 1 * r 2 = l - 5 * t1
  c0 : -(r 0 * r 1 * r 2) = -4 * polynomial_rings_le_lem_2 l * t1 - 7 * t2

lemma abelian_heights_eq_zero_lem_208 (r : Fin 3 → F) (i : Fin 3) :
    r i ^ 3 + (-(r 0 + r 1 + r 2)) * r i ^ 2 + (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) * r i +
      (-(r 0 * r 1 * r 2)) = 0 := by
  fin_cases i <;> simp <;> ring

lemma witt_subspace_le_lem_1216 (w : AbsoluteValue F ℝ) (hna : ∀ x y, w (x + y) ≤ max (w x) (w y))
    (hint : ∀ k : ℕ, w (k : F) ≤ 1) {l t1 t2 : F} {r : Fin 3 → F} (hR : MatrixLinearNs100 l t1 t2 r)
    (X : ℝ) (hX : 1 ≤ X) (hl : w l ≤ X) (h1 : w t1 ≤ X ^ 2) (h2 : w t2 ≤ X ^ 3) :
    ∀ i : Fin 8, w (abelianHeightsDef_556 l r i.succ) ≤ X ^ 3 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_hyp_8760 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have abelianHeightsDef_260 : w (1 : F) ≤ X := by rw [map_one]; exact hX
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    exact witt_subspace_le_lem_1334 w hna abelianHeightsDef_260 hl
  have matrix_linear_eq_lem_9940 : w (-(r 0 + r 1 + r 2)) ≤ X ^ 3 := by
    rw [hR.c2]; exact matrix_linear_eq_lem_2406.trans (hX2.trans h_le_hyp_8760)
  have matrix_linear_eq_lem_662 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X ^ 3 := by
    rw [hR.c1]; exact (witt_subspace_le_lem_360 w hna (hl.trans hX2) (witt_subspace_le_lem_818 w hint 5 h1)).trans h_le_hyp_8760
  have matrix_linear_eq_lem_8308 : w (-(r 0 * r 1 * r 2)) ≤ X ^ 3 := by
    rw [hR.c0]
    refine witt_subspace_le_lem_360 w hna ?_ (witt_subspace_le_lem_818 w hint 7 h2)
    have : w (-4 * polynomial_rings_le_lem_2 l * t1) = w (4 * (polynomial_rings_le_lem_2 l * t1)) := by
      rw [show (-4 : F) * polynomial_rings_le_lem_2 l * t1 = -(4 * (polynomial_rings_le_lem_2 l * t1)) by ring, AbsoluteValue.map_neg]
    rw [this]
    exact witt_subspace_le_lem_818 w hint 4 ((witt_subspace_le_lem_964 w matrix_linear_eq_lem_2406 h1 h_step_hyp_61424).trans_eq (by ring))
  have hr : ∀ j : Fin 3, w (r j) ≤ X ^ 3 := fun j =>
    witt_subspace_le_lem_1060 w hna (one_le_pow₀ hX) matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 (abelian_heights_eq_zero_lem_208 r j)
  intro i
  fin_cases i
  · exact hl.trans (hX2.trans h_le_hyp_8760)
  · show w (-(1 + l)) ≤ _
    exact (show w (polynomial_rings_le_lem_2 l) ≤ X by exact matrix_linear_eq_lem_2406).trans (hX2.trans h_le_hyp_8760)
  · exact matrix_linear_eq_lem_9940
  · exact matrix_linear_eq_lem_662
  · exact matrix_linear_eq_lem_8308
  · exact hr 0
  · exact hr 1
  · exact hr 2

lemma witt_subspace_le_lem_200 (w : AbsoluteValue F ℝ) (log_height_abs_le_lem : ∀ k : ℕ, w (k : F) = k) {l t1 t2 : F}
    {r : Fin 3 → F} (hR : MatrixLinearNs100 l t1 t2 r) (N X : ℝ) (hN : 1 ≤ N) (hX : 1 ≤ X) (hl : w l ≤ X)
    (h1 : w t1 ≤ N * (8 * X ^ 2)) (h2 : w t2 ≤ N * (16 * X ^ 3)) :
    ∀ i : Fin 8, w (abelianHeightsDef_556 l r i.succ) ≤ 220 * N * X ^ 3 := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h_le_hyp_8760 : X ^ 2 ≤ X ^ 3 := by nlinarith
  have hNX : X ^ 3 ≤ N * X ^ 3 := le_mul_of_one_le_left (by positivity) hN
  have matrix_linear_eq_lem_2406 : w (polynomial_rings_le_lem_2 l) ≤ 2 * X := by
    unfold polynomial_rings_le_lem_2
    rw [AbsoluteValue.map_neg]
    have := w.add_le 1 l
    rw [map_one] at this
    linarith
  have matrix_linear_eq_lem_9940 : w (-(r 0 + r 1 + r 2)) ≤ 2 * X := by rw [hR.c2]; exact matrix_linear_eq_lem_2406
  have matrix_linear_eq_lem_662 : w (r 0 * r 1 + r 0 * r 2 + r 1 * r 2) ≤ X + 40 * N * X ^ 2 := by
    rw [hR.c1]
    have := witt_subspace_ne_zero_lem_258 w l (5 * t1)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 5] at this
    linarith
  have matrix_linear_eq_lem_8308 : w (-(r 0 * r 1 * r 2)) ≤ 176 * N * X ^ 3 := by
    rw [hR.c0]
    have := witt_subspace_ne_zero_lem_258 w (-4 * polynomial_rings_le_lem_2 l * t1) (7 * t2)
    rw [witt_subspace_eq_lem_538 w log_height_abs_le_lem 7] at this
    have h4 : w (-4 * polynomial_rings_le_lem_2 l * t1) = 4 * (w (polynomial_rings_le_lem_2 l) * w t1) := by
      rw [show (-4 : F) * polynomial_rings_le_lem_2 l * t1 = -(4 * (polynomial_rings_le_lem_2 l * t1)) by ring, AbsoluteValue.map_neg,
        witt_subspace_eq_lem_538 w log_height_abs_le_lem 4, map_mul]
    have p : w (polynomial_rings_le_lem_2 l) * w t1 ≤ (2 * X) * (N * (8 * X ^ 2)) :=
      mul_le_mul matrix_linear_eq_lem_2406 h1 (w.nonneg _) (by positivity)
    nlinarith
  have hr : ∀ j : Fin 3, w (r j) ≤ 220 * N * X ^ 3 := by
    intro j
    have := witt_subspace_le_lem_1154 w (abelian_heights_eq_zero_lem_208 r j)
    have hN2 : X ^ 2 ≤ N * X ^ 2 := le_mul_of_one_le_left (by positivity) hN
    nlinarith
  have h_eq_hyp_6070 : X ≤ N * X ^ 3 := hX2.trans (h_le_hyp_8760.trans hNX)
  intro i
  fin_cases i
  · show w l ≤ _; nlinarith
  · show w (-(1 + l)) ≤ _
    have : w (polynomial_rings_le_lem_2 l) ≤ 2 * X := matrix_linear_eq_lem_2406
    unfold polynomial_rings_le_lem_2 at this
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

end AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

namespace AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.V.WittSubspaceBasicNs NumberField

noncomputable section

lemma witt_subspace_eq_of_poly_lem_2 {R : Type} [CommRing R] (a b c a' b' c' : R)
    (h : X ^ 3 + Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c =
      X ^ 3 + Polynomial.C a' * X ^ 2 + Polynomial.C b' * X + Polynomial.C c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h2 := congrArg (fun p => Polynomial.coeff p 2) h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at h2 h1 h0
  exact ⟨h2, h1, h0⟩

lemma poly_eq_of_prod_lem {R : Type} [CommRing R] (ρ : Fin 3 → R) :
    ∏ i : Fin 3, (X - Polynomial.C (ρ i)) =
      X ^ 3 + Polynomial.C (-(ρ 0 + ρ 1 + ρ 2)) * X ^ 2 +
        Polynomial.C (ρ 0 * ρ 1 + ρ 0 * ρ 2 + ρ 1 * ρ 2) * X + Polynomial.C (-(ρ 0 * ρ 1 * ρ 2)) := by
  rw [Fin.prod_univ_three]
  simp only [map_neg, map_add, map_mul]
  ring

lemma log_exp_le_lem_154 : Real.log ((10 : ℝ) ^ 6) ≤ 143 / 10 := by
  have h_step_hyp_27294 : (10 : ℝ) ^ 6 < Real.exp 14 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    calc (10 : ℝ) ^ 6 < 2.7182818283 ^ 14 := by norm_num
      _ ≤ Real.exp 1 ^ 14 := pow_le_pow_left₀ (by norm_num) h.le 14
  have := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h_step_hyp_27294
  exact le_of_lt (this.trans (by norm_num))

theorem witt_subspace_eq_lem_122 (h_step_hyp_62682 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsNeZeroPred90) : AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524.IsPolyLogHeightFinrankLePred2 := by
  intro l Λ K1 _ _ ι l1 r val_fld_1682 hg
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_59530⟩ := abelian_heights_ne_zero_lem_288 Λ
  have h_finrank_le_hyp_46 := abelian_heights_le_lem_410 Λ
  set MatrixLinearNs774 := AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624 Λ.L1 Λ.L2 (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) with h_step_hyp_33144
  haveI : Finite MatrixLinearNs774 := (AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_3048 l Λ.L1 Λ.L2 Λ.logExpDef_12 h_finrank_le_hyp_46).1
  have h_step_hyp_30152 : nat_deg_exists_lem l MatrixLinearNs774 = Λ.N := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_326 l Λ.L1 Λ.L2 Λ.M Λ.logExpDef_12 Λ.prop_fld_1538 Λ.hM1
  have h_poly_hyp_80 : Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = g l MatrixLinearNs774 := by
    have hb : Λ.core_arithmetic_eq_lem_17920 2 = Λ.L2 := by simp [AbelianHeightsNs22.core_arithmetic_eq_lem_17920]
    rw [AbelianHeightsNs22.linear_recurrence_eq_zero_of_submodule_matrix_lem_4, hb]
    exact AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2130 l Λ.L1 Λ.L2 Λ.logExpDef_12 h_finrank_le_hyp_46
  have hn : 0 < nat_deg_exists_lem l MatrixLinearNs774 := val_lt_lem_2 l MatrixLinearNs774
  rw [h_poly_hyp_80, poly_eq_of_prod_lem] at hg
  obtain ⟨norm_le_lem_26, hc1, hc0⟩ := witt_subspace_eq_of_poly_lem_2 _ _ _ _ _ _ hg
  have h_step_hyp_43618 : IsAlgebraic ℚ l := by
    rw [← val_fld_1682]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l1).algHom ι.toRatAlgHom
  have h_step_hyp_46074 : ∀ T ∈ abelianHeightsDef_522 l MatrixLinearNs774, IsIntegral ℚ (wittSubspaceDef_1026 T) ∧ IsIntegral ℚ (AbelianHeightsNs446.V.absDef_186 T) := by
    intro T hT
    cases T with
    | zero => exact absurd rfl hT.2
    | some x y h =>
      have h_le_hyp_8126 := witt_subspace_eq_zero_lem_122 l MatrixLinearNs774 hT.1
      have hfo : addOrderOf (Point.some x y h : (CoreArithmeticNs2748 l).toAffine.Point) ≠ 0 :=
        (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, hn, h_le_hyp_8126⟩).addOrderOf_pos.ne'
      obtain ⟨ha, hb⟩ := h_step_hyp_62682 l h_step_hyp_43618 x y h hfo
      exact ⟨ha.isIntegral, hb.isIntegral⟩
  set S : Set ℂ := wittSubspaceDef_1026 '' abelianHeightsDef_522 l MatrixLinearNs774 ∪ AbelianHeightsNs446.V.absDef_186 '' abelianHeightsDef_522 l MatrixLinearNs774 with hS
  have h_finite_hyp_166 : S.Finite := ((abelian_heights_finite_lem_8 l MatrixLinearNs774).image _).union ((abelian_heights_finite_lem_8 l MatrixLinearNs774).image _)
  have h_mem_hyp_42 : ∀ z ∈ S, IsIntegral ℚ z := by
    rintro z (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
    · exact (h_step_hyp_46074 T hT).1
    · exact (h_step_hyp_46074 T hT).2
  obtain ⟨F, hfd, h_step_hyp_39624, h_mem_hyp_232⟩ := witt_subspace_mem_lem_220 K1 ι S h_finite_hyp_166 h_mem_hyp_42
  have : NumberField F := {}
  let φ : K1 →+* F := ι.codRestrict F h_step_hyp_39624
  have hφ : ∀ a, ((φ a : F) : ℂ) = ι a := fun a => rfl
  set lF : F := φ l1 with h_step_hyp_32096
  have h_eq_hyp_8118 : (lF : ℂ) = l := val_fld_1682
  have h_ne_zero_hyp_1420 : lF ≠ 0 := by
    intro h; apply h_ne_zero_hyp_608; rw [← h_eq_hyp_8118, h]; rfl
  have h_ne_hyp_6 : lF ≠ 1 := by
    intro h; apply h_step_hyp_59530; rw [← h_eq_hyp_8118, h]; rfl
  let polynomial_rings_eq_lem_7034 : (CoreArithmeticNs2748 l).toAffine.Point → F := fun T =>
    @dite _ (wittSubspaceDef_1026 T ∈ F) (Classical.propDecidable _) (fun h => ⟨wittSubspaceDef_1026 T, h⟩) (fun _ => 0)
  have hxF : ∀ T ∈ abelianHeightsDef_522 l MatrixLinearNs774, ((polynomial_rings_eq_lem_7034 T : F) : ℂ) = wittSubspaceDef_1026 T := by
    intro T hT
    simp only [polynomial_rings_eq_lem_7034]
    split
    · rfl
    · next h => exact absurd (h_mem_hyp_232 (Or.inl ⟨T, hT, rfl⟩)) h
  have h_mem_hyp_2430 : ∀ T ∈ abelianHeightsDef_522 l MatrixLinearNs774, ∃ IsSuppCoeffTotDegExistsPred : (CoreArithmeticNs2748 lF).toAffine.Point,
      wittSubspaceDef_1026 IsSuppCoeffTotDegExistsPred = polynomial_rings_eq_lem_7034 T ∧ nat_deg_exists_lem l MatrixLinearNs774 • IsSuppCoeffTotDegExistsPred = 0 ∧ IsSuppCoeffTotDegExistsPred ≠ 0 := by
    intro T hT
    obtain ⟨IsSuppCoeffTotDegExistsPred, h1, h2, h3⟩ := witt_subspace_ne_zero_lem_54 F lF h_eq_hyp_8118 T hT.2 (h_mem_hyp_232 (Or.inl ⟨T, hT, rfl⟩))
      (h_mem_hyp_232 (Or.inr ⟨T, hT, rfl⟩)) _ (witt_subspace_eq_zero_lem_122 l MatrixLinearNs774 hT.1)
    exact ⟨IsSuppCoeffTotDegExistsPred, Subtype.ext (h1.trans (hxF T hT).symm), h2, h3⟩
  set h_step_hyp_4714 : F := ArtinGaloisNs46 (abelianHeightsDef_522 l MatrixLinearNs774) polynomial_rings_eq_lem_7034 lF with h_step_hyp_41224
  set h_step_hyp_60054 : F := CoreArithmeticNs2740 (abelianHeightsDef_522 l MatrixLinearNs774) polynomial_rings_eq_lem_7034 lF with h_step_hyp_24006
  have h_finite_hyp_136 := abelian_heights_finite_lem_8 l MatrixLinearNs774
  have hA : ∀ z : F, algebraMap F ℂ z = (z : ℂ) := fun _ => rfl
  have h_eq_hyp_4296 : (h_step_hyp_4714 : ℂ) = lin_indep_iff_of_mvpoly_poly_lem l MatrixLinearNs774 := by
    rw [h_step_hyp_41224, ArtinGaloisNs46, lin_indep_iff_of_mvpoly_poly_lem, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_136,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_136, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [deriv_ncard_le_lem]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, polynomial_rings_le_lem_2]
    simp only [hA, hxF T hT, h_eq_hyp_8118]
  have h_eq_hyp_6852 : (h_step_hyp_60054 : ℂ) = matrix_linear_iff_of_mvpoly_poly_lem_2 l MatrixLinearNs774 := by
    rw [h_step_hyp_24006, CoreArithmeticNs2740, matrix_linear_iff_of_mvpoly_poly_lem_2, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_136,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_136, ← hA, map_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Set.Finite.mem_toFinset] at hT
    rw [deriv_ncard_le_lem, abelian_heights_eq_lem_416]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_neg, map_one, map_sub, polynomial_rings_le_lem_2]
    simp only [hA, hxF T hT, h_eq_hyp_8118]
  set prod_eq_of_mvpoly_poly_lem_28 : Fin 3 → F := fun i => φ (r i) with h_step_hyp_29440
  have hR : MatrixLinearNs100 lF h_step_hyp_4714 h_step_hyp_60054 prod_eq_of_mvpoly_poly_lem_28 := by
    refine ⟨?_, ?_, ?_⟩
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, polynomial_rings_le_lem_2]
      simp only [hA, h_step_hyp_29440, hφ, h_eq_hyp_8118]
      have h := norm_le_lem_26
      simp only [polynomial_rings_le_lem_2] at h
      linear_combination -h
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, polynomial_rings_le_lem_2]
      simp only [hA, h_step_hyp_29440, hφ, h_eq_hyp_8118, h_eq_hyp_4296]
      linear_combination -hc1
    · apply (algebraMap F ℂ).injective
      simp only [map_neg, map_add, map_mul, map_sub, map_ofNat, map_one, polynomial_rings_le_lem_2]
      simp only [hA, h_step_hyp_29440, hφ, h_eq_hyp_8118, h_eq_hyp_4296, h_eq_hyp_6852]
      have h := hc0
      simp only [polynomial_rings_le_lem_2] at h
      linear_combination -h
  have coeff_ne_zero_of_val_lem : abelianHeightsDef_556 l1 r ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have val_fld_5392 := AbelianHeightsNs446.G.LogHeightFinrankStruct K1 F φ (Fin 9) (abelianHeightsDef_556 l1 r) coeff_ne_zero_of_val_lem
  have mvpoly_poly_coeff_eq_lem_106 : (fun i => φ (abelianHeightsDef_556 l1 r i)) = abelianHeightsDef_556 lF prod_eq_of_mvpoly_poly_lem_28 := by
    funext i
    fin_cases i <;> simp [abelianHeightsDef_556, h_step_hyp_29440, h_step_hyp_32096]
  rw [mvpoly_poly_coeff_eq_lem_106] at val_fld_5392
  rw [← val_fld_5392, ← (AbelianHeightsNs446.G.WittSubspaceStruct78 K1 F φ l1), ← h_step_hyp_30152]
  set N : ℕ := nat_deg_exists_lem l MatrixLinearNs774 with h_step_hyp_57466
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hn
  set y : Fin 8 → F := fun i => abelianHeightsDef_556 lF prod_eq_of_mvpoly_poly_lem_28 i.succ with hy
  have he : abelianHeightsDef_556 lF prod_eq_of_mvpoly_poly_lem_28 = AbelianHeightsNs446.G.wittSubspaceDef_482 y ∘ finSuccEquiv 8 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [AbelianHeightsNs446.G.wittSubspaceDef_482, abelianHeightsDef_556]
    | succ j => simp [AbelianHeightsNs446.G.wittSubspaceDef_482, hy]
  rw [he, Height.logHeight_comp_equiv]
  set c : ℝ := 10 ^ 6 * (N : ℝ) ^ 7 with hc
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hN1
    rw [hc]; nlinarith
  have val_fld_4070 : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfin : ∀ (v : FinitePlace F) (i : Fin 8),
      v (y i) ≤ max 1 (v lF) ^ 3 * ((v (N : F))⁻¹) ^ 6 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    have hnpos : 0 < v (N : F) := FinitePlace.pos_iff.mpr val_fld_4070
    set ι' := (v (N : F))⁻¹ with hι'
    have h_le_hyp_10096 : 1 ≤ ι' := (one_le_inv₀ hnpos).mpr (log_height_finrank_le_of_fin_place_lem v N)
    have hx : ∀ T ∈ abelianHeightsDef_522 l MatrixLinearNs774, v (polynomial_rings_eq_lem_7034 T) ≤ m * ι' ^ 2 := by
      intro T hT
      obtain ⟨IsSuppCoeffTotDegExistsPred, h1, h2, h3⟩ := h_mem_hyp_2430 T hT
      have h := witt_subspace_le_of_fin_place_lem AbelianHeightsNs446.C.abelian_heights_ne_zero_lem_62 v h_ne_zero_hyp_1420 h_ne_hyp_6 hn h2 h3
      rw [h1] at h
      rw [hι', inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact h
    have hX : 1 ≤ m * ι' ^ 2 := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ h_le_hyp_10096)
    have h_diff_on_diff_hyp_36 : v lF ≤ m * ι' ^ 2 := hlm.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_le_hyp_10096))
    obtain ⟨h1, h2⟩ := witt_subspace_le_lem_554 v.val (fun x y => v.add_le x y) (log_height_finrank_le_of_fin_place_lem v) (abelianHeightsDef_522 l MatrixLinearNs774) h_finite_hyp_136 polynomial_rings_eq_lem_7034 lF
      (m * ι' ^ 2) hX h_diff_on_diff_hyp_36 hx
    have := witt_subspace_le_lem_1216 v.val (fun x y => v.add_le x y) (log_height_finrank_le_of_fin_place_lem v) hR (m * ι' ^ 2) hX h_diff_on_diff_hyp_36 h1 h2 i
    exact this.trans_eq (by ring)
  have hinf : ∀ (v : InfinitePlace F) (i : Fin 8), v (y i) ≤ c * max 1 (v lF) ^ 3 := by
    intro v i
    set m := max 1 (v lF) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have hlm : v lF ≤ m := le_max_right _ _
    set X : ℝ := 15 * (N : ℝ) ^ 2 * m with h_mem_hyp_2866
    have hN2 : 1 ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
    have hX : 1 ≤ X := by rw [h_mem_hyp_2866]; nlinarith
    have h_diff_on_diff_hyp_36 : v lF ≤ X := hlm.trans (by rw [h_mem_hyp_2866]; nlinarith)
    have hx : ∀ T ∈ abelianHeightsDef_522 l MatrixLinearNs774, v (polynomial_rings_eq_lem_7034 T) ≤ X := by
      intro T hT
      obtain ⟨IsSuppCoeffTotDegExistsPred, h1, h2, h3⟩ := h_mem_hyp_2430 T hT
      have h := witt_subspace_le_of_inf_place_lem AbelianHeightsNs446.C.norm_eq_zero_lem_30 v h_ne_zero_hyp_1420 h_ne_hyp_6 hn h2 h3
      rw [h1] at h
      exact h
    have hcard : ((abelianHeightsDef_522 l MatrixLinearNs774).ncard : ℝ) ≤ (N : ℝ) := by exact_mod_cast ncard_le_lem_116 l MatrixLinearNs774
    obtain ⟨h1, h2⟩ := witt_subspace_le_of_ncard_lem v.val (fun k => InfinitePlace.map_natCast v k) (abelianHeightsDef_522 l MatrixLinearNs774) h_finite_hyp_136
      polynomial_rings_eq_lem_7034 lF N X hcard hX h_diff_on_diff_hyp_36 hx
    have := witt_subspace_le_lem_200 v.val (fun k => InfinitePlace.map_natCast v k) hR N X hN1 hX h_diff_on_diff_hyp_36 h1 h2 i
    refine this.trans ?_
    rw [h_mem_hyp_2866, hc]
    have prop_fld_212 : 0 ≤ m ^ 3 := by positivity
    have val_fld_5110 : 0 ≤ (N : ℝ) ^ 7 := by positivity
    nlinarith
  have hG := AbelianHeightsNs446.G.witt_subspace_eq_lem_68 F (Fin 8) y lF 3 6 N c hn hc1 hfin hinf
  have hb1 := AbelianHeightsNs446.G.LogHeightFinrankStruct12 F lF
  set d : ℝ := (Module.finrank ℚ F : ℝ) with hd
  have core_arithmetic_exists_lem_828 : 0 < d := by rw [hd]; exact_mod_cast Module.finrank_pos
  have h_log_hyp_482 : Real.log c = Real.log ((10 : ℝ) ^ 6) + 7 * Real.log (N : ℝ) := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL := log_exp_le_lem_154
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  rw [hb1] at hG
  push_cast at hG
  rw [div_le_iff₀ core_arithmetic_exists_lem_828]
  have hm : d * Real.log c ≤ d * (7 * Real.log (N : ℝ) + 143 / 10) :=
    mul_le_mul_of_nonneg_left (by rw [h_log_hyp_482]; linarith) core_arithmetic_exists_lem_828.le
  nlinarith [hG, hm]

end

end AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem witt_subspace_eq_lem_122 (h_step_hyp_62682 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsNeZeroPred90) : AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524.IsPolyLogHeightFinrankLePred2 :=
  AbelianHeightsNs446.MatrixLinearNs1640.WittSubspaceBoundsNs.witt_subspace_eq_lem_122 h_step_hyp_62682

end AbelianHeightsNs446.MatrixLinearNs1640
