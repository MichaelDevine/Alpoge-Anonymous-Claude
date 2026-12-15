module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart6
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def CombinatoricsGraphNs26 (p : M.W →ₗ[K] M.W) (c c' : ConvexMeasureNs20 M) : Prop :=
  (∀ m, ∀ w ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef, p w ∈ (matrix_linear_le_lem_32 c'.z m).linearRecurrenceDef) ∧ ∀ m, ∀ w ∈ (matrix_linear_le_lem_32 c.z' m).linearRecurrenceDef, p w ∈ (matrix_linear_le_lem_32 c'.z' m).linearRecurrenceDef

theorem CombinatoricsGraphNs26.swap {p : M.W →ₗ[K] M.W} {c c' : ConvexMeasureNs20 M} (h : CombinatoricsGraphNs26 p c c') : CombinatoricsGraphNs26 p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem matrix_linear_le_lem_366 {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    ConvexMeasureNs826.matrixLinearDef_900 U - ConvexMeasureNs826.matrixLinearDef_900 (U ⊓ X) ≤ ConvexMeasureNs826.matrixLinearDef_900 Y - ConvexMeasureNs826.matrixLinearDef_900 (X ⊓ Y) := by
  have := ConvexMeasureNs826.convex_measure_eq_lem_6674 U X; have := ConvexMeasureNs826.convex_measure_eq_lem_6674 X Y
  have := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem matrix_linear_le_lem_822 {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    ConvexMeasureNs826.matrixLinearDef_900 (J ⊓ X) - ConvexMeasureNs826.matrixLinearDef_900 (J ⊓ Y) ≤ ConvexMeasureNs826.matrixLinearDef_900 X - ConvexMeasureNs826.matrixLinearDef_900 Y := by
  have := matrix_linear_le_lem_366 (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.linearRecurrenceDef ↔ p w = 0) (IsCombinatoricsGraphLtPred14 : ∀ w, w - p w ∈ B.linearRecurrenceDef)
  {c c' : ConvexMeasureNs20 M} (h : CombinatoricsGraphNs26 p c c') (h' : CombinatoricsGraphNs26 p c' c')

include h in
private theorem matrix_linear_eq_lem_9726 (m : ℤ) (w : M.W) : p (card_abs_prod_le_lem c m w) = card_abs_prod_le_lem c' m (p w) := by
  have hc : ∀ l, card_abs_prod_le_lem c' l (p (card_abs_prod_le_lem c l w)) = p (card_abs_prod_le_lem c l w) := fun l =>
    submodule_iff_lem_200 (h.1 l _ (matrix_linear_mem_lem_2062 c l w)) (h.2 (-l) _ (matrix_linear_ne_lem_130 c l w))
  conv_rhs => rw [← sum_mem_lem_1544 c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, sum_eq_zero_lem_208 c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [matrix_linear_eq_zero_lem_1370, matrix_linear_eq_zero_lem_990, hm]

include ker IsCombinatoricsGraphLtPred14 h h' in
private theorem matrix_linear_le_lem_1104 {V : M.Sub Unit} (hV : B ≤ V) : c.convexMeasureDef_810 Unit V ≤ c'.convexMeasureDef_810 Unit V := by
  have hB : B ≤ c'.convexMeasureDef_810 Unit V := matrix_linear_iff_lem_1138 fun b hb => by
    rw [← sum_mem_lem_1544 c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h_abs_le_hyp_60 : card_abs_prod_le_lem c' m b ∈ B.linearRecurrenceDef := (ker _).2 (by rw [matrix_linear_eq_lem_9726 h', (ker b).1 hb, map_zero])
    simpa only [matrix_linear_eq_zero_lem_208] using submodule_mem_lem_436 (matrix_linear_le_lem_818 hV h_abs_le_hyp_60) (matrix_linear_mem_lem_2062 c' m b)
  have polynomial_rings_eq_lem_934 : ∀ a ∈ V.linearRecurrenceDef, p a ∈ V.linearRecurrenceDef := fun a ha => by simpa using sub_mem ha (matrix_linear_le_lem_818 hV (IsCombinatoricsGraphLtPred14 a))
  rw [matrix_linear_prop_lem_1554 c V]
  refine iSup_le fun m => matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := matrix_linear_iff_lem_482.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := matrix_linear_iff_lem_72.1 hw1
  obtain ⟨h_subset_hyp_164, ham⟩ := matrix_linear_iff_lem_482.1 ha
  have h_lt_hyp_1256 : a + b ∈ (matrix_linear_le_lem_32 c.z m).linearRecurrenceDef := add_mem ham (matrix_linear_le_lem_818 (matrix_linear_eq_lem_5722 c.z (by omega)) hb)
  have e : a + b = card_abs_prod_le_lem c m a := by
    rw [← submodule_iff_lem_200 h_lt_hyp_1256 core_arithmetic_exists_lem_718, map_add, (matrix_linear_iff_lem_430.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (card_abs_prod_le_lem c m a) (p (card_abs_prod_le_lem c m a))]
  refine add_mem (matrix_linear_le_lem_818 hB (IsCombinatoricsGraphLtPred14 _)) ?_
  rw [matrix_linear_eq_lem_9726 h]
  exact submodule_mem_lem_436 (polynomial_rings_eq_lem_934 a h_subset_hyp_164) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem matrix_linear_le_lem_210 {E : M.Sub (Fin n)} (hE : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) (h_exp_le_hyp_114 : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := matrix_linear_iff_lem_1138 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (matrix_linear_iff_lem_970 hE).1 hw
  refine matrix_linear_iff_lem_932.2 ⟨sumDef_336 c' n N x, (matrix_linear_iff_lem_970 h_exp_le_hyp_114).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumDef_336, sumDef_336, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, matrix_linear_eq_lem_9726 h, matrix_linear_eq_lem_9726 h', sub_self])

include IsCombinatoricsGraphLtPred14 h in
private theorem convex_measure_prop_lem_976 (m : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z m) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z (m + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z m ⊓ B) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z (m + 1) ⊓ B) := by
  have hs : matrix_linear_le_lem_32 c'.z (m + 1) ≤ matrix_linear_le_lem_32 c'.z m := matrix_linear_eq_lem_5722 c'.z (by omega)
  have := matrix_linear_le_lem_366 (U := matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z m) (X := matrix_linear_le_lem_32 c'.z (m + 1)) (Y := matrix_linear_le_lem_32 c'.z m ⊓ B)
    (matrix_linear_iff_lem_1138 fun w hw => matrix_linear_iff_lem_932.2 ⟨p w, h.1 (m + 1) w (matrix_linear_iff_lem_482.1 hw).1,
      matrix_linear_iff_lem_482.2 ⟨sub_mem (matrix_linear_iff_lem_482.1 hw).2
        (matrix_linear_le_lem_818 hs (h.1 (m + 1) w (matrix_linear_iff_lem_482.1 hw).1)), IsCombinatoricsGraphLtPred14 w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include IsCombinatoricsGraphLtPred14 h in
private theorem matrix_linear_le_lem_2424 : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) n N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) -
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) n (N + 1)) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
  let f : ℕ → ℝ := fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (N - i) ⊓ matrix_linear_le_lem_32 c'.z (N - i) ⊓ matrix_linear_le_lem_32 c.z (N + 1 - i)) -
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (N + 1 - i) ⊓ matrix_linear_le_lem_32 c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (matrix_linear_le_lem_32 c'.z _),
      inf_eq_right.2 (matrix_linear_eq_lem_5722 c.z (by omega : N - i ≤ N - i + 1))]
    linarith [convex_measure_prop_lem_976 IsCombinatoricsGraphLtPred14 h (N - i)]
  simp only [coreArithmeticDef_804, convex_measure_le_lem_648, sum_eq_lem_2432, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ ConvexMeasureNs826.matrixLinearDef_900 B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M)

include hg IsCombinatoricsGraphLtPred14 h in
private theorem matrix_linear_le_lem_1882 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (lead c (n + 1) N (coeffSumDef_2 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) g (n + 1) N)) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
  have hΓ : Antitone fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m := fun a b hab =>
    inf_le_inf (matrix_linear_eq_lem_5722 _ hab) (matrix_linear_eq_lem_5722 _ hab)
  have hS : coeffSumDef_2 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) g (n + 1) N ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) (n + 1) N :=
    (det_iff_lem_12 𝔟 _).trans (matrix_linear_le_lem_1770 fun _ => inf_le_left)
  have e := matrix_linear_eq_lem_13236 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) hg (n := n) (N := N)
    (by simp only [matrix_linear_eq_lem_12420 c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [matrix_linear_lt_lem_64 c.int h₁, matrix_linear_lt_lem_64 c'.int h₁', inf_top_eq])
  have := matrix_linear_le_lem_822 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1))
    (le_inf (matrix_linear_le_lem_844 hΓ (n + 1) N) (matrix_linear_le_lem_1770 (s' := matrix_linear_le_lem_32 c.z) fun _ => inf_le_left))
  have := matrix_linear_le_lem_2424 IsCombinatoricsGraphLtPred14 h (n := n + 1) (N := N)
  rw [matrix_linear_eq_lem_958 hS]
  simp only [coeffSumDef_2, inf_assoc] at e this ⊢
  linarith

include hg ker IsCombinatoricsGraphLtPred14 h h' in
private theorem matrix_linear_exists_lem_28 : ConvexMeasureNs2062.rel (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c') ≤ 2 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := matrix_linear_le_lem_1882 IsCombinatoricsGraphLtPred14 h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← matrix_linear_eq_lem_5562 𝔟 hg c] at hlg
  set E := coeffSumDef_2 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) g (2 * R + 1) R
  have hE : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) (2 * R + 1) R :=
    (det_iff_lem_12 𝔟 _).trans (matrix_linear_le_lem_1770 fun _ => inf_le_left)
  have h_exp_le_hyp_114 : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c'.z) (2 * R + 1) R :=
    (det_iff_lem_12 𝔟 _).trans (matrix_linear_le_lem_1770 fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ abs_le_lem_6 𝔟 g c := by
    rw [← matrix_linear_eq_lem_8474 (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact matrix_linear_iff_lem_1124 (inf_le_inf_left _ (matrix_linear_le_lem_1770 fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ abs_le_lem_6 𝔟 g c' := by
    rw [← matrix_linear_eq_lem_8474 (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact matrix_linear_iff_lem_1124 (inf_le_inf_left _ (matrix_linear_le_lem_1770 fun _ => inf_le_right))
  replace hG' := (matrix_linear_le_lem_210 ker h h' hE h_exp_le_hyp_114).trans (sup_le_sup_right hG' B)
  rw [matrix_linear_eq_of_matrix_lem_126, matrix_linear_eq_of_matrix_lem_126]
  have hY := ((swap c).mono_eq_lem_50 Unit hG').trans
    (matrix_linear_le_lem_1104 ker IsCombinatoricsGraphLtPred14 h.swap h'.swap le_sup_right)
  have h1 := matrix_linear_le_lem_822 ((swap c).convexMeasureDef_810 Unit (abs_le_lem_6 𝔟 g c)) ((swap c').mono_eq_lem_50 Unit
    (le_sup_left : abs_le_lem_6 𝔟 g c' ≤ abs_le_lem_6 𝔟 g c' ⊔ B))
  have h2 := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf ((swap c).mono_eq_lem_50 Unit hG) hY)
  have h3 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (abs_le_lem_6 𝔟 g c') B
  have h4 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 (abs_le_lem_6 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [ConvexMeasureNs20.convex_measure_eq_lem_7348] at h1 h2
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs20.convex_measure_eq_lem_7348]
  linarith

end Projection

theorem convex_measure_le_lem_3666 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c c' : ConvexMeasureNs20 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ConvexMeasureNs2062.convexMeasureDef_34 (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c') ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  obtain ⟨p, h_step_hyp_53576, ker, IsCombinatoricsGraphLtPred14⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.linearRecurrenceDef, p a = a) ∧
      (∀ w, w ∈ B.linearRecurrenceDef ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.linearRecurrenceDef := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => matrix_linear_iff_lem_936.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.linearRecurrenceDef, p w ∈ S'.linearRecurrenceDef := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := matrix_linear_iff_lem_72.1 hw
    rw [map_add, (ker b).1 (matrix_linear_iff_lem_482.1 hb).2, add_zero, h_step_hyp_53576 a (matrix_linear_iff_lem_482.1 ha).2]
    exact matrix_linear_le_lem_818 hS' ha
  have h1 := matrix_linear_exists_lem_28 ker IsCombinatoricsGraphLtPred14
    ⟨fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ inf_le_left,
      fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ inf_le_left⟩ hg 𝔟
  have h2 := matrix_linear_exists_lem_28 ker IsCombinatoricsGraphLtPred14
    ⟨fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ inf_le_left,
      fun m => key m _ (by simp [matrix_linear_le_lem_32]) _ inf_le_left⟩ hg 𝔟
  have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674 (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c')
  rw [ConvexMeasureNs2062.rel, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920] at h1 h2
  rw [inf_comm] at h2
  rw [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  linarith

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
