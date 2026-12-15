module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearIffPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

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

theorem CombinatoricsGraphNs26.swap {p : M.W →ₗ[K] M.W} {c c' : ConvexMeasureNs20 M} (h : CombinatoricsGraphNs26 p c c') : CombinatoricsGraphNs26 p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.linearRecurrenceDef ↔ p w = 0) (IsCombinatoricsGraphLtPred14 : ∀ w, w - p w ∈ B.linearRecurrenceDef)
  {c c' : ConvexMeasureNs20 M} (h : CombinatoricsGraphNs26 p c c') (h' : CombinatoricsGraphNs26 p c' c')

include ker h' in
private theorem matrix_linear_eq_lem_7948 : c'.convexMeasureDef_810 Unit B = B := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (c'.convex_measure_eq_lem_7348 _ B).ge
  rw [matrix_linear_prop_lem_1554]
  refine iSup_le fun m => matrix_linear_iff_lem_1138 fun w hw => (ker w).2 (core_arithmetic_eq_zero_lem_170 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := matrix_linear_iff_lem_932.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker IsCombinatoricsGraphLtPred14 h h' in
private theorem matrix_linear_le_lem_1104 {V : M.Sub Unit} (hV : B ≤ V) : c.convexMeasureDef_810 Unit V ≤ c'.convexMeasureDef_810 Unit V := by
  rw [matrix_linear_prop_lem_1554 c]
  refine iSup_le fun m => matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨v, core_arithmetic_eq_lem_15176, ht⟩ := matrix_linear_iff_lem_932.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (matrix_linear_le_lem_818 ((matrix_linear_eq_lem_7948 ker h').ge.trans (c'.mono_eq_lem_50 _ hV)) (IsCombinatoricsGraphLtPred14 w)) ?_
  rw [matrix_linear_prop_lem_1554]
  refine matrix_linear_le_lem_818 (le_iSup (fun m => ((V ⊓ matrix_linear_le_lem_32 c'.z m) ⊔ matrix_linear_le_lem_32 c'.z (m + 1)) ⊓ matrix_linear_le_lem_32 c'.z' (-m)) m) (matrix_linear_iff_lem_482.2
    ⟨matrix_linear_iff_lem_932.2 ⟨p v, matrix_linear_iff_lem_482.2 ⟨?_, h.1 _ v core_arithmetic_eq_lem_15176.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ core_arithmetic_eq_lem_15176.1 (matrix_linear_le_lem_818 hV (IsCombinatoricsGraphLtPred14 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem matrix_linear_le_lem_210 {E : M.Sub (Fin n)} (hE : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n N) (h_exp_le_hyp_114 : E ≤ coreArithmeticDef_804 (matrix_linear_le_lem_32 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := matrix_linear_iff_lem_1138 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (matrix_linear_iff_lem_970 hE).1 hw
  refine matrix_linear_iff_lem_932.2 ⟨_, (matrix_linear_iff_lem_970 h_exp_le_hyp_114).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumDef_336, sumDef_336, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (core_arithmetic_eq_zero_lem_170 (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (abs_mem_lem_306 (matrix_linear_mem_lem_464.1 (h_exp_le_hyp_114 hx) i)))
      (h.1 _ _ (abs_mem_lem_306 (matrix_linear_mem_lem_464.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (matrix_linear_ne_lem_130 c _ _)) (h'.2 _ _ (matrix_linear_ne_lem_130 c' _ _))

include IsCombinatoricsGraphLtPred14 h in
private theorem convex_measure_prop_lem_976 (m : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z m) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z (m + 1)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z m ⊓ B) - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z (m + 1) ⊓ B) := by
  have anti : matrix_linear_le_lem_32 c'.z (m + 1) ≤ matrix_linear_le_lem_32 c'.z m := matrix_linear_eq_lem_5722 _ (by omega)
  have h₁ : matrix_linear_le_lem_32 c.z (m + 1) ⊓ matrix_linear_le_lem_32 c'.z m ≤ matrix_linear_le_lem_32 c.z (m + 1) ⊓ (matrix_linear_le_lem_32 c'.z (m + 1) ⊔ matrix_linear_le_lem_32 c'.z m ⊓ B) :=
    le_inf inf_le_left (matrix_linear_iff_lem_1138 fun w hw => matrix_linear_iff_lem_932.2 ⟨p w, h.1 _ w hw.1,
      matrix_linear_iff_lem_482.2 ⟨Submodule.sub_mem _ hw.2 (matrix_linear_le_lem_818 anti (h.1 _ w hw.1)), IsCombinatoricsGraphLtPred14 w⟩⟩)
  have h₂ := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (L := M.Sub Unit) (matrix_linear_le_lem_32 c.z (m + 1))
    (le_sup_left : matrix_linear_le_lem_32 c'.z (m + 1) ≤ matrix_linear_le_lem_32 c'.z (m + 1) ⊔ matrix_linear_le_lem_32 c'.z m ⊓ B)
  have h₃ := ConvexMeasureNs826.convex_measure_eq_lem_6674 (matrix_linear_le_lem_32 c'.z (m + 1)) (matrix_linear_le_lem_32 c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920] at h₂
  linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 h₁]

include IsCombinatoricsGraphLtPred14 h in
private theorem matrix_linear_le_lem_2424 : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) n N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) n (N + 1)) -
    ConvexMeasureNs826.matrixLinearDef_900 (coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) n (N + 1)) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
  let F : ℕ → ℝ := fun i => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (matrix_linear_le_lem_32 c'.z (N + 1 - i) ⊓ B)
  have matrix_linear_mem_lem_122 : ∑ i : Fin n, (F (i + 1) - F i) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [ConvexMeasureNs826.matrix_le_lem_220 (M := M) (matrix_linear_le_lem_32 c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      ConvexMeasureNs826.core_arithmetic_le_lem_1328 (inf_le_right : matrix_linear_le_lem_32 c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ matrix_linear_mem_lem_122
  rw [coreArithmeticDef_804, coreArithmeticDef_804, coreArithmeticDef_804, convex_measure_le_lem_648, sum_eq_lem_2432, sum_eq_lem_2432, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : matrix_linear_le_lem_32 c.z (N - i + 1) ≤ matrix_linear_le_lem_32 c.z (N - i) := matrix_linear_eq_lem_5722 _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact convex_measure_prop_lem_976 IsCombinatoricsGraphLtPred14 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M)

include hg IsCombinatoricsGraphLtPred14 h in
private theorem matrix_linear_le_lem_1882 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (lead c (n + 1) N (coeffSumDef_2 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) g (n + 1) N)) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
  have full := matrix_linear_eq_lem_13236 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) hg (N := N) (n := n)
    (by rw [matrix_linear_eq_lem_12420 c.int (by omega), bot_inf_eq]) (by rw [matrix_linear_lt_lem_64 c.int h₁, matrix_linear_lt_lem_64 c'.int h₁', inf_idem])
  have le : coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) (n + 1) (N + 1) ≤
      coreArithmeticDef_804 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) (n + 1) N ⊓ coreArithmeticDef_804 (matrix_linear_le_lem_32 c.z) (n + 1) (N + 1) :=
    le_inf (matrix_linear_le_lem_844 ((matrix_linear_eq_lem_5722 _).inf (matrix_linear_eq_lem_5722 _)) _ _) (matrix_linear_le_lem_1770 fun _ => inf_le_left)
  have IsSumZmodLePred8 := ConvexMeasureNs2062.core_arithmetic_le_lem_1416 (L := M.Sub (Fin (n + 1))) (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (n + 1)) le
  rw [matrix_linear_eq_lem_958 ((det_iff_lem_12 _ _).trans (matrix_linear_le_lem_1770 fun _ => inf_le_left)), coeffSumDef_2, inf_assoc]
  simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, coeffSumDef_2] at IsSumZmodLePred8 full
  linarith [matrix_linear_le_lem_2424 (n := n + 1) (N := N) IsCombinatoricsGraphLtPred14 h]

include hg ker IsCombinatoricsGraphLtPred14 h h' in
private theorem matrix_linear_exists_lem_28 : ConvexMeasureNs2062.rel (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c') ≤ 2 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := coeffSumDef_2 𝔟 (fun m => matrix_linear_le_lem_32 c.z m ⊓ matrix_linear_le_lem_32 c'.z m) g (n + 1) N
  have hE : E ≤ coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c.z) g (n + 1) N := inf_le_inf_left _ (matrix_linear_le_lem_1770 fun _ => inf_le_left)
  have h_exp_le_hyp_114 : E ≤ coeffSumDef_2 𝔟 (matrix_linear_le_lem_32 c'.z) g (n + 1) N := inf_le_inf_left _ (matrix_linear_le_lem_1770 fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ abs_le_lem_6 𝔟 g c := (matrix_linear_iff_lem_1124 hE).trans (matrix_linear_eq_lem_8474 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ abs_le_lem_6 𝔟 g c' ⊔ B :=
    (matrix_linear_le_lem_210 ker h h' (hE.trans (det_iff_lem_12 _ _)) (h_exp_le_hyp_114.trans (det_iff_lem_12 _ _))).trans
      (sup_le_sup_right ((matrix_linear_iff_lem_1124 h_exp_le_hyp_114).trans (matrix_linear_eq_lem_8474 𝔟 hg h₀' (by omega)).le) _)
  have first : ConvexMeasureNs2062.rel (𝔟.convexMeasureDef_436 g c) ((swap c).convexMeasureDef_810 Unit (lead c (n + 1) N E)) ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
    rw [ConvexMeasureNs2062.rel, matrix_linear_eq_of_matrix_lem_126, inf_eq_right.2 ((swap c).mono_eq_lem_50 _ hS), ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs826.convex_measure_eq_lem_1920,
      ConvexMeasureNs20.convex_measure_eq_lem_7348, ConvexMeasureNs20.convex_measure_eq_lem_7348, matrix_linear_eq_lem_5562 𝔟 hg]
    exact matrix_linear_le_lem_1882 IsCombinatoricsGraphLtPred14 h hg 𝔟 h₀ h₁ h₁'
  have second : ConvexMeasureNs2062.rel ((swap c).convexMeasureDef_810 Unit (lead c (n + 1) N E)) (𝔟.convexMeasureDef_436 g c') ≤ ConvexMeasureNs826.matrixLinearDef_900 B := by
    refine (ConvexMeasureNs2062.convex_measure_le_lem_2076 (((swap c).mono_eq_lem_50 _ hS').trans
      (matrix_linear_le_lem_1104 ker IsCombinatoricsGraphLtPred14 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [ConvexMeasureNs2062.rel, matrix_linear_eq_of_matrix_lem_126, inf_eq_right.2 ((swap c').mono_eq_lem_50 _ le_sup_left), ConvexMeasureNs826.convex_measure_eq_lem_1920,
      ConvexMeasureNs826.convex_measure_eq_lem_1920, ConvexMeasureNs20.convex_measure_eq_lem_7348, ConvexMeasureNs20.convex_measure_eq_lem_7348]
    linarith [ConvexMeasureNs826.convex_measure_eq_lem_6674 (abs_le_lem_6 𝔟 g c') B, ConvexMeasureNs826.matrix_le_lem_220 (M := M) (abs_le_lem_6 𝔟 g c' ⊓ B)]
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_2974 (𝔟.convexMeasureDef_436 g c) ((swap c).convexMeasureDef_810 Unit (lead c (n + 1) N E)) (𝔟.convexMeasureDef_436 g c')]
end Projection

theorem convex_measure_le_lem_3666 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c c' : ConvexMeasureNs20 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    ConvexMeasureNs2062.convexMeasureDef_34 (𝔟.convexMeasureDef_436 g c) (𝔟.convexMeasureDef_436 g c') ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  have compl : IsCompl A.linearRecurrenceDef B.linearRecurrenceDef :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => matrix_iff_lem_126.1 (matrix_linear_le_lem_818 hAB.inf_eq_bot.le (matrix_linear_iff_lem_482.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (matrix_linear_iff_lem_72.1 (matrix_linear_le_lem_818 hAB.sup_eq_top.ge trivial))⟩
  let p := A.linearRecurrenceDef.projection B.linearRecurrenceDef compl
  have ker : ∀ w, w ∈ B.linearRecurrenceDef ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have IsCombinatoricsGraphLtPred14 : ∀ w, w - p w ∈ B.linearRecurrenceDef := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.linearRecurrenceDef, p w ∈ S'.linearRecurrenceDef := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := matrix_linear_iff_lem_72.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (matrix_linear_le_lem_818 e.le ha).1
  have h₁ : CombinatoricsGraphNs26 p c c' :=
    ⟨fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) (he m).1, fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) (he m).2⟩
  have h₂ : CombinatoricsGraphNs26 p c' c :=
    ⟨fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) (he m).1.symm, fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) (he m).2.symm⟩
  have h₃ : CombinatoricsGraphNs26 p c c := ⟨fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) rfl, fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) rfl⟩
  have h₄ : CombinatoricsGraphNs26 p c' c' := ⟨fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) rfl, fun m => carry (hs m _ (by simp [matrix_linear_le_lem_32])) rfl⟩
  rw [ConvexMeasureNs2062.convex_measure_le_lem_906]
  linarith [matrix_linear_exists_lem_28 ker IsCombinatoricsGraphLtPred14 h₁ h₄ hg 𝔟, matrix_linear_exists_lem_28 ker IsCombinatoricsGraphLtPred14 h₂ h₃ hg 𝔟]

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
