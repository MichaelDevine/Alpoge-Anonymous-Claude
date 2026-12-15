module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs2074

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {A B : M.Sub Unit}

structure WittSubspaceMainNs (A : M.Sub Unit) (c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Prop where
  polynomial_rings_prop_lem_2038 : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A
  val_fld_5950 : FilteredRingGrading.ConvexMeasureShiftNs2 c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace WittSubspaceMainNs
variable {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : WittSubspaceMainNs A c c')
include h
theorem symm : WittSubspaceMainNs A c' c := ⟨h.val_fld_5950, h.polynomial_rings_prop_lem_2038, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : WittSubspaceMainNs A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.polynomial_rings_prop_lem_2038.smul _, h.val_fld_5950.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [ConvexMeasureNs2026.ConvexMeasureNs20.smul, FilteredRingGrading.convex_measure_eq_lem_7182 hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : MatrixLinearNs1896 M} (h_eq_hyp_258 : 𝔟 ≤ MatrixLinearNs1896.const A)
include hg h_eq_hyp_258
private theorem matrix_linear_le_lem_514 (R j : ℕ) : 𝔟.abelianHeightsDef_4 g c.z R j ⊓ A = 𝔟.abelianHeightsDef_4 g c'.z R j ⊓ A := by
  have mvpoly_poly_ideal_eq_zero_lem_10 : 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ≤ sum_eq_of_has_deriv_lem fun _ => A := (MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h_eq_hyp_258 g _).trans_eq (MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 A hg _)
  have polynomial_rings_ne_zero_of_matrix_abs_lem : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ⊓ sum_eq_of_has_deriv_lem (fun i => z.step (a i)) =
      𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ⊓ sum_eq_of_has_deriv_lem fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← convex_measure_le_lem_648, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans mvpoly_poly_ideal_eq_zero_lem_10
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ⊓ X).map (artinGaloisDef_50 K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : arithmeticAction M.W (artinGaloisDef_50 K _ j) x = ∑ i, artinGaloisDef_50 K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [matrix_sum_iff_lem_12]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((matrix_linear_iff_lem_502 _ x).1 (mvpoly_poly_ideal_eq_zero_lem_10 hx.1) i)
  rw [MatrixLinearNs1896.abelianHeightsDef_4, MatrixLinearNs1896.abelianHeightsDef_4, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), polynomial_rings_ne_zero_of_matrix_abs_lem c.z, polynomial_rings_ne_zero_of_matrix_abs_lem c'.z]
  simp only [h.z]

private theorem matrix_linear_le_lem_2046 (hR : c.R = c'.R) : 𝔟.convexMeasureDef_436 g c ≤ 𝔟.convexMeasureDef_436 g c' := by
  have le : 𝔟.convexMeasureDef_436 g c ≤ A :=
    (MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c h_eq_hyp_258).trans_eq ((MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hg c A).trans (c.convex_measure_eq_lem_7164 h.polynomial_rings_prop_lem_2038))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.abelianHeightsDef_4 g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.matrix_linear_le_lem_514 hg h_eq_hyp_258, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem matrix_linear_eq_lem_3902 : 𝔟.convexMeasureDef_436 g c = 𝔟.convexMeasureDef_436 g c' := by
  let wide : ConvexMeasureNs2026.ConvexMeasureNs20 M → ℕ → ConvexMeasureNs2026.ConvexMeasureNs20 M := fun c n => ⟨c.z, c.z', c.R + n, c.matrix_linear_eq_lem_3368, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.convexMeasureDef_436 g (wide c n) = 𝔟.convexMeasureDef_436 g c := fun c n =>
    MatrixLinearNs1896.convex_measure_eq_lem_4138 hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : WittSubspaceMainNs A (wide c c'.R) (wide c' c.R) := ⟨h.polynomial_rings_prop_lem_2038, h.val_fld_5950, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.matrix_linear_le_lem_2046 hg h_eq_hyp_258 (add_comm _ _)) (H.symm.matrix_linear_le_lem_2046 hg h_eq_hyp_258 (add_comm _ _))
end WittSubspaceMainNs

private theorem lin_indep_det_exists_of_matrix_lem (s : OnePoint K) : (matrixDef_26 s).det ≠ 0 := by rw [det_ne_zero_lem_108]; exact one_ne_zero

variable [Infinite K] {Λ : ConvexMeasureNs412 K} (j : ℕ) (s : OnePoint K)

private theorem matrix_linear_exists_lem_594 (x : ConvexMeasureNs1758 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ConvexMeasureNs2062.convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, sum_ne_zero_of_abs_lem⟩ := x.2 ε hε
  have up : ∀ k, ∃ h_step_hyp_22880 h', ConvexMeasureNs1758.gen Λ (k + f) h_step_hyp_22880 h' = ConvexMeasureNs1758.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨h_step_hyp_22880, h', e⟩ := ih
      exact ⟨h_step_hyp_22880.pull Λ, _, by rw [add_right_comm, ConvexMeasureNs1758.inj_eq_lem_528 _ h', e]⟩
  obtain ⟨h_step_hyp_22880, h', e⟩ := up j
  exact ⟨f, h_step_hyp_22880, h', e ▸ (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ ε).2 sum_ne_zero_of_abs_lem⟩

private theorem core_arithmetic_eq_lem_2462 (A : M.Sub Unit) (f : ℕ) : ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A = ConvexMeasureNs1758.gen Λ f (.const A) (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1 :=
  ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 A _).symm

private theorem matrix_linear_le_lem_296 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) : ConvexMeasureNs1758.convexMeasureDef_596 j s c (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) = A := by
  rw [core_arithmetic_eq_lem_2462 A (j + 0), ConvexMeasureNs1758.convex_measure_eq_lem_2278, MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _)]
  exact (c.smul (Λ.q ^ 0)).convex_measure_eq_lem_7164 (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem WittSubspaceMainNs.convexMeasureDef_596 {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : WittSubspaceMainNs A c c') {y : ConvexMeasureNs1758 Λ M} (hy : y ≤ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) :
    ConvexMeasureNs1758.convexMeasureDef_596 j s c y = ConvexMeasureNs1758.convexMeasureDef_596 j s c' y := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _))
  obtain ⟨i, 𝔟, fin, sum_ne_zero_of_abs_lem⟩ := matrix_linear_exists_lem_594 j y (half_pos hε)
  have mvpoly_poly_val_iff_lem_2 : ConvexMeasureNs2062.convexMeasureDef_34 y (ConvexMeasureNs1758.gen Λ (j + i) _ (fin.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1)) ≤ ε / 2 := by
    rw [ConvexMeasureNs1758.convex_measure_eq_lem_492 _ fin (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1, ← core_arithmetic_eq_lem_2462, ← inf_eq_left.2 hy]
    exact (ConvexMeasureNs2062.mono_le_lem_122 _ _ _).trans sum_ne_zero_of_abs_lem
  have IsSumZmodLePred8 : ∀ c : ConvexMeasureNs2026.ConvexMeasureNs20 M, ConvexMeasureNs2062.convexMeasureDef_34 (ConvexMeasureNs1758.convexMeasureDef_596 j s c y)
      (ConvexMeasureNs1758.convexMeasureDef_596 j s c (ConvexMeasureNs1758.gen Λ (j + i) _ (fin.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1))) ≤ ε / 2 := fun c =>
    (ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (ConvexMeasureNs1758.convexMeasureDef_596 j s c).monotone (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c) _ _).trans mvpoly_poly_val_iff_lem_2
  have h₁ := IsSumZmodLePred8 c
  have h₂ := IsSumZmodLePred8 c'
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_2278] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).matrix_linear_eq_lem_3902 (lin_indep_det_exists_of_matrix_lem _) fun _ => inf_le_right] at h₁
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826] at h₂
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (ConvexMeasureNs1758.convexMeasureDef_596 j s c y) _ (ConvexMeasureNs1758.convexMeasureDef_596 j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem matrix_linear_eq_lem_10844 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hAB : A ⊓ B = ⊥) (hA : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) (hB : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' B)
    {x : ConvexMeasureNs1758 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    ConvexMeasureNs1758.convexMeasureDef_596 j s c x ⊓ A = ConvexMeasureNs1758.convexMeasureDef_596 j s c (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), CoreArithmeticExtendNs4.val_bot, add_zero]
  have sum : val x = val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) + val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((ConvexMeasureNs1758.tendsto_eq_lem_8 x (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A)).add (ConvexMeasureNs1758.tendsto_eq_lem_8 x (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B))).congr fun t => ?_)
    rw [← ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A → ConvexMeasureNs1758.convexMeasureDef_596 j s c (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ≤ A := fun hA =>
    ((ConvexMeasureNs1758.convexMeasureDef_596 j s c).monotone inf_le_right).trans_eq (matrix_linear_le_lem_296 j s hA)
  have split : ConvexMeasureNs1758.convexMeasureDef_596 j s c (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ⊔ ConvexMeasureNs1758.convexMeasureDef_596 j s c (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) = ConvexMeasureNs1758.convexMeasureDef_596 j s c x :=
    ConvexMeasureNs2062.convex_measure_le_lem_460
      (sup_le ((ConvexMeasureNs1758.convexMeasureDef_596 j s c).monotone inf_le_left) ((ConvexMeasureNs1758.convexMeasureDef_596 j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), ConvexMeasureNs1758.convex_measure_eq_lem_7026, ConvexMeasureNs1758.convex_measure_eq_lem_7026, ConvexMeasureNs1758.convex_measure_eq_lem_7026, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem matrix_linear_eq_lem_7860 {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t))
    (hc : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z') (hc' : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c'.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ abs_exists_lem_108 e m = c'.z.step t ⊓ abs_exists_lem_108 e m ∧
      c.z'.step t ⊓ abs_exists_lem_108 e m = c'.z'.step t ⊓ abs_exists_lem_108 e m) (t : ℝ) :
    (ξ.convexMeasureDef_436 j s c).step t ⊓ abs_exists_lem_108 e m = (ξ.convexMeasureDef_436 j s c').step t ⊓ abs_exists_lem_108 e m := by
  have k := c.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 hc.1 hc.2
  have k' := c'.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 hc'.1 hc'.2
  have H : WittSubspaceMainNs (abs_exists_lem_108 e m) c c' :=
    ⟨matrix_linear_prop_lem_1376 c.matrix_linear_eq_lem_3368 k.1 k.2 m, matrix_linear_prop_lem_1376 c'.matrix_linear_eq_lem_3368 k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ abs_exists_lem_108 e m) ⊔ ((ξ.step t).1 u ⊓ IsCombinatoricsGraphLtPred14 e m) := fun u =>
    abs_eq_lem_824 (hξ u t) m
  exact (matrix_linear_eq_lem_10844 j s (matrix_linear_eq_lem_10406 e m) H.polynomial_rings_prop_lem_2038 (matrix_linear_prop_lem_418 c.matrix_linear_eq_lem_3368 k.1 k.2 m) split).trans
    ((H.convexMeasureDef_596 j s inf_le_right).trans
      (matrix_linear_eq_lem_10844 j s (matrix_linear_eq_lem_10406 e m) H.val_fld_5950 (matrix_linear_prop_lem_418 c'.matrix_linear_eq_lem_3368 k'.1 k'.2 m) split).symm)

theorem matrix_linear_eq_lem_4110 {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} {cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M} {k : ℤ → ℤ} (hc : ConvexMeasureNs876 e c cs)
    (hc' : ConvexMeasureNs876 e c' fun m => convexMeasureDef_248 (cs m) (k m)) (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t))
    (hk : ∀ m, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z') : ξ.convexMeasureDef_436 j s c' = ξ.convexMeasureDef_436 j s c := by
  refine FilteredRingGrading.ext (funext fun t => matrix_linear_eq_lem_5002 (ξ.convex_measure_prop_lem_1604 j s c' e.matrix_linear_eq_lem_3368 hξ hc'.polynomial_rings_prop_lem_2038.1 hc'.polynomial_rings_prop_lem_2038.2 t)
    (ξ.convex_measure_prop_lem_1604 j s c e.matrix_linear_eq_lem_3368 hξ hc.polynomial_rings_prop_lem_2038.1 hc.polynomial_rings_prop_lem_2038.2 t) fun m _ => ?_)
  rw [matrix_linear_eq_lem_7860 j s ξ hξ hc'.polynomial_rings_prop_lem_2038 (convex_measure_prop_lem_34 (hk m) _) (hc'.eq m),
    matrix_linear_eq_lem_7860 j s ξ hξ hc.polynomial_rings_prop_lem_2038 (hk m) (hc.eq m), ξ.convex_measure_eq_lem_4138 j s (cs m) _ (k m) rfl rfl]

end PlacedTensorLiouville.MatrixLinearNs370
