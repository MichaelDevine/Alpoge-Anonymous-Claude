module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs2074Part2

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
theorem symm : WittSubspaceMainNs A c' c := ⟨h.val_fld_5950, h.polynomial_rings_prop_lem_2038, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : WittSubspaceMainNs A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.polynomial_rings_prop_lem_2038.smul _, h.val_fld_5950.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [ConvexMeasureNs2026.ConvexMeasureNs20.smul, FilteredRingGrading.convex_measure_eq_lem_7182 hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : MatrixLinearNs1896 M} (h_eq_hyp_258 : 𝔟 ≤ .const A)
include hg h_eq_hyp_258
private theorem matrix_linear_le_lem_514 {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.abelianHeightsDef_4 g c.z R j ⊓ A = 𝔟.abelianHeightsDef_4 g c'.z R j ⊓ A := by
  have h_eq_hyp_5496 : 𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ≤ sum_eq_of_has_deriv_lem fun _ => A :=
    (MatrixLinearNs1896.matrix_det_tendsto_ne_zero_lem h_eq_hyp_258 g _).trans (MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1) ⊓ sum_eq_of_has_deriv_lem Z).map (artinGaloisDef_50 K (2 * R + 1) j) ≤ A := fun Z => by
    refine CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 (inf_le_left.trans (h_eq_hyp_5496.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [artinGaloisDef_50]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold MatrixLinearNs1896.abelianHeightsDef_4; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 h_eq_hyp_5496, inf_assoc, inf_assoc, convex_measure_le_lem_648, convex_measure_le_lem_648]
  simp only [inf_comm A, h.z]

private theorem matrix_linear_le_lem_2046 (hR : c.R = c'.R) : 𝔟.convexMeasureDef_436 g c ≤ 𝔟.convexMeasureDef_436 g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((MatrixLinearNs1896.matrix_linear_le_of_matrix_lem_82 c h_eq_hyp_258).trans_eq
    ((MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 hg c A).trans (c.convex_measure_eq_lem_7164 h.polynomial_rings_prop_lem_2038)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.matrix_linear_le_lem_514 hg h_eq_hyp_258 (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem matrix_linear_eq_lem_3902 : 𝔟.convexMeasureDef_436 g c = 𝔟.convexMeasureDef_436 g c' := by
  let c₁ : ConvexMeasureNs2026.ConvexMeasureNs20 M := ⟨c.z, c.z', max c.R c'.R, c.matrix_linear_eq_lem_3368, c.int.mono (le_max_left _ _)⟩
  let c₂ : ConvexMeasureNs2026.ConvexMeasureNs20 M := ⟨c'.z, c'.z', max c.R c'.R, c'.matrix_linear_eq_lem_3368, c'.int.mono (le_max_right _ _)⟩
  have h₁ : WittSubspaceMainNs A c₁ c₂ := ⟨h.polynomial_rings_prop_lem_2038, h.val_fld_5950, h.z, h.z'⟩
  rw [← MatrixLinearNs1896.convex_measure_eq_lem_4138 hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← MatrixLinearNs1896.convex_measure_eq_lem_4138 hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.matrix_linear_le_lem_2046 hg h_eq_hyp_258 rfl) (h₁.symm.matrix_linear_le_lem_2046 hg h_eq_hyp_258 rfl)

end WittSubspaceMainNs

private theorem lin_indep_det_exists_of_matrix_lem (s : OnePoint K) : (matrixDef_26 s).det ≠ 0 := by simp [det_ne_zero_lem_108]

variable [Infinite K] {Λ : ConvexMeasureNs412 K} (j : ℕ) (s : OnePoint K)

private theorem matrix_linear_exists_lem_594 (x : ConvexMeasureNs1758 Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, ConvexMeasureNs2062.convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h_eq_hyp_258, sum_ne_zero_of_abs_lem⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, ConvexMeasureNs1758.gen Λ (f + n) 𝔞 ha = ConvexMeasureNs1758.gen Λ f 𝔟 h_eq_hyp_258 := fun n =>
    n.rec ⟨𝔟, h_eq_hyp_258, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (ConvexMeasureNs1758.inj_eq_lem_528 (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (ConvexMeasureNs1758.convex_measure_iff_lem_326 _ _ _).2 sum_ne_zero_of_abs_lem⟩

private theorem core_arithmetic_eq_lem_2462 (A : M.Sub Unit) (f : ℕ) : ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A = ConvexMeasureNs1758.gen Λ f (.const A)
    (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1 := ConvexMeasureNs1758.ext fun _ => (MatrixLinearNs1896.convex_measure_eq_lem_1444 A _).symm

private theorem matrix_linear_le_lem_296 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A) :
    ConvexMeasureNs1758.convexMeasureDef_596 j s c (ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) = A := by
  rw [core_arithmetic_eq_lem_2462 A j]
  exact (ConvexMeasureNs1758.convex_measure_eq_lem_2278 j s c 0 _ _).trans
    ((MatrixLinearNs1896.matrix_linear_eq_of_det_lem_38 (lin_indep_det_exists_of_matrix_lem _) _ A).trans ((c.smul _).convex_measure_eq_lem_7164 (h.smul _)))

theorem WittSubspaceMainNs.convexMeasureDef_596 {c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : WittSubspaceMainNs A c c') {y : ConvexMeasureNs1758 Λ M} (hy : y ≤ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) :
    ConvexMeasureNs1758.convexMeasureDef_596 j s c y = ConvexMeasureNs1758.convexMeasureDef_596 j s c' y := by
  refine ConvexMeasureNs2062.convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (ConvexMeasureNs2062.convex_measure_le_lem_3026 ..))
  obtain ⟨i, 𝔟, h_eq_hyp_258, sum_ne_zero_of_abs_lem⟩ := matrix_linear_exists_lem_594 j y (half_pos hε)
  obtain ⟨G, h_step_hyp_26470⟩ : ∃ G, G = ConvexMeasureNs1758.gen Λ (j + i) _ (h_eq_hyp_258.convex_measure_prop_lem_8 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1) := ⟨_, rfl⟩
  have hG : ConvexMeasureNs2062.convexMeasureDef_34 y G ≤ ε / 2 := by
    rw [h_step_hyp_26470, ConvexMeasureNs1758.convex_measure_eq_lem_492 _ h_eq_hyp_258 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 A).1, ← core_arithmetic_eq_lem_2462, ← inf_eq_left.2 hy]
    exact (ConvexMeasureNs2062.mono_le_lem_122 _ _ _).trans sum_ne_zero_of_abs_lem
  have d₁ := ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (ConvexMeasureNs1758.convexMeasureDef_596 j s c).mono (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c) y G
  rw [show ConvexMeasureNs1758.convexMeasureDef_596 j s c G = ConvexMeasureNs1758.convexMeasureDef_596 j s c' G by
    rw [h_step_hyp_26470, ConvexMeasureNs1758.convex_measure_eq_lem_2278, ConvexMeasureNs1758.convex_measure_eq_lem_2278]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).matrix_linear_eq_lem_3902 (lin_indep_det_exists_of_matrix_lem _)
      (MatrixLinearNs1896.convex_measure_iff_lem.2 fun _ => inf_le_right)] at d₁
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (ConvexMeasureNs1758.convexMeasureDef_596 j s c y) (ConvexMeasureNs1758.convexMeasureDef_596 j s c' G) (ConvexMeasureNs1758.convexMeasureDef_596 j s c' y),
    ConvexMeasureNs2062.convex_measure_le_lem_2826 y G, ConvexMeasureNs2062.core_arithmetic_le_of_matrix_lem_52 (ConvexMeasureNs1758.convexMeasureDef_596 j s c').mono (ConvexMeasureNs1758.convex_measure_eq_lem_7026 j s c') G y]

theorem matrix_linear_eq_lem_10844 {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hAB : A ⊓ B = ⊥) (hA : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' A)
    (hB : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' B) {x : ConvexMeasureNs1758 Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    ConvexMeasureNs1758.convexMeasureDef_596 j s c x ⊓ A = ConvexMeasureNs1758.convexMeasureDef_596 j s c (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := ConvexMeasureNs1758.convexMeasureDef_596 (Λ := Λ) j s c
  have polynomial_rings_le_lem_956 : F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ≤ A := (F.mono inf_le_right).trans (matrix_linear_le_lem_296 j s hA).le
  have h_step_hyp_29774 : F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) ≤ B := (F.mono inf_le_right).trans (matrix_linear_le_lem_296 j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), CoreArithmeticExtendNs4.val_bot, add_zero] at this
  have zmodDef_48 : val x = val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) + val (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((ConvexMeasureNs1758.tendsto_eq_lem_8 x _).add (ConvexMeasureNs1758.tendsto_eq_lem_8 x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, ConvexMeasureNs1758.core_arithmetic_eq_lem_11058]
  have hsup : F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ A) ⊔ F (x ⊓ ConvexMeasureNs1758.IsAbelianHeightsLePred24 Λ B) = F x := by
    refine ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split polynomial_rings_le_lem_956 h_step_hyp_29774, ConvexMeasureNs1758.convex_measure_eq_lem_7026, ConvexMeasureNs1758.convex_measure_eq_lem_7026, ConvexMeasureNs1758.convex_measure_eq_lem_7026, zmodDef_48]
  rw [← hsup, sup_inf_assoc_of_le _ polynomial_rings_le_lem_956,
    le_bot_iff.1 ((inf_le_inf_right A h_step_hyp_29774).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem matrix_linear_eq_lem_7860 {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t))
    (hc : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z')
    (hc' : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c'.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ abs_exists_lem_108 e m = c'.z.step t ⊓ abs_exists_lem_108 e m ∧
      c.z'.step t ⊓ abs_exists_lem_108 e m = c'.z'.step t ⊓ abs_exists_lem_108 e m) (t : ℝ) :
    (ξ.convexMeasureDef_436 j s c).step t ⊓ abs_exists_lem_108 e m = (ξ.convexMeasureDef_436 j s c').step t ⊓ abs_exists_lem_108 e m := by
  have matrix_linear_eq_lem_2540 := c.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 hc.1 hc.2
  have h_le_hyp_3968 := c'.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1792 e.matrix_linear_eq_lem_3368 hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ abs_exists_lem_108 e m) ⊔ ((ξ.step t).1 u ⊓ IsCombinatoricsGraphLtPred14 e m) :=
    fun u => abs_eq_lem_824 (hξ u t) m
  have complex_analytic_eq_lem_432 : WittSubspaceMainNs (abs_exists_lem_108 e m) c c' := ⟨matrix_linear_prop_lem_1376 c.matrix_linear_eq_lem_3368 matrix_linear_eq_lem_2540.1 matrix_linear_eq_lem_2540.2 m,
    matrix_linear_prop_lem_1376 c'.matrix_linear_eq_lem_3368 h_le_hyp_3968.1 h_le_hyp_3968.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show ConvexMeasureNs1758.convexMeasureDef_596 j s c (ξ.step t) ⊓ _ = ConvexMeasureNs1758.convexMeasureDef_596 j s c' (ξ.step t) ⊓ _
  rw [matrix_linear_eq_lem_10844 j s (matrix_linear_eq_lem_10406 e m) complex_analytic_eq_lem_432.polynomial_rings_prop_lem_2038 (matrix_linear_prop_lem_418 c.matrix_linear_eq_lem_3368 matrix_linear_eq_lem_2540.1 matrix_linear_eq_lem_2540.2 m) hx,
    matrix_linear_eq_lem_10844 j s (matrix_linear_eq_lem_10406 e m) complex_analytic_eq_lem_432.val_fld_5950 (matrix_linear_prop_lem_418 c'.matrix_linear_eq_lem_3368 h_le_hyp_3968.1 h_le_hyp_3968.2 m) hx]
  exact complex_analytic_eq_lem_432.convexMeasureDef_596 j s inf_le_right

theorem matrix_linear_eq_lem_4110 {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} {cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M} {k : ℤ → ℤ}
    (hc : ConvexMeasureNs876 e c cs) (hc' : ConvexMeasureNs876 e c' fun m => convexMeasureDef_248 (cs m) (k m)) (ξ : ConvexMeasureNs1422 Λ M)
    (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t)) (hk : ∀ m, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z ∧
      FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (cs m).z') : ξ.convexMeasureDef_436 j s c' = ξ.convexMeasureDef_436 j s c := by
  refine FilteredRingGrading.ext (funext fun t => matrix_linear_eq_lem_5002
    (ConvexMeasureNs1422.convex_measure_prop_lem_1604 ξ j s c' e.matrix_linear_eq_lem_3368 hξ hc'.polynomial_rings_prop_lem_2038.1 hc'.polynomial_rings_prop_lem_2038.2 t)
    (ConvexMeasureNs1422.convex_measure_prop_lem_1604 ξ j s c e.matrix_linear_eq_lem_3368 hξ hc.polynomial_rings_prop_lem_2038.1 hc.polynomial_rings_prop_lem_2038.2 t) fun m _ => ?_)
  rw [matrix_linear_eq_lem_7860 j s ξ hξ hc'.polynomial_rings_prop_lem_2038 (convex_measure_prop_lem_34 hc.polynomial_rings_prop_lem_2038 (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    ConvexMeasureNs1422.convex_measure_eq_lem_4138 ξ j s c (convexMeasureDef_248 c (k m)) (k m) rfl rfl]

end PlacedTensorLiouville.MatrixLinearNs370
