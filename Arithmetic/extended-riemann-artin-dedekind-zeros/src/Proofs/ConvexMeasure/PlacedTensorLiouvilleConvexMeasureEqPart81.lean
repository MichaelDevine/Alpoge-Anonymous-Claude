module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart87
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleHomConvexMeasureEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

theorem convex_measure_eq_lem_4962 {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (f : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.hom φ hφ (ConvexMeasureNs1758.gen Λ f 𝔟 h) = ConvexMeasureNs1758.gen Λ f (𝔟.hom φ) ((𝔟.convex_measure_iff_lem_358 φ hφ).2.1.2 h) :=
  ConvexMeasureNs1758.ext fun _ => (𝔟.matrix_eq_lem_2718 φ hφ _).symm

section h_step_hyp_48266
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem convex_measure_eq_lem_1356 (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.matrix_linear_exists_of_poly_lem f (γ • s) = γ' • Λ.matrix_linear_exists_of_poly_lem f s := by
  refine ⟨Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ, fun s => ?_⟩
  have e := OnePoint.map_smul ((Λ.φ.symm : K →+* K) ^ f) γ s
  simp only [RingHom.coe_pow, RingEquiv.coe_toRingHom] at e
  exact e

theorem convex_measure_eq_lem_2106 {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.matrix_linear_exists_of_poly_lem f (γ • s) = γ' • Λ.matrix_linear_exists_of_poly_lem f s) (𝔟 : MatrixLinearNs1896 M)
    (h : 𝔟.ConvexMeasureNs128) : ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (ConvexMeasureNs1758.gen Λ f 𝔟 h) = ConvexMeasureNs1758.gen Λ f (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ') ((𝔟.convex_measure_iff_lem_18 γ').2.1.2 h) := by
  refine ConvexMeasureNs1758.ext fun t => ?_
  show 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f (γ • t))) = (𝔟.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ').convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem f t))
  obtain ⟨a, ha, e⟩ := convex_measure_eq_lem_1706 γ' (Λ.matrix_linear_exists_of_poly_lem f t)
  rw [hγ, MatrixLinearNs1896.convex_measure_eq_lem_1338, e, MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ ha]
end h_step_hyp_48266

omit [Infinite K] in
theorem tendsto_prime_ne_zero_lem (i : ℕ) : Λ.q ^ i ≠ 0 := pow_ne_zero i Λ.q_pos.ne'

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c c' : ConvexMeasureNs20 M} {F F' : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

theorem polynomial_rings_prop_lem_2038 (x : ConvexMeasureNs1758 Λ M) : FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (F x) := by
  refine c.matrix_linear_eq_lem_3368.abs_subset_lem_22.2.2.2.2 (show F x ∈ ConvexMeasureNs2062.core_arithmetic_eq_lem_154 _ from fun ε hε => ?_)
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, hy⟩ := convex_measure_mem_lem_114 j x ε hε
  refine ⟨_, ?_, (hF.cont_le_lem_22 _ _).trans_lt hy⟩
  have hk := MatrixLinearNs1896.convex_measure_eq_zero_lem_156 (g := matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (lin_indep_det_exists_of_matrix_lem _) 𝔟 (c.smul (Λ.q ^ i))
  rw [matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238] at hk
  unfold FilteredRingGrading.ConvexMeasureShiftNs2 at hk
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add] at hk
  show FilteredRingGrading.ConvexMeasureShiftNs2 c.z c.z' (F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h))
  rw [hF.gen]
  exact (mul_eq_zero.1 hk).resolve_left (by exact_mod_cast tendsto_prime_ne_zero_lem i)

theorem mvpoly_poly_eq_lem_20 (hz : c.z = 0) (x : ConvexMeasureNs1758 Λ M) : F x = x.1 s :=
  convex_measure_eq_of_mono_lem_12 j F.monotone (fun _ _ h => h s) hF.val (fun y => ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s y) (fun i 𝔟 h => by
    rw [hF.gen]
    show 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (c.smul (Λ.q ^ i)) = 𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 (Λ.matrix_linear_exists_of_poly_lem (j + i) s))
    rw [MatrixLinearNs1896.convex_measure_eq_lem_6418 (lin_indep_det_exists_of_matrix_lem _) _ _ (by rw [matrix_linear_eq_lem_13718, hz, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2])]
    rcases matrix_linear_iff_lem_802 (Λ.matrix_linear_exists_of_poly_lem (j + i) s) with e | e
    · rw [e]
    · rw [e, ← neg_one_smul K (IsConvexMeasureExistsPred2 _), MatrixLinearNs1896.convex_measure_le_lem_1786 _ _ (neg_ne_zero.2 one_ne_zero)]) x

theorem computable_eq_lem_30 : ConvexMeasureNs1700 (j + 1) s (c.smul Λ.q) F where
  val := hF.val
  gen i 𝔟 h := by
    rw [show j + 1 + i = j + (i + 1) by omega, hF.gen (i + 1)]
    exact (convex_measure_eq_lem_2452 𝔟 (by rw [convex_measure_eq_lem_6022, pow_succ]) (by rw [convex_measure_eq_lem_1818, pow_succ])).symm

theorem congr (m : ℤ) (hz : c'.z = c.z.convex_measure_eq_lem_126 m) (hz' : c'.z' = c.z'.convex_measure_eq_lem_126 (-m)) : ConvexMeasureNs1700 j s c' F where
  val := hF.val
  gen i 𝔟 h := by
    rw [hF.gen]
    refine (MatrixLinearNs1896.convex_measure_eq_lem_4138 (g := matrixDef_26 (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (lin_indep_det_exists_of_matrix_lem _) 𝔟 (c.smul (Λ.q ^ i)) (lin_indep_det_exists_of_matrix_lem _)
      (a := 1) (one_smul K _).symm (c'.smul (Λ.q ^ i)) ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
    · rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, hz, convex_measure_eq_lem_212 (tendsto_prime_ne_zero_lem i)]; congr 1; push_cast; ring
    · rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, hz', convex_measure_eq_lem_212 (tendsto_prime_ne_zero_lem i)]; congr 1; push_cast; ring

theorem convex_measure_mem_lem_14 (hF' : ConvexMeasureNs1700 j s c F') (x : ConvexMeasureNs1758 Λ M) : F x = F' x :=
  convex_measure_eq_of_mono_lem_12 j F.monotone F'.monotone hF.val hF'.val (fun i 𝔟 h => by rw [hF.gen, hF'.gen]) x

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_20 [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : ConvexMeasureNs1700 j t c F') (e : s = γ • t) (x : ConvexMeasureNs1758 Λ M) :
    F' (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ x) = F x := by
  refine convex_measure_eq_of_mono_lem_12 j (F'.monotone.comp (ConvexMeasureNs1758.artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ).monotone) F.monotone
    (fun y => (hF'.val _).trans (ConvexMeasureNs1758.convex_measure_eq_lem_2806 γ y)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := convex_measure_eq_lem_1356 (Λ := Λ) γ (j + i)
  simp only [Function.comp_apply]
  rw [convex_measure_eq_lem_2106 γ hγ 𝔟 h, hF'.gen, hF.gen, e]
  unfold convexMeasureDef_212
  rw [hγ, convex_measure_eq_lem_4794]

theorem hom {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) {d : ConvexMeasureNs20 N} {G : ConvexMeasureNs1758 Λ N →o N.Sub Unit}
    (hG : ConvexMeasureNs1700 j s d G) (hz : d.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : d.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') (x : ConvexMeasureNs1758 Λ M) :
    G (ConvexMeasureNs1758.hom φ hφ x) = φ.app Unit (F x) := by
  refine convex_measure_eq_of_mono_lem_12 j (G.monotone.comp (ConvexMeasureNs1758.hom φ hφ).monotone) ((OrderHomClass.mono (φ.app Unit)).comp F.monotone)
    (fun y => (hG.val _).trans (ConvexMeasureNs1758.convex_measure_eq_lem_6240 φ hφ y)) (fun y => (hφ (F y)).trans (hF.val y)) (fun i 𝔟 h => ?_) x
  simp only [Function.comp_apply]
  rw [convex_measure_eq_lem_4962 φ hφ, hG.gen, hF.gen]
  exact MatrixLinearNs1896.convex_measure_prop_lem_840 (lin_indep_det_exists_of_matrix_lem _) 𝔟 _ φ hφ _ (by rw [matrix_linear_eq_lem_13718, matrix_linear_eq_lem_13718, hz, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064])
    (by rw [matrix_linear_ne_zero_lem_238, matrix_linear_ne_zero_lem_238, hz', ConvexMeasureNs826.convex_measure_eq_zero_lem_1064])

theorem convex_measure_le_lem_2732 (hF' : ConvexMeasureNs1700 j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, CombinatoricsGraphNs2 A B (c.z.step a) ∧ CombinatoricsGraphNs2 A B (c.z'.step a) ∧ CombinatoricsGraphNs2 A B (c'.z.step a) ∧
      CombinatoricsGraphNs2 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : ConvexMeasureNs1758 Λ M) :
    ConvexMeasureNs2062.convexMeasureDef_34 (F x) (F' x) ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
  have key : ∀ y ∈ InjSurjStruct Λ M j, ConvexMeasureNs2062.convexMeasureDef_34 (F y) (F' y) ≤ 4 * ConvexMeasureNs826.matrixLinearDef_900 B := by
    rintro _ ⟨i, 𝔟, h, rfl⟩
    have hn : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := by exact_mod_cast tendsto_prime_ne_zero_lem i
    rw [hF.gen, hF'.gen]
    refine MatrixLinearNs1896.convex_measure_le_lem_3666 (lin_indep_det_exists_of_matrix_lem _) 𝔟 _ _ hAB (fun a => ?_) (fun a => ?_)
    · simp only [matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238, FilteredRingGrading.convex_measure_eq_lem_7182 hn]; exact hs _
    · simp only [matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238, FilteredRingGrading.convex_measure_eq_lem_7182 hn]; exact he _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := convex_measure_mem_lem_114 j x (ε / 2) (half_pos hε)
  linarith [key y hy, ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (F x) (F y) (F' x), ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (F y) (F' y) (F' x),
    hF.cont_le_lem_22 x y, hF'.cont_le_lem_22 y x, ConvexMeasureNs2062.convex_measure_le_lem_2826 y x]

end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
