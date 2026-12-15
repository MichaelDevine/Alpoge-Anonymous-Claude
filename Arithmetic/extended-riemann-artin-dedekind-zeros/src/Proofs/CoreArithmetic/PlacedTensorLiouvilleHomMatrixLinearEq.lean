module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCellsMatrixLinearLePart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs368
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170)

private theorem matrix_linear_eq_lem_12868 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (sum_eq_of_has_deriv_lem A) = sum_eq_of_has_deriv_lem (M := N) fun j => φ.app Unit (A j) := by
  simp only [sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf, CoreArithmeticNs170.Hom.matrix_linear_le_lem_2032]
  exact Finset.inf_congr rfl fun j _ => φ.matrix_fld_26 _ _

private theorem matrix_linear_eq_lem_13568 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  simp only [← Finset.sup_univ_eq_iSup, CoreArithmeticNs170.Hom.matrix_linear_eq_lem_10190]

theorem convex_measure_prop_lem_840 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    (𝔟.hom φ).convexMeasureDef_436 g c' = φ.app Unit (𝔟.convexMeasureDef_436 g c) := by
  have hR : ConvexMeasureNs836 (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) c.R :=
    ⟨fun a => by simp only [ConvexMeasureNs826.convex_measure_eq_lem_6416, c.int.1 a], by simp [c.int.2.1], by simp [c.int.2.2]⟩
  rw [matrix_linear_eq_of_det_lem_62 hg _ (c := ⟨_, _, c.R, ConvexMeasureNs826.convex_measure_eq_lem_2072 φ hφ c.matrix_linear_eq_lem_3368, hR⟩) hz hz', MatrixLinearNs1896.convexMeasureDef_436,
      MatrixLinearNs1896.convexMeasureDef_436, matrix_linear_eq_lem_13568]
  refine iSup_congr fun j => ?_
  simp only [MatrixLinearNs1896.abelianHeightsDef_4, φ.matrix_linear_eq_lem_1646, φ.matrix_linear_eq_lem_1716, φ.core_arithmetic_eq_lem_4674, matrix_linear_eq_lem_12868, MatrixLinearNs1896.convex_measure_iff_of_matrix_lem_10 _ φ hφ,
      ConvexMeasureNs826.convex_measure_eq_lem_6416]
end Hom

private theorem mvpoly_poly_eventually_lem_44 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {q : ℕ} (hq : 0 < q) {k : ℤ} (a : ℤ)
    (h₁ : q * (a - 1) < k := by (try split_ifs) <;> push_cast <;> linarith)
    (h₂ : k ≤ q * a := by (try split_ifs) <;> push_cast <;> linarith) :
    matrix_linear_le_lem_32 ((q : ℝ≥0) • z) k = matrix_linear_le_lem_32 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : ⌈(k : ℝ) / q⌉ = a := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hq', div_le_iff₀ hq']
    norm_cast
    constructor <;> linarith
  rw [matrix_linear_le_lem_32, matrix_linear_le_lem_32, FilteredRingGrading.convex_measure_eq_lem_7182 (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1 (_ / _), ha]

private theorem matrix_linear_eq_lem_430 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction M.W (IsCoreArithmeticExistsPred22 K q r e) x j = x k := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single k (fun i _ hi => by
    simp [IsCoreArithmeticExistsPred22, show (i : ℕ) ≠ q * j + r from fun e => hi (Fin.ext (e.trans h.symm))]) (by simp)]
  simp [IsCoreArithmeticExistsPred22, h]

private theorem matrix_linear_mem_of_det_lem_4 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (ConvexMeasureNs1988.pull q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1)).1 := by
  have hy := (iInf_le _ ⟨0, hq⟩ : ConvexMeasureNs1988.pull q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g) _ ≤ _) hx
  have hn : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    ring_nf
    omega
  rw [← MatrixLinearNs1896.convex_measure_eq_lem_1282 𝔟 hg hn]
  refine ⟨_, hy, funext fun i => ?_⟩
  rw [matrix_linear_eq_lem_8420 hn]
  exact matrix_linear_eq_lem_430 x _ (f i) (by simp [hf])

theorem matrix_linear_eq_lem_8500 (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) (Λ : ConvexMeasureNs412 K) (s : OnePoint K) :
    (𝔟.pull Λ).convexMeasureDef_436 (matrixDef_26 s) (c.smul Λ.q) = 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.up 1 s)) c := by
  have hg : ∀ t : OnePoint K, (matrixDef_26 t).det ≠ 0 := fun t => by simp [det_ne_zero_lem_108]
  have hq := Λ.q_pos
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (by rw [matrix_eq_of_det_lem_4 (hg _), matrix_eq_of_det_lem_4 (hg _), (𝔟.combinatorics_graph_eq_lem_660 Λ).1])
  rw [matrix_linear_prop_of_matrix_lem_80, matrix_linear_prop_of_matrix_lem_80]
  refine iSup_le fun j => Sub.matrix_linear_iff_lem_1138 fun w hw => ?_
  obtain ⟨x, hx, hxi, hxj⟩ := matrix_linear_iff_lem_748.1 hw.1
  have hs : w ∈ (matrix_linear_le_lem_32 ((Λ.q : ℝ≥0) • c.z') _).linearRecurrenceDef := hw.2
  have h1 := Sub.matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 _ _ _ j) hw.1
  dsimp only [ConvexMeasureNs20.smul] at hxj hs h1
  rw [MatrixLinearNs1896.combinatorics_graph_eq_of_matrix_det_lem] at hx
  obtain ⟨j', r, hr, hj⟩ : ∃ j' r, r < Λ.q ∧ (j : ℕ) = Λ.q * j' + r :=
    ⟨j / Λ.q, j % Λ.q, Nat.mod_lt _ hq, (Nat.div_add_mod _ _).symm⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  ·
    have hj' : j' < 2 * c.R + 1 := by
      have := j.2
      simp only [ConvexMeasureNs20.smul, hj] at this
      nlinarith
    have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * (i : ℕ) < 2 * (Λ.q * c.R) + 1 := fun i => by
      nlinarith [i.2]
    have hy := matrix_linear_mem_of_det_lem_4 (hg _) 𝔟 hq hx (fun i => ⟨_, hf i⟩) fun _ => rfl
    have h_step_hyp_38906 : (⟨Λ.q * j', hf ⟨j', hj'⟩⟩ : Fin (2 * (Λ.q * c.R) + 1)) = j := Fin.ext (by simp [hj])
    apply Sub.matrix_linear_le_lem_818 (le_iSup _ (⟨j', hj'⟩ : Fin (2 * c.R + 1)))
    refine Sub.matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_748.2 ⟨_, hy, fun i => ?_, ?_⟩, ?_⟩
    · have key : (⟨_, hf i⟩ : Fin (2 * (c.smul Λ.q).R + 1)) < j ↔ i < ⟨j', hj'⟩ := by
        simp [Fin.lt_def, hj, hq]
      have := hxi ⟨_, hf i⟩
      simp only [key] at this
      dsimp only [ConvexMeasureNs20.smul] at this
      rwa [mvpoly_poly_eventually_lem_44 c.int hq (c.R - i + if i < ⟨j', hj'⟩ then 1 else 0)] at this
    · dsimp only
      rw [h_step_hyp_38906]
      rwa [mvpoly_poly_eventually_lem_44 c.int hq (c.R - j' + 1)] at hxj
    · rwa [mvpoly_poly_eventually_lem_44 c.convex_measure_eq_lem_2568 hq (-(c.R - j'))] at hs
  ·
    rw [mvpoly_poly_eventually_lem_44 c.int hq (c.R - j' - 1 + 1)] at h1
    rw [mvpoly_poly_eventually_lem_44 c.convex_measure_eq_lem_2568 hq (-(c.R - j' - 1))] at hs
    exact core_arithmetic_eq_zero_lem_170 h1 hs ▸ zero_mem _

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
