module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleCellsMatrixLinearLe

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
  rw [sum_eq_of_has_deriv_lem, sum_eq_of_has_deriv_lem, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.matrix_linear_le_lem_2032 _ _).trans (congrArg _ (funext fun _ => φ.matrix_fld_26 _ _))

private theorem matrix_linear_eq_lem_13568 {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.matrix_linear_eq_lem_10190 _ _

theorem convex_measure_prop_lem_840 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := N) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) (c' : ConvexMeasureNs20 N)
    (hz : c'.z = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z) (hz' : c'.z' = ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ hφ c.z') :
    (𝔟.hom φ).convexMeasureDef_436 g c' = φ.app Unit (𝔟.convexMeasureDef_436 g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have abs_le_lem_2412 : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : ConvexMeasureNs836 c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.matrix_linear_eq_lem_13016], by rw [step, c.int.2.2, φ.matrix_linear_eq_lem_9968]⟩
  rw [← matrix_linear_eq_of_det_lem_62 hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.matrix_linear_eq_lem_3368, int⟩) rfl rfl, MatrixLinearNs1896.convexMeasureDef_436, MatrixLinearNs1896.convexMeasureDef_436, matrix_linear_eq_lem_13568]
  simp only [MatrixLinearNs1896.abelianHeightsDef_4, step, abs_le_lem_2412, φ.matrix_linear_eq_lem_1646, φ.matrix_linear_eq_lem_1716, φ.core_arithmetic_eq_lem_4674, matrix_linear_eq_lem_12868, 𝔟.convex_measure_iff_of_matrix_lem_10 φ hφ]
end Hom

private theorem matrix_linear_le_lem_1660 {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : matrix_linear_le_lem_32 ((q : ℝ≥0) • z) k ≤ matrix_linear_le_lem_32 z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [matrix_linear_le_lem_32, FilteredRingGrading.convex_measure_eq_lem_7182 (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine matrix_linear_eq_lem_5722 z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem matrix_linear_eq_lem_430 {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : arithmeticAction M.W (IsCoreArithmeticExistsPred22 K q r e) x j = x k := by
  rw [matrix_sum_iff_lem_12, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), IsCoreArithmeticExistsPred22, ite_eq_left h, one_smul]
  rw [IsCoreArithmeticExistsPred22, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem matrix_linear_mem_of_det_lem_4 (hg : g.det ≠ 0) (𝔟 : MatrixLinearNs1896 M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (ConvexMeasureNs1988.pull q (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.convex_measure_eq_lem_1282 hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g _).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred22 K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [matrix_linear_eq_lem_8420 le]
  exact funext fun i => matrix_linear_eq_lem_430 x _ _ (hf i)

theorem matrix_linear_eq_lem_8500 (𝔟 : MatrixLinearNs1896 M) (c : ConvexMeasureNs20 M) (Λ : ConvexMeasureNs412 K) (s : OnePoint K) :
    (𝔟.pull Λ).convexMeasureDef_436 (matrixDef_26 s) (c.smul Λ.q) = 𝔟.convexMeasureDef_436 (matrixDef_26 (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (matrixDef_26 s).det ≠ 0 := fun s => by rw [det_ne_zero_lem_108]; exact one_ne_zero
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ (by rw [matrix_eq_of_det_lem_4 (hg _), matrix_eq_of_det_lem_4 (hg _), (𝔟.combinatorics_graph_eq_lem_660 Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [matrix_linear_prop_of_matrix_lem_80, matrix_linear_prop_of_matrix_lem_80]
  refine iSup_le fun j' => matrix_linear_iff_lem_1138 fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have h_lt_hyp_1456 : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, h_lt_hyp_1456⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := matrix_linear_iff_lem_748.1 hw.1
    rw [𝔟.combinatorics_graph_eq_of_matrix_det_lem] at hx
    refine matrix_linear_le_lem_818 (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.abelianHeightsDef_4 (matrixDef_26 (Λ.up 1 s)) c.z c.R j ⊓ matrix_linear_le_lem_32 c.z' (-(c.R - j))) ⟨j, h_lt_hyp_1456⟩) (matrix_linear_iff_lem_482.2 ⟨matrix_linear_iff_lem_748.2
        ⟨_, matrix_linear_mem_of_det_lem_4 (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine matrix_linear_le_lem_818 (matrix_linear_le_lem_1660 c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine matrix_linear_le_lem_818 (matrix_linear_le_lem_1660 c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine matrix_linear_le_lem_818 (matrix_linear_le_lem_1660 c.convex_measure_eq_lem_2568 Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [core_arithmetic_eq_zero_lem_170 (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (matrix_linear_le_lem_818 (matrix_linear_le_lem_1660 c.int Λ.q_pos (by linarith)) (matrix_linear_le_lem_818 (convex_measure_le_of_measurable_lem_16 _ _ _ j') hw.1))
      (matrix_linear_le_lem_818 (matrix_linear_le_lem_1660 c.convex_measure_eq_lem_2568 Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end ConvexMeasureNs2026.ConvexMeasureNs368
end PlacedTensorLiouville
