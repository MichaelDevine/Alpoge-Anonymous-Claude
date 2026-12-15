module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure500

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 MatrixLinearNs370.ConvexMeasureNs878
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l η' l' : ℝ} {D : ConvexMeasureNs90 W}
  {G : ConvexMeasureNs1340 W j}

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem MatrixLinearNs2860.coreArithmeticDef_824 (hΦ : MatrixLinearNs2860 O η' l' u Φ) : ConvexMeasureConeNs14 Φ := by
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j 2
  have a := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') (integral_eq_lem_66 (p := p) η' l')
  have b := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') (ConvexMeasureNs1140.const (p := p) 0)
  have two := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  have sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ Φ _ := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (two.convex_measure_prop_lem_1182 (convex_measure_prop_lem_528 (convex_measure_eq_lem_2480 a).eqv (convex_measure_eq_lem_2480 b).eqv two.deriv_norm_eventually_lem))).trans hΦ.sum_ne_zero_of_abs_lem
  simpa using sum_ne_zero_of_abs_lem.coreArithmeticDef_824 R.matrix_linear_eq_lem_3368 ((abs_prop_lem_42 R.matrix_linear_eq_lem_3368).box _ (R.convex_measure_prop_lem_670 D a two_pos) _
    (R.convex_measure_prop_lem_670 D b one_lt_two)) (convex_measure_prop_lem_1776 (convex_measure_eq_lem_2480 a) (convex_measure_eq_lem_2480 b) two.deriv_norm_eventually_lem) R.inv 0
private theorem matrix_linear_eq_lem_3292 (i : ℕ) : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) ∧
    matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) := by
  rw [matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, (matrix_linear_ne_zero_lem_150 i).1, (matrix_linear_ne_zero_lem_150 i).2.1]
  exact ⟨(matrix_linear_ne_lem_46 i).1, (matrix_linear_ne_lem_46 i).2.1⟩
include h hG
theorem MatrixLinearNs2860.move (hΦ : MatrixLinearNs2860 O η' l' u Φ) (g : MatrixLinearNs806 p j) :
    rho _ convexMeasureDef_470 g • Φ ∈ MatrixLinearFramesNs G g {0, 1} (PolynomialRingsNs1156 η' l') ∧
    O.matrixLinearDef_1292 (rho _ convexMeasureDef_470 g • Φ) = convexMeasureDef_500 O η' l' (matrix_linear_exists_lem g 0) (matrix_linear_exists_lem g 1) ∧
      (matrixLinearDef_534 g 0 1).ArtinGaloisNs2186 (rho _ convexMeasureDef_470 g • Φ) := by
  refine ⟨by simpa using MatrixLinearFramesNs.move h hG hΦ.matrix_linear_eq_lem_2250 g, ?_, by simpa [WittSubspaceNs122.ArtinGaloisNs2186, matrixLinearDef_534] using hΦ.on⟩
  rw [ConvexMeasureNs1798.matrixLinearDef_1292, ← convex_measure_eq_lem_3716, ← O.T.tendsto_eq_lem_162, ← ConvexMeasureNs1798.matrixLinearDef_1292, hΦ.matrixLinearDef_1292, convexMeasureDef_500, convexMeasureDef_500,
    ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 0), ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 1),
    ← O.core_arithmetic_eq_lem_21950 h hG (integral_eq_lem_66 η' l') g (matrix_linear_ne_zero_lem_162 0)]
  simp only [ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]
theorem matrix_linear_eq_lem_8574 (i : ℕ) :
    convexMeasureDef_500 O η' l' (convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3)) ⊞₂
            convexMeasureDef_500 O η' l' (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) =
      convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1) ⊞₂ convexMeasureDef_500 O η' l' (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) := by
  have hψ := integral_eq_lem_66 (p := p) η' l'
  have abs_le_lem_984 : ∀ {a b : IsSubmoduleIffPred42 p j}, zmodZmodDef_66 a ≠ 0 → zmodZmodDef_66 b ≠ 0 →
      O.Z.ConvexMeasureNs1268 (PolynomialRingsNs1156 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.abs_ne_zero_lem_122.cone.smul _ _ (zmod_eq_lem_130 O h hG ha hb)
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  have base : LinearIndependent (ZMod p)
      ![zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j), zmodZmodDef_66 (convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j)] := lin_indep_zmod_eq_lem_8 1 (by omega)
  have wittSubspaceDef_454 := lin_indep_zmod_eq_lem_8 (matrixLinearDef_762 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have sh := matrix_linear_eq_lem_4738 (O := O) h hG (matrixLinearDef_762 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  rw [b₀, b₂ _ (by omega) (by omega)] at wittSubspaceDef_454
  rw [b₀, b₁, b₂ _ (by omega) (by omega), b₂ _ (by omega) (by omega), artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160,
    zmod_eq_lem_1160] at sh
  rw [convexMeasureDef_500, convexMeasureDef_500, convexMeasureDef_500, matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (b₀ ▸ matrix_linear_ne_zero_lem_426 _ 0) (b₁ ▸ matrix_linear_ne_zero_lem_426 _ 1))
      (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) wittSubspaceDef_454 (i := 0) (by simp [zmod_eq_lem_568, zmod_eq_lem_800])
      (by simp [zmod_eq_lem_800]),
    matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _))
      base (i := 0) (by simp [zmod_eq_lem_800]) (by simp [zmod_eq_lem_800]), zmod_eq_lem_568, O.Z.convex_measure_eq_of_lin_indep_zmod_lem_2 hψ base,
    ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, sh]
  have up := (hG.zmod_lt_lem_36 h j.le_succ).2.1
  have e := convex_measure_prop_lem_1134 (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG).eqv (convex_measure_ne_lem_26 h hG).eqv up up _ _
    ((prime_disjoint_ne_lem_2 zero_ne_one).mvpoly_poly_eq_lem_28 (prime_disjoint_ne_lem_2 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
      (disjoint_eq_lem_14 (by omega))).deriv_norm_eventually_lem
  congr 2
  exact (congrArg O.matrixLinearDef_1292 e).trans (matrix_linear_eq_lem_4738 h hG 1 0 1 (2 * i + 2) (2 * i + 3)).symm
theorem MatrixLinearNs2860.flat (hΦ : MatrixLinearNs2860 O η' l' u Φ) (i : ℕ) :
    rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ =
      Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ := by
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := matrix_linear_eq_lem_3292 (p := p) (j := j) i
  have B₂ := b₂ (2 * i + 2) (by omega) (by omega)
  have B₃ := b₂ (2 * i + 3) (by omega) (by omega)
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (matrixLinearDef_1612 p j i)
  have pB := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (f₀.trans b₀.symm) (f₁.trans b₁.symm)) m₁
  have matrix_linear_le_lem_1332 := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (c₀.trans B₂.symm) (c₁.trans B₃.symm)) m₂
  have n₁ := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (g' := 1) c₀ c₁) m₂
  set s : Finset ℕ := {0, 1} ∪ {2 * i + 2, 2 * i + 3}
  have z₀ : 0 ∈ s := by simp [s]
  have z₁ : 1 ∈ s := by simp [s]
  have w₀ : 2 * i + 2 ∈ s := by simp [s]
  have w₁ : 2 * i + 3 ∈ s := by simp [s]
  have sp : IsMultiplicativeSpectrumPoint (matrixLinearDef_762 p j i) s = IsMultiplicativeSpectrumPoint 1 s := by
    refine matrix_linear_eq_lem_6746 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [s, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | rfl | rfl
    · rw [b₀]; exact add_mem (supp_iff_lem_4 1 z₀) (supp_iff_lem_4 1 w₀)
    · rw [b₁]; exact add_mem (supp_iff_lem_4 1 z₁) (supp_iff_lem_4 1 w₁)
    · rw [B₂]; exact supp_iff_lem_4 1 w₀
    · rw [B₃]; exact supp_iff_lem_4 1 w₁
    · have m := sub_mem (supp_iff_lem_4 (matrixLinearDef_762 p j i) z₀) (supp_iff_lem_4 _ w₀)
      rwa [b₀, B₂, add_sub_cancel_right] at m
    · have m := sub_mem (supp_iff_lem_4 (matrixLinearDef_762 p j i) z₁) (supp_iff_lem_4 _ w₁)
      rwa [b₁, B₃, add_sub_cancel_right] at m
    · exact (B₂ ▸ supp_iff_lem_4 (matrixLinearDef_762 p j i) w₀ :)
    · exact (B₃ ▸ supp_iff_lem_4 (matrixLinearDef_762 p j i) w₁ :)
  have L := MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG sp (MatrixLinearFramesNs.box h hG (by simp) pB matrix_linear_le_lem_1332))
  rw [← dist_eq_zero, ← (matrix_linear_eq_lem_7658 h hG O.T L (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.box h hG (by simp) hΦ.matrix_linear_eq_lem_2250 n₁))).1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 pB) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_le_lem_1332)).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (MatrixLinearFramesNs.convex_measure_mem_lem_182 n₁)).2.1, dist_eq_zero]
  change O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _ = O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _
  rw [g₁, g₂, hΦ.matrixLinearDef_1292, f₀, f₁, c₀, c₁, matrix_linear_eq_lem_8574 h hG]
theorem MatrixLinearNs2860.polynomial_rings_exists_lem (hΦ : MatrixLinearNs2860 O η' l' u Φ) : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ := by
  intro γ hγ
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, h_norm_le_hyp_172⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I
  have log_eventually_lem_8 := h_norm_le_hyp_172 i le_rfl
  obtain ⟨-, -, a₂⟩ := matrix_linear_ne_lem_46 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  obtain ⟨f₀, f₁⟩ := matrix_linear_eq_lem_3292 (p := p) (j := j) i
  have IsConvexMeasureExistsPred54 := prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : towerBound → Γ}, convex_measure_eq_lem_1760 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have h_eq_hyp_4270 := keep hγ
  have core_arithmetic_exists_lem_766 := keep (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hI log_eventually_lem_8.symm IsConvexMeasureExistsPred54.matrix_linear_eq_of_finrank_lem)
  have h_eq_hyp_8706 := matrix_linear_ne_lem_56 (matrixLinearDef_1612 p j i) zero_ne_one
  rw [c₀, c₁] at h_eq_hyp_8706
  have h_eq_hyp_6782 : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ) :=
    convex_measure_iff_lem_40.1 ((WittSubspaceNs122.convex_measure_iff_lem_140 (h_eq_hyp_8706.symm.trans IsConvexMeasureExistsPred54.is) (matrix_linear_eq_lem_9986 (by omega) c₂ c₃ c₄) _).1
      (hΦ.move h hG _).2.2)
  have h_eq_hyp_5146 := matrix_linear_ne_lem_56 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) zero_ne_one
  rw [f₀, f₁, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160] at h_eq_hyp_5146
  have h_eq_hyp_618 := matrix_linear_eq_lem_9986 (g := matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) (m := 2 * i + 2) (m' := 2 * i + 3)
    (by omega) (by rw [matrix_linear_ne_lem_118, c₂]; exact a₂ 0 (by omega) (by omega))
    (by rw [matrix_linear_ne_lem_118, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [matrix_linear_ne_lem_118, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have abs_iff_lem_174 := convex_measure_eq_lem_5144 (hΦ.move h hG _).2.2 (fun ω => h_eq_hyp_5146 ▸ Prod.ext
      (congrArg₂ (· + ·) (congrArg Prod.fst (h_eq_hyp_4270 ω)) (congrArg Prod.fst (core_arithmetic_exists_lem_766 ω)))
      (congrArg₂ (· + ·) (congrArg Prod.snd (h_eq_hyp_4270 ω)) (congrArg Prod.snd (core_arithmetic_exists_lem_766 ω))))
    fun a b e => h_eq_hyp_618 ▸ matrix_linear_prop_of_disjoint_lem_2 hI log_eventually_lem_8 (h_eq_hyp_618 ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [convex_measure_eq_lem_3814] at e
  rw [abs_iff_lem_174, h_eq_hyp_6782 γ I hI log_eventually_lem_8, hΦ.flat h hG i] at e
  have off := hΦ.on.IsTensorLiouvilleLtPred (W := W) (disjoint_eq_lem_14 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  have c := (convex_measure_eq_lem_6892 (hΦ.coreArithmeticDef_824.g _) (convex_measure_iff_lem_40.2 h_eq_hyp_6782) (convex_measure_iff_lem_262.2 (off.g hI log_eventually_lem_8))
    (convex_measure_iff_lem_262.2 off)).1
  rw [convex_measure_eq_lem_5090 _ (γ • Φ), convex_measure_eq_lem_5090 _ Φ, ← e, dist_self] at c
  exact dist_eq_zero.1 c.symm
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs864
