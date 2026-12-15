module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleNatDegLe
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace MatrixLinearNs1896
variable (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M)
theorem convex_measure_prop_lem_1588 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b (e + 1)).map (matrixDef_770 p (e + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) := by
  rw [CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hp (𝔟.b (e + 1)), 𝔟.sat _ _ e (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hp), add_sub_cancel_right]

theorem coeff_eq_lem_284 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (matrixDef_770 p e) := CoreArithmeticDirectedNs.coeff_eq_lem_284 𝔟.sat.mul hp

private theorem convex_measure_le_lem_4380 (p : K × K) (e : ℕ) : (𝔟.b e).map (matrixDef_770 p e) ≤ 𝔟.convex_measure_eq_lem_120 p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (matrixDef_770 p e)) e

private theorem tendsto_eq_lem_166 {p : K × K} (hp : p ≠ 0) :
    Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 (ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 p))) := by
  simp only [← 𝔟.convex_measure_prop_lem_1588 hp]
  exact (CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (L := M.Sub Unit) (𝔟.coeff_eq_lem_284 hp)).comp (tendsto_add_atTop_nat 1)

private theorem core_arithmetic_le_lem_6132 : Monotone fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.convex_measure_prop_lem_1588 (convex_measure_ne_zero_lem_80 OnePoint.infty)]
  exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 (𝔟.coeff_eq_lem_284 (convex_measure_ne_zero_lem_80 _) (Nat.succ_le_succ h))

theorem tendsto_ne_zero_lem_10 : Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 𝔟.artinGaloisDef_56) :=
  tendsto_atTop_ciSup 𝔟.core_arithmetic_le_lem_6132
    ⟨_, Set.forall_mem_range.2 (𝔟.core_arithmetic_le_lem_6132.ge_of_tendsto (𝔟.tendsto_eq_lem_166 (convex_measure_ne_zero_lem_80 OnePoint.infty)))⟩

theorem convex_measure_ne_zero_lem_90 {p : K × K} (hp : p ≠ 0) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 p) = 𝔟.artinGaloisDef_56 :=
  tendsto_nhds_unique (𝔟.tendsto_eq_lem_166 hp) 𝔟.tendsto_ne_zero_lem_10

theorem convex_measure_le_lem_1786 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.convex_measure_eq_lem_120 (c • p) = 𝔟.convex_measure_eq_lem_120 p :=
  iSup_congr fun e => by rw [CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_2438, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (pow_ne_zero _ hc).isUnit]

theorem mono_le_lem_2 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) (p : K × K) : 𝔟.convex_measure_eq_lem_120 p ≤ h_step_hyp_22880.convex_measure_eq_lem_120 p :=
  iSup_mono fun e => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (convex_measure_iff_lem.1 h e)

theorem convex_measure_eq_of_mono_lem_38 : Monotone fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.core_arithmetic_le_lem_6132.ge_of_tendsto 𝔟.tendsto_ne_zero_lem_10 e
    push_cast
    linarith

private theorem log_le_lem_776 (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ e * 𝔟.artinGaloisDef_56 := by
  simpa [CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2] using 𝔟.convex_measure_eq_of_mono_lem_38 e.zero_le

theorem tendsto_le_lem_40 : 0 ≤ 𝔟.matrix_linear_le_lem_12 := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.log_le_lem_776 e)

theorem ConvexMeasureNs128.tendsto_prop_of_matrix_lem {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    Tendsto (fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 𝔟.matrix_linear_le_lem_12) := tendsto_atTop_ciSup 𝔟.convex_measure_eq_of_mono_lem_38 h

private theorem ConvexMeasureNs128.finrank_le_of_submodule_lem_26 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (e : ℕ) : e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ 𝔟.matrix_linear_le_lem_12 := le_ciSup h e

private theorem convex_measure_le_lem_3276 {𝔟 : MatrixLinearNs1896 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ C) :
    𝔟.ConvexMeasureNs128 ∧ 𝔟.matrix_linear_le_lem_12 ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩

private theorem convex_measure_eq_lem_1646 {𝔟 : MatrixLinearNs1896 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e))
    (high : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ e * ρ) : 𝔟.artinGaloisDef_56 = ρ := by
  have h₁ : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ * ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 𝔟.artinGaloisDef_56) := by
    simpa only [Finset.sum_range_sub fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e), CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2, sub_zero] using 𝔟.tendsto_ne_zero_lem_10.cesaro
  have h₂ : Tendsto (fun e : ℕ => ρ - (e : ℝ)⁻¹ * C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ matrix_linear_eq_zero_lem_1192, mul_sub, mul_inv_cancel_left₀ matrix_linear_eq_zero_lem_1192.ne']
    exact low e
  · exact (inv_mul_le_iff₀ matrix_linear_eq_zero_lem_1192).2 (high e)

theorem convex_measure_eq_lem_1444 (S : M.Sub Unit) (p : K × K) : (const S).convex_measure_eq_lem_120 p = S := by
  have hb : ∀ e, (const S).b e = S.pow (Fin e) := fun e => CoreArithmeticDirectedNs.core_arithmetic_prop_lem_1576 S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).convex_measure_le_lem_4380 p 1).trans_eq' ?_)
  · rw [hb]
    exact (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 _ S).trans_eq (CoreArithmeticNs170.Sub.matrix_mem_lem_262 S)
  · rw [hb, CoreArithmeticNs170.Sub.core_arithmetic_eq_of_matrix_lem_14 (s := Matrix.of fun _ _ => 1), CoreArithmeticNs170.Sub.matrix_mem_lem_262]
    ext
    simp [Matrix.mul_apply, matrixDef_770]

theorem convex_measure_eq_zero_lem_842 (S : M.Sub Unit) : (const S).artinGaloisDef_56 = ConvexMeasureNs826.matrixLinearDef_900 S := by
  rw [← (const S).convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 OnePoint.infty), convex_measure_eq_lem_1444]

theorem convex_measure_eq_zero_lem_112 (S : M.Sub Unit) : (const S).ConvexMeasureNs128 ∧ (const S).matrix_linear_le_lem_12 = 0 := by
  have h := convex_measure_le_lem_3276 (𝔟 := const S) (C := 0) fun e => by
    rw [convex_measure_eq_zero_lem_842, show (const S).b e = sum_eq_of_has_deriv_lem fun _ => S from rfl, sum_eq_lem_2432]
    simp
  exact ⟨h.1, h.2.antisymm (tendsto_le_lem_40 _)⟩

theorem convex_measure_eq_lem_7372 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := convex_measure_eq_lem_6178
theorem convex_measure_eq_lem_694 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := matrix_linear_eq_lem_10586

section
variable [Infinite K] {𝔟 h_step_hyp_22880}
set_option linter.unusedSectionVars false
omit [Infinite K] in
private theorem convex_measure_eq_lem_5290 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊔ h_step_hyp_22880.b e) =
    ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) + ConvexMeasureNs826.matrixLinearDef_900 (h_step_hyp_22880.b e) - ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).b e) :=
  eq_sub_of_add_eq (ConvexMeasureNs826.convex_measure_eq_lem_6674 _ _)

omit [Infinite K] in
private theorem convex_measure_prop_lem_248 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b e ⊔ h_step_hyp_22880.b e).map (matrixDef_770 p e)) ≤ 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 p) := by
  rw [← 𝔟.convex_measure_ne_zero_lem_90 hp, ← h_step_hyp_22880.convex_measure_ne_zero_lem_90 hp, ← ConvexMeasureNs826.convex_measure_eq_lem_6674, add_sub_cancel_right, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 (sup_le_sup (𝔟.convex_measure_le_lem_4380 p e) (h_step_hyp_22880.convex_measure_le_lem_4380 p e))

theorem convex_measure_le_lem_3798 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 p) := by
  rw [← convex_measure_ne_zero_lem_90 _ hp]
  exact ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf (mono_le_lem_2 (convex_measure_iff_lem.2 fun _ => inf_le_left) p) (mono_le_lem_2 (convex_measure_iff_lem.2 fun _ => inf_le_right) p))

private theorem convex_measure_prop_lem_1218 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (s : OnePoint K) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b e ⊔ h_step_hyp_22880.b e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 :=
  (convex_measure_prop_lem_248 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s) e).trans (sub_le_sub_left (convex_measure_le_lem_3798 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s)) _)

theorem ConvexMeasureNs128.convex_measure_prop_lem_8 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).ConvexMeasureNs128 :=
  (convex_measure_le_lem_3276 (C := 𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12) fun e => by
    have := CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_612 (.of_forall fun s => convex_measure_prop_lem_1218 𝔟 h_step_hyp_22880 s e)
    rw [convex_measure_eq_lem_5290] at this
    linarith [h.finrank_le_of_submodule_lem_26 e, h'.finrank_le_of_submodule_lem_26 e]).1

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_32 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (ρ C : ℝ) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 (a e)) :
    (gen a h).ConvexMeasureNs128 ∧ (gen a h).artinGaloisDef_56 = ρ ∧ (gen a h).matrix_linear_le_lem_12 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) cofinite (𝓝 ρ) := by
  have low : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 ((gen a h).b e) := fun e => (hlg e).trans (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 a e))
  have hrk : (gen a h).artinGaloisDef_56 = ρ := convex_measure_eq_lem_1646 low (CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_562 h matrix_linear_eq_of_mvpoly_poly_lem_12)
  have matrix_linear_eq_lem_5466 := convex_measure_le_lem_3276 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨matrix_linear_eq_lem_5466.1, hrk, matrix_linear_eq_lem_5466.2, CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 a, CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_1154 h matrix_linear_eq_of_mvpoly_poly_lem_12 hlg⟩

private theorem convex_measure_eq_lem_3810 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).ConvexMeasureNs128 ∧ (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 :=
  (coeff_tot_deg_le_of_mvpoly_poly_lem_32 (𝔟.sat.mul.abs_eq_lem_14 h_step_hyp_22880.sat.mul) _ (𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12) (convex_measure_prop_lem_1218 𝔟 h_step_hyp_22880) fun e => by
    rw [convex_measure_eq_lem_5290]
    linarith [h.finrank_le_of_submodule_lem_26 e, h'.finrank_le_of_submodule_lem_26 e, (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).log_le_lem_776 e]).imp_right And.left

theorem ConvexMeasureNs128.core_arithmetic_eq_lem_224 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).ConvexMeasureNs128 := (convex_measure_eq_lem_3810 h h').1
theorem convex_measure_le_lem_1330 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).artinGaloisDef_56 + (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 :=
  eq_sub_iff_add_eq.1 (convex_measure_eq_lem_3810 h h').2
theorem convex_measure_le_lem_1144 : 𝔟 ≤ 𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880 :=
  convex_measure_iff_lem.2 fun e => le_sup_left.trans (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) e)
theorem sum_le_lem_1336 : h_step_hyp_22880 ≤ 𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880 :=
  convex_measure_iff_lem.2 fun e => le_sup_right.trans (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) e)

theorem drop (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) (T : Finset (OnePoint K)) :
    (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).matrix_linear_le_lem_12 + (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).matrix_linear_le_lem_12 + ∑ s ∈ T, (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56)
      ≤ 𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12 := by
  obtain ⟨q, hq, norm_le_lem_1096⟩ := CoreArithmeticDirectedNs.coeff_mem_of_poly_card_lem (M := M) T
  refine le_of_tendsto' (((h.core_arithmetic_eq_lem_224 h').tendsto_prop_of_matrix_lem.add
    ((h.convex_measure_prop_lem_8 h').tendsto_prop_of_matrix_lem.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := norm_le_lem_1096 e _ rfl (𝔟.b (e + T.card) ⊔ h_step_hyp_22880.b (e + T.card))
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) => convex_measure_prop_lem_248 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s) (e + T.card)
  have h₃ : ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b (e + T.card) ⊔ h_step_hyp_22880.b (e + T.card)).tensorLiouvilleDef_10 (matrixCoeffDef_6 q e (e + T.card))) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).b e) := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (CoreArithmeticDirectedNs.core_arithmetic_le_lem_5246 (a := fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) hq rfl)
  have h₄ := h.finrank_le_of_submodule_lem_26 (e + T.card)
  have h₅ := h'.finrank_le_of_submodule_lem_26 (e + T.card)
  rw [convex_measure_eq_lem_5290] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (convex_measure_eq_lem_3810 h h').2,
    Nat.cast_add] at *
  linarith

theorem tendsto_eq_lem_8 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    Tendsto (fun s : OnePoint K => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
  have := CoreArithmeticDirectedNs.tendsto_prop_of_sum_lem (c := 𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12) (fun s => sub_nonneg.2 (convex_measure_le_lem_3798 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s)))
    fun T => by linarith [drop h h' T, (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).tendsto_le_lem_40, (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).tendsto_le_lem_40]
  simpa using this.add_const (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56
end

theorem tendsto_le_lem_58 [Infinite K] {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (h : 𝔟.ConvexMeasureNs128) :
    (𝔟.core_arithmetic_le_of_poly_lem_2 d).ConvexMeasureNs128 ∧ (𝔟.core_arithmetic_le_of_poly_lem_2 d).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ (𝔟.core_arithmetic_le_of_poly_lem_2 d).matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12 ∧
      Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))) cofinite (𝓝 0) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, (d.matrixLinearDef_1292 (Fin e) (𝔟.b e)).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e) ≤ d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) := fun s e =>
    (d.map_le _ _).trans ((d.matrixLinearDef_1292 Unit).monotone (𝔟.convex_measure_le_lem_4380 _ e))
  have hgr : ∀ s, ConvexMeasureNs826.matrixLinearDef_900 (d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) = 𝔟.artinGaloisDef_56 := fun s => by rw [d.matrix_linear_eq_lem_8036, 𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 s)]
  obtain ⟨fin, hrk, matrix_linear_eq_lem_5466, le, lim⟩ := coeff_tot_deg_le_of_mvpoly_poly_lem_32 (𝔟.sat.mul.core_arithmetic_le_of_poly_lem_2 d) 𝔟.artinGaloisDef_56 𝔟.matrix_linear_le_lem_12
    (fun s e => (ConvexMeasureNs826.core_arithmetic_le_lem_1328 (matrix_linear_eq_of_mvpoly_poly_lem_12 s e)).trans_eq (hgr s)) fun e => by rw [d.matrix_linear_eq_lem_8036]; linarith [h.finrank_le_of_submodule_lem_26 e]
  refine ⟨fin, hrk, matrix_linear_eq_lem_5466, squeeze_zero (fun s => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.artinGaloisDef_56).const_mul 2)⟩
  have h₁ := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))
  have h₂ : ConvexMeasureNs826.matrixLinearDef_900 (M := N) (⨆ e, (d.matrixLinearDef_1292 (Fin e) (𝔟.b e)).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) :=
    ConvexMeasureNs826.core_arithmetic_le_lem_1328 (le_inf (iSup_mono fun e => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le e)) (iSup_le (matrix_linear_eq_of_mvpoly_poly_lem_12 s)))
  rw [hgr, convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s), show (𝔟.core_arithmetic_le_of_poly_lem_2 d).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 from hrk] at h₁
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  linarith
end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
