module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleNatDegLePart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3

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
private theorem matrix_linear_le_lem_500 {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : ConvexMeasureNs826.matrixLinearDef_900 A ≤ ConvexMeasureNs826.matrixLinearDef_900 B :=
  ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone h
private theorem convex_measure_le_lem_4380 (p : K × K) (e : ℕ) : (𝔟.b e).map (matrixDef_770 p e) ≤ 𝔟.convex_measure_eq_lem_120 p :=
  le_iSup (fun e => (𝔟.b e).map (matrixDef_770 p e)) e
theorem convex_measure_prop_lem_1588 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b (e + 1)).map (matrixDef_770 p (e + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) := by
  have h := CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hp)] at h
  linarith
theorem coeff_eq_lem_284 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (matrixDef_770 p e) :=
  CoreArithmeticDirectedNs.coeff_eq_lem_284 𝔟.sat.mul hp
private theorem mono_ne_zero_lem : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem core_arithmetic_le_lem_6132 : Monotone fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.convex_measure_prop_lem_1588 mono_ne_zero_lem]
  exact matrix_linear_le_lem_500 (𝔟.coeff_eq_lem_284 mono_ne_zero_lem (by omega : i + 1 ≤ j + 1))
private theorem tendsto_eq_lem_336 : BddAbove (Set.range fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) :=
  ⟨ConvexMeasureNs826.matrixLinearDef_900 (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.convex_measure_prop_lem_1588 mono_ne_zero_lem e).ge.trans (matrix_linear_le_lem_500 le_top)⟩
theorem tendsto_ne_zero_lem_10 : Tendsto (fun e => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 𝔟.artinGaloisDef_56) :=
  tendsto_atTop_ciSup 𝔟.core_arithmetic_le_lem_6132 𝔟.tendsto_eq_lem_336
private theorem matrix_linear_ne_zero_lem_806 (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ 𝔟.artinGaloisDef_56 := le_ciSup 𝔟.tendsto_eq_lem_336 e
theorem convex_measure_ne_zero_lem_90 {p : K × K} (hp : p ≠ 0) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 p) = 𝔟.artinGaloisDef_56 :=
  tendsto_nhds_unique (((CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (𝔟.coeff_eq_lem_284 hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.convex_measure_prop_lem_1588 hp e) 𝔟.tendsto_ne_zero_lem_10
private theorem matrix_linear_le_lem_428 (p : K × K) (c : K) : 𝔟.convex_measure_eq_lem_120 (c • p) ≤ 𝔟.convex_measure_eq_lem_120 p := iSup_mono fun e => by
  rw [CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_2438]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [convex_measure_eq_lem_5700]
  exact Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨x, hx, rfl⟩)
theorem convex_measure_le_lem_1786 (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.convex_measure_eq_lem_120 (c • p) = 𝔟.convex_measure_eq_lem_120 p :=
  le_antisymm (𝔟.matrix_linear_le_lem_428 p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.matrix_linear_le_lem_428 (c • p) c⁻¹)
theorem mono_le_lem_2 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) (p : K × K) : 𝔟.convex_measure_eq_lem_120 p ≤ h_step_hyp_22880.convex_measure_eq_lem_120 p :=
  iSup_mono fun e => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (convex_measure_iff_lem.1 h e)
theorem convex_measure_eq_of_mono_lem_38 : Monotone fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.matrix_linear_ne_zero_lem_806 e; push_cast; linarith
private theorem log_le_lem_776 (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ e * 𝔟.artinGaloisDef_56 := by
  have h := 𝔟.convex_measure_eq_of_mono_lem_38 (Nat.zero_le e)
  have h0 := CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2 (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem tendsto_le_lem_40 : 0 ≤ 𝔟.matrix_linear_le_lem_12 := Real.iSup_nonneg fun e => by linarith [𝔟.log_le_lem_776 e]
theorem ConvexMeasureNs128.tendsto_prop_of_matrix_lem {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    Tendsto (fun e : ℕ => e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e)) atTop (𝓝 𝔟.matrix_linear_le_lem_12) := tendsto_atTop_ciSup 𝔟.convex_measure_eq_of_mono_lem_38 h
private theorem ConvexMeasureNs128.finrank_le_of_submodule_lem_26 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (e : ℕ) : e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ 𝔟.matrix_linear_le_lem_12 :=
  le_ciSup h e
private theorem convex_measure_le_lem_3276 {𝔟 : MatrixLinearNs1896 M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ C) :
    𝔟.ConvexMeasureNs128 ∧ 𝔟.matrix_linear_le_lem_12 ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem convex_measure_eq_lem_1444 (S : M.Sub Unit) (p : K × K) : (const S).convex_measure_eq_lem_120 p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
    rw [show arithmeticAction M.W (matrixDef_770 p e) x = ∑ i, matrixDef_770 p e () i • fun _ : Unit => x i from
      funext fun k => by simp [matrix_sum_iff_lem_12, Finset.sum_apply, matrixDef_770]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((matrix_linear_iff_lem_502 _ x).1 hx i)
  · refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨fun _ => y (), (matrix_linear_iff_lem_502 _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [matrix_sum_iff_lem_12, matrixDef_770]
private theorem matrix_linear_eq_lem_854 (S : M.Sub Unit) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 ((const S).b e) = e * ConvexMeasureNs826.matrixLinearDef_900 S := by
  simp [const, sum_eq_lem_2432]
theorem convex_measure_eq_zero_lem_842 (S : M.Sub Unit) : (const S).artinGaloisDef_56 = ConvexMeasureNs826.matrixLinearDef_900 S := by
  simp only [artinGaloisDef_56, matrix_linear_eq_lem_854]
  push_cast
  ring_nf
  exact ciSup_const
theorem convex_measure_eq_zero_lem_112 (S : M.Sub Unit) : (const S).ConvexMeasureNs128 ∧ (const S).matrix_linear_le_lem_12 = 0 := by
  have h : ∀ e : ℕ, e * (const S).artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 ((const S).b e) = 0 := fun e =>
      by rw [convex_measure_eq_zero_lem_842, matrix_linear_eq_lem_854]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [matrix_linear_le_lem_12, h, ciSup_const]
theorem convex_measure_eq_lem_7372 (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := convex_measure_eq_lem_6178
theorem convex_measure_eq_lem_694 (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := matrix_linear_eq_lem_10586
private theorem matrix_linear_le_lem_2264 {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem convex_measure_eq_lem_1646 {𝔟 : MatrixLinearNs1896 M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e))
    (high : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) ≤ e * ρ) : 𝔟.artinGaloisDef_56 = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (n + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b n)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (n + k)) -
        ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.core_arithmetic_le_lem_6132 (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (matrix_linear_le_lem_2264 (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (matrix_linear_le_lem_2264 (C := C) fun k => ?_)
    have := low k
    have := 𝔟.log_le_lem_776 k
    linarith

section
variable [Infinite K] {𝔟 h_step_hyp_22880}
set_option linter.unusedSectionVars false
theorem convex_measure_le_lem_3798 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 p) := by
  rw [← convex_measure_ne_zero_lem_90 _ hp]
  exact matrix_linear_le_lem_500 (le_inf (mono_le_lem_2 (convex_measure_iff_lem.2 fun _ => inf_le_left) p)
      (mono_le_lem_2 (convex_measure_iff_lem.2 fun _ => inf_le_right) p))
private theorem convex_measure_eq_lem_5290 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (e : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊔ h_step_hyp_22880.b e) =
    ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) + ConvexMeasureNs826.matrixLinearDef_900 (h_step_hyp_22880.b e) - ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).b e) := by
  have := ConvexMeasureNs826.convex_measure_eq_lem_6674 (𝔟.b e) (h_step_hyp_22880.b e)
  change _ = _ - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e ⊓ h_step_hyp_22880.b e)
  linarith

private theorem convex_measure_prop_lem_248 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b e ⊔ h_step_hyp_22880.b e).map (matrixDef_770 p e)) ≤ 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 p ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 p) := by
  have := ConvexMeasureNs826.convex_measure_eq_lem_6674 (𝔟.convex_measure_eq_lem_120 p) (h_step_hyp_22880.convex_measure_eq_lem_120 p)
  have := matrix_linear_le_lem_500 (M := M) (sup_le_sup (𝔟.convex_measure_le_lem_4380 p e) (h_step_hyp_22880.convex_measure_le_lem_4380 p e))
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  rw [convex_measure_ne_zero_lem_90 _ hp, convex_measure_ne_zero_lem_90 _ hp] at *
  linarith
private theorem convex_measure_prop_lem_1218 (𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M) (s : OnePoint K) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.b e ⊔ h_step_hyp_22880.b e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 :=
  (convex_measure_prop_lem_248 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s) e).trans (by linarith [convex_measure_le_lem_3798 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s)])
theorem ConvexMeasureNs128.convex_measure_prop_lem_8 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).ConvexMeasureNs128 := by
  refine ⟨𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_612 (Eventually.of_forall fun s => convex_measure_prop_lem_1218 𝔟
      h_step_hyp_22880 s e)
  have := convex_measure_eq_lem_5290 𝔟 h_step_hyp_22880 e
  have := h.finrank_le_of_submodule_lem_26 e
  have := h'.finrank_le_of_submodule_lem_26 e
  dsimp only
  linarith

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_32 {a : ConvexMeasureNs1988 M} (h : a.ConvexMeasureNs82) (ρ C : ℝ) (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 (a e)) :
    (gen a h).ConvexMeasureNs128 ∧ (gen a h).artinGaloisDef_56 = ρ ∧ (gen a h).matrix_linear_le_lem_12 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (⨆ e, (a e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 a
  have low : ∀ e : ℕ, e * ρ - C ≤ ConvexMeasureNs826.matrixLinearDef_900 ((gen a h).b e) := fun e => (hlg e).trans (matrix_linear_le_lem_500 (hle e))
  have hrk := convex_measure_eq_lem_1646 low (CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_562 h matrix_linear_eq_of_mvpoly_poly_lem_12)
  obtain ⟨hf, hd⟩ := convex_measure_le_lem_3276 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, CoreArithmeticDirectedNs.combinatorics_graph_prop_lem_1154 h matrix_linear_eq_of_mvpoly_poly_lem_12 hlg⟩

private theorem convex_measure_eq_lem_3810 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).ConvexMeasureNs128 ∧ (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 := by
  obtain ⟨hf, hr, -⟩ := coeff_tot_deg_le_of_mvpoly_poly_lem_32 (𝔟.sat.mul.abs_eq_lem_14 h_step_hyp_22880.sat.mul) _ (𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12)
      (convex_measure_prop_lem_1218 𝔟 h_step_hyp_22880) fun e => by
    have := convex_measure_eq_lem_5290 𝔟 h_step_hyp_22880 e
    have := h.finrank_le_of_submodule_lem_26 e
    have := h'.finrank_le_of_submodule_lem_26 e
    have := (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).log_le_lem_776 e
    linarith
  exact ⟨hf, hr⟩
theorem ConvexMeasureNs128.core_arithmetic_eq_lem_224 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).ConvexMeasureNs128 := (convex_measure_eq_lem_3810 h h').1
theorem convex_measure_le_lem_1330 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) : (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).artinGaloisDef_56 + (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 + h_step_hyp_22880.artinGaloisDef_56 := by
  linarith [(convex_measure_eq_lem_3810 h h').2]
theorem convex_measure_le_lem_1144 : 𝔟 ≤ 𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880 :=
  convex_measure_iff_lem.2 fun e => le_sup_left.trans (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) e)
theorem sum_le_lem_1336 : h_step_hyp_22880 ≤ 𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880 :=
  convex_measure_iff_lem.2 fun e => le_sup_right.trans (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) e)

theorem drop (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) (T : Finset (OnePoint K)) :
    (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).matrix_linear_le_lem_12 + (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).matrix_linear_le_lem_12 + ∑ s ∈ T, (ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56)
      ≤ 𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12 := by
  obtain ⟨q, hq, hL⟩ := CoreArithmeticDirectedNs.coeff_mem_of_poly_card_lem (M := M) T
  have matrix_eq_zero_lem_168 := convex_measure_eq_lem_3810 h h'
  refine le_of_tendsto' ((matrix_eq_zero_lem_168.1.tendsto_prop_of_matrix_lem.add ((h.convex_measure_prop_lem_8 h').tendsto_prop_of_matrix_lem.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ h_step_hyp_22880.b (e + T.card))
  have h2 : ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.b (e + T.card) ⊔ h_step_hyp_22880.b (e + T.card)).tensorLiouvilleDef_10 (matrixCoeffDef_6 q e (e + T.card))) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).b e) :=
    matrix_linear_le_lem_500 (CoreArithmeticDirectedNs.core_arithmetic_le_lem_5246 (a := fun e => 𝔟.b e ⊔ h_step_hyp_22880.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => convex_measure_prop_lem_248 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s) (e + T.card)
  have := convex_measure_eq_lem_5290 𝔟 h_step_hyp_22880 (e + T.card)
  have := h.finrank_le_of_submodule_lem_26 (e + T.card)
  have := h'.finrank_le_of_submodule_lem_26 (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [matrix_eq_zero_lem_168.2]
  push_cast at *
  linarith
theorem tendsto_eq_lem_8 (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    Tendsto (fun s : OnePoint K => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ h_step_hyp_22880.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56) := by
  have := CoreArithmeticDirectedNs.tendsto_prop_of_sum_lem (c := 𝔟.matrix_linear_le_lem_12 + h_step_hyp_22880.matrix_linear_le_lem_12)
      (fun s => sub_nonneg.2 (convex_measure_le_lem_3798 𝔟 h_step_hyp_22880 (convex_measure_ne_zero_lem_80 s)))
    fun T => by linarith [drop h h' T, (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).tendsto_le_lem_40, (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).tendsto_le_lem_40]
  simpa using this.add_const (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56
end

theorem tendsto_le_lem_58 [Infinite K] {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (h : 𝔟.ConvexMeasureNs128) :
    (𝔟.core_arithmetic_le_of_poly_lem_2 d).ConvexMeasureNs128 ∧ (𝔟.core_arithmetic_le_of_poly_lem_2 d).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ (𝔟.core_arithmetic_le_of_poly_lem_2 d).matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12 ∧
      Tendsto (fun s => ConvexMeasureNs2062.convexMeasureDef_34 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))) cofinite (𝓝 0) := by
  have matrix_linear_le_of_abs_lem_2 : ∀ s e, ((d.matrixLinearDef_1292 (Fin e) (𝔟.b e)).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) :=
    fun s e => (d.map_le _ _).trans ((d.matrixLinearDef_1292 Unit).mono (𝔟.convex_measure_le_lem_4380 _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := coeff_tot_deg_le_of_mvpoly_poly_lem_32 (𝔟.sat.mul.core_arithmetic_le_of_poly_lem_2 d) 𝔟.artinGaloisDef_56 𝔟.matrix_linear_le_lem_12
    (fun s e => (matrix_linear_le_lem_500 (matrix_linear_le_of_abs_lem_2 s e)).trans_eq (by rw [d.matrix_linear_eq_lem_8036, convex_measure_ne_zero_lem_90 _ (convex_measure_ne_zero_lem_80 s)]))
    fun e => by have := h.finrank_le_of_submodule_lem_26 e; have := d.matrix_linear_eq_lem_8036 (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => ConvexMeasureNs2062.convex_measure_le_lem_3026 _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.artinGaloisDef_56).const_mul 2)⟩
  have := ConvexMeasureNs826.convex_measure_eq_lem_6674 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) (d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)))
  have : ConvexMeasureNs826.matrixLinearDef_900 (⨆ e, (d.matrixLinearDef_1292 (Fin e) (𝔟.b e)).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤
      ConvexMeasureNs826.matrixLinearDef_900 ((𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s) ⊓ d.matrixLinearDef_1292 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) :=
    matrix_linear_le_lem_500 (le_inf (iSup_mono fun e => CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (hle e)) (iSup_le (matrix_linear_le_of_abs_lem_2 s)))
  have hr' : (𝔟.core_arithmetic_le_of_poly_lem_2 d).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 := hr
  have := (𝔟.core_arithmetic_le_of_poly_lem_2 d).convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 s)
  have := d.matrix_linear_eq_lem_8036 Unit (𝔟.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, ConvexMeasureNs826.convex_measure_eq_lem_1920]
  rw [𝔟.convex_measure_ne_zero_lem_90 (convex_measure_ne_zero_lem_80 s)] at *
  linarith
end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
