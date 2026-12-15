module
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart7

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace CoreArithmeticNs994
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {h_ne_hyp_174 : CoreArithmeticStableNs T ω f} {B : MatrixLinearNs1482 T ω f}

theorem core_arithmetic_prop_lem_1626 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ S ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι, ∀ S' ∈ IsTendstoNeZeroPred2 h_ne_hyp_174 B ι,
    h_ne_hyp_174.Q.rel S S' = ⨆ φ : ℕ, h_ne_hyp_174.Q.rel (S ⊔ S' ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι))
      (S' ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)) := by
  intro S hS S' hS'
  have key : ∀ φ : ℕ, T.rel (h_ne_hyp_174.J ι S ⊔ h_ne_hyp_174.J ι S' ⊔ T.tensorPower (φ : ℝ) (T.o.pow (ι × D)))
      (h_ne_hyp_174.J ι S' ⊔ T.tensorPower (φ : ℝ) (T.o.pow (ι × D))) =
      T.rel (h_ne_hyp_174.J ι (S ⊔ S' ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)))
        (h_ne_hyp_174.J ι (S' ⊔ matrixLinearDef_270 h_ne_hyp_174 (φ : ℝ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι))) := by
    intro φ
    have hu : B.ArtinGaloisNs846 (T.tensorPower (φ : ℝ) (B.u ι)) := MatrixLinearNs1482.ArtinGaloisNs846.tensorPower B B.core_arithmetic_mem_lem_318 (MatrixLinearNs1482.core_arithmetic_eq_lem_15882 B) _
    rw [h_ne_hyp_174.core_arithmetic_eq_lem_650, h_ne_hyp_174.core_arithmetic_eq_lem_650, h_ne_hyp_174.core_arithmetic_eq_lem_650, matrix_linear_eq_lem_11894, B.convex_measure_mem_lem_80]
    simp only [← sup_assoc]
    exact B.core_arithmetic_eq_lem_17320 (MatrixLinearNs1482.ArtinGaloisNs846.abs_eq_lem_14 B (MatrixLinearNs1482.ArtinGaloisNs846.abs_eq_lem_14 B hS.2 hS'.2) hu)
      (MatrixLinearNs1482.ArtinGaloisNs846.abs_eq_lem_14 B hS'.2 hu) _
  rw [h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf S S', T.card_eq_of_matrix_lem_10 (h_ne_hyp_174.J ι S) hS.1 (h_ne_hyp_174.J ι S') hS'.1, ENNReal.mul_iSup]
  refine iSup_congr fun φ => ?_
  rw [h_ne_hyp_174.tensor_liouville_eq_of_matrix_lem_4 hf, key φ]

theorem tendsto_mem_lem_10 (hf : 0 < f) {ι : Type} [Fintype ι] : ∀ A ∈ matrixLinearDef_298 h_ne_hyp_174 B ι, Tendsto (fun φ : ℝ =>
    h_ne_hyp_174.Q.rel A (matrixLinearDef_270 h_ne_hyp_174 (-φ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)) + h_ne_hyp_174.Q.rel (matrixLinearDef_270 h_ne_hyp_174 φ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)) A) atTop (𝓝 0) := by
  intro A hA
  have hXC : h_ne_hyp_174.J ι A ∈ T.C (ι × D) := hA.1.1
  have hXI : B.ArtinGaloisNs846 (h_ne_hyp_174.J ι A) := hA.1.2
  have hZC : h_ne_hyp_174.J ι A ⊔ B.u' ι ∈ T.C (ι × D) := (T.C _).sup_mem hXC B.core_arithmetic_mem_lem_544
  have h_mem_hyp_2318 : h_ne_hyp_174.J ι A ⊔ B.u' ι ∈ T.L (ι × D) := by
    rw [Closed2.convex_measure_iff_lem_172 hZC, ← B.sup ι]
    refine ne_top_of_le_ne_top ?_ (core_arithmetic_le_lem_2424 _ _ _)
    rw [T.convex_measure_eq_zero_lem_766 (le_sup_right : B.u' ι ≤ h_ne_hyp_174.J ι A ⊔ B.u' ι), add_zero]
    exact ne_top_of_le_ne_top hA.2 (core_arithmetic_le_lem_2124 _ le_sup_left)
  have h2 : Tendsto (fun φ : ℝ => T.rel (T.tensorPower φ (B.u ι)) (h_ne_hyp_174.J ι A)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails _ h_mem_hyp_2318)
      (fun _ => zero_le) (fun φ => ?_)
    show T.rel (T.tensorPower φ (B.u ι)) (h_ne_hyp_174.J ι A) ≤ _
    calc T.rel (T.tensorPower φ (B.u ι)) (h_ne_hyp_174.J ι A)
        = T.rel (T.tensorPower φ (B.u ι) ⊔ T.tensorPower 0 (B.u' ι)) (h_ne_hyp_174.J ι A ⊔ T.tensorPower 0 (B.u' ι)) :=
          (B.core_arithmetic_eq_lem_17320 (MatrixLinearNs1482.ArtinGaloisNs846.tensorPower B B.core_arithmetic_mem_lem_318 (MatrixLinearNs1482.core_arithmetic_eq_lem_15882 B) φ) hXI 0).symm
      _ = T.rel (T.tensorPower φ (B.u ι)) (h_ne_hyp_174.J ι A ⊔ B.u' ι) := by
          rw [Closed2.convex_measure_mem_lem_46 B.core_arithmetic_mem_lem_544, core_arithmetic_le_lem_5056 _ le_sup_right]
      _ ≤ T.rel (T.tensorPower φ (T.o.pow (ι × D))) (h_ne_hyp_174.J ι A ⊔ B.u' ι) := by
          apply core_arithmetic_le_lem_4302
          rw [B.convex_measure_mem_lem_80]
          exact le_sup_left
      _ ≤ _ := le_add_self
  have h1 : Tendsto (fun φ : ℝ => T.rel (h_ne_hyp_174.J ι A) (T.tensorPower (-φ) (B.u ι))) atTop (𝓝 0) := hXI
  have e1 := h_ne_hyp_174.tendsto_eq_lem_432 hf (fun _ : ℝ => A) (fun φ : ℝ => matrixLinearDef_270 h_ne_hyp_174 (-φ) ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι))
    (by simpa only [matrix_linear_eq_lem_11894] using h1)
  have e2 := h_ne_hyp_174.tendsto_eq_lem_432 hf (fun φ : ℝ => matrixLinearDef_270 h_ne_hyp_174 φ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow ι)) (fun _ : ℝ => A)
    (by simpa only [matrix_linear_eq_lem_11894] using h2)
  simpa only [add_zero] using e1.add e2

end CoreArithmeticNs994

end AnalyticZeroFree.Field
