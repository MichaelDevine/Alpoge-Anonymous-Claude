module

public import Proofs.ConvexMeasure.ConvexMeasureNs830PosConvexMeasureEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic210Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart27
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730 ConvexMeasureNs1874
variable {ι : Type} (𝒢 : ι → ConvexMeasureNs34 a) {X : ConvexMeasureNs34 a}
structure ConvexMeasureNs98 {η ε : ℝ} (Φ : TensorLiouvilleUltraNs X η) (Φ' : TensorLiouvilleUltraNs X ε) (D : ConvexMeasureNs826.ConvexMeasureNs2184 M M) : Prop where
  H₀ : Φ'.H₀ = D.convexMeasureDef_370 Φ.H₀
  fix : ∀ x, (∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 x) → D.convexMeasureDef_370 x = x
  schemes_curves_eq_lem_248 : ∀ δ, Φ.CoreArithmeticNs50 δ → Φ'.CoreArithmeticNs50 δ
variable {𝒢}
namespace ConvexMeasureNs98
variable {η η' ε : ℝ} {Φ : TensorLiouvilleUltraNs X η} {Φ₁ : TensorLiouvilleUltraNs X η'} {Φ' : TensorLiouvilleUltraNs X ε} {D D' : ConvexMeasureNs826.ConvexMeasureNs2184 M M}
theorem core_arithmetic_eq_lem_114 (Φ : TensorLiouvilleUltraNs X η) : ConvexMeasureNs98 𝒢 Φ Φ (ConvexMeasureNs142.core_arithmetic_eq_lem_114 a).core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184 :=
  ⟨rfl, fun _ _ => rfl, fun _ => id⟩
theorem trans (h : ConvexMeasureNs98 𝒢 Φ Φ₁ D) (h' : ConvexMeasureNs98 𝒢 Φ₁ Φ' D') : ConvexMeasureNs98 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀]; rfl
  fix x hx := by rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_7254, h.fix x hx, h'.fix x hx]
  schemes_curves_eq_lem_248 δ hs := h'.schemes_curves_eq_lem_248 δ (h.schemes_curves_eq_lem_248 δ hs)
variable (h : ConvexMeasureNs98 𝒢 Φ Φ' D)
include h
theorem convex_measure_iff_lem_230 {x : M.F} (hx : ∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 x) (y : M.F) : tensorLiouvilleDef_126 y x ≤ tensorLiouvilleDef_126 (D.convexMeasureDef_370 y) x := by
  simpa only [h.fix x hx] using convex_measure_le_lem_2206 D y x
theorem abelian_heights_le_lem_270 {x x' : M.F} (hx : ∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 x ∧ (𝒢 i).IsMatrixLinearEqPred1266 0 x') :
    defect x x' Φ'.H₀ ≤ defect x x' Φ.H₀ := by
  rw [defect, defect, h.H₀]
  linarith [h.convex_measure_iff_lem_230 (fun i => (hx i).1) Φ.H₀, h.convex_measure_iff_lem_230 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, ConvexMeasureNs92 X (𝒢 i)) (hV : defect X.V X.V' Φ.H₀ ≤ 0) :
    Φ'.sig = D.convexMeasureDef_370 Φ.sig := by
  have polynomial_rings_eq_lem_1896 : D.convexMeasureDef_370 X.V' = X.V' := h.fix _ fun i => (convex_measure_le_lem_1322 (hc i)).2
  have h₁ := h.convex_measure_iff_lem_230 (fun i => (convex_measure_le_lem_1322 (hc i)).1) Φ.H₀
  have h₂ := X.matrix_linear_ne_zero_lem_712.convex_measure_iff_lem_230 (D.convexMeasureDef_370 Φ.H₀)
  rw [TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.sig, h.H₀, convex_measure_eq_lem_5672 D, convex_measure_eq_lem_6384, polynomial_rings_eq_lem_1896]
  rw [convex_measure_eq_lem_6384, polynomial_rings_eq_lem_1896, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]
  rw [defect] at hV
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end ConvexMeasureNs98
variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hc : ∀ i, ConvexMeasureNs92 X (𝒢 i))
include hM hc
theorem convex_measure_exists_lem_252 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : TensorLiouvilleUltraNs X η,
    ∃ (Φ' : TensorLiouvilleUltraNs X ε) (D : ConvexMeasureNs826.ConvexMeasureNs2184 M M),
      ConvexMeasureNs98 𝒢 Φ Φ' D ∧ defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := TensorLiouvilleUltraNs.deriv_exists_of_mvpoly_poly_lem_14 hM X hε
  have hB : 0 < norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + 1 := by linarith [convex_measure_eq_zero_lem_728 X.convexMeasureDef_654]
  have lim := (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 ((𝒢 i).f 0)).add ((tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop (2 : ℝ))
  rw [add_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (eventually_le_nhds (div_pos (half_pos hδ) hB))).exists
  have coreArithmeticDef_826 := convex_measure_prop_lem_1804 hM (𝒢 i) n (θ := 0) (by simp) n
  generalize convexMeasureDef_230 p (𝒢 i).matrix_linear_eq_lem_3368 n 0 n = c at coreArithmeticDef_826
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, hs⟩ := cut Φ _ coreArithmeticDef_826.inv fun k hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    exacts [⟨coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (hc i).1, coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (hc i).2.1⟩,
      ⟨coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (hc i).2.2.1, coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (hc i).2.2.2⟩]
  have e₀ : Φ'.H₀ = _ := hH (e p 0)
  refine ⟨Φ', _, ⟨e₀, fun x hx => convex_measure_eq_lem_5256 _ (coreArithmeticDef_826.polynomial_rings_prop_lem_2038 x (hx i)), hs⟩, ?_⟩
  have key := mul_le_mul hn (show norm_integral_eq_of_measurable_lem Φ.H₀ ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + η + 1 by linarith [convex_measure_le_lem_2946 Φ])
    (convex_measure_eq_zero_lem_728 _) (div_pos (half_pos hδ) hB).le
  rw [div_mul_cancel₀ _ hB.ne'] at key
  rw [e₀]
  refine (coreArithmeticDef_826.abelian_heights_le_lem_270 (y := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 Φ.H₀) fun _ => c.convex_measure_eq_lem_4312 _).trans ?_
  rw [convex_measure_eq_lem_2442]
  linarith
theorem convex_measure_exists_lem_444 (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ}
    (hε : 0 < ε) : ∃ η > 0, ∀ Φ : TensorLiouvilleUltraNs X η, ∃ (Φ' : TensorLiouvilleUltraNs X ε) (D : ConvexMeasureNs826.ConvexMeasureNs2184 M M), ConvexMeasureNs98 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, ConvexMeasureNs98.core_arithmetic_eq_lem_114 Φ, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨η₁, hη₁, one⟩ := convex_measure_exists_lem_252 hM hc i hε hδ
    obtain ⟨η, hη, abs_ne_zero_lem_284⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, hD, hs⟩ := abs_ne_zero_lem_284 Φ
    obtain ⟨Φ', D', hD', hi⟩ := one Φ₁
    refine ⟨Φ', _, hD.trans hD', (Finset.forall_mem_insert _ _ _).2 ⟨hi, fun k hk => ?_⟩⟩
    exact (hD'.abelian_heights_le_lem_270 fun m => ⟨(h k m).1, (h k m).2.1⟩).trans (hs k hk)
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
