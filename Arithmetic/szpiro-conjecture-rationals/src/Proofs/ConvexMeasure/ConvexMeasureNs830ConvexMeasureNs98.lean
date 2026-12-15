module

public import Proofs.ConvexMeasure.ConvexMeasureNs830PosConvexMeasureEq
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic210
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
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
theorem core_arithmetic_eq_lem_114 (Φ : TensorLiouvilleUltraNs X η) : ConvexMeasureNs98 𝒢 Φ Φ (ConvexMeasureNs142.core_arithmetic_eq_lem_114 a).core_arithmetic_le_of_poly_lem_2.toConvexMeasureNs2184 := ⟨rfl, fun _ _ => rfl, fun _ h => h⟩
theorem trans (h : ConvexMeasureNs98 𝒢 Φ Φ₁ D) (h' : ConvexMeasureNs98 𝒢 Φ₁ Φ' D') : ConvexMeasureNs98 𝒢 Φ Φ' (D'.comp D) where
  H₀ := by rw [h'.H₀, h.H₀, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_7254]
  fix x hx := by rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_7254, h.fix x hx, h'.fix x hx]
  schemes_curves_eq_lem_248 δ hδ := h'.schemes_curves_eq_lem_248 δ (h.schemes_curves_eq_lem_248 δ hδ)
variable (h : ConvexMeasureNs98 𝒢 Φ Φ' D)
include h
theorem convex_measure_iff_lem_230 {x : M.F} (hx : ∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 x) (y : M.F) : tensorLiouvilleDef_126 y x ≤ tensorLiouvilleDef_126 (D.convexMeasureDef_370 y) x := by
  simpa only [h.fix x hx] using convex_measure_le_lem_2206 D y x
theorem abelian_heights_le_lem_270 {x x' : M.F} (hx : ∀ i, (𝒢 i).IsMatrixLinearEqPred1266 0 x ∧ (𝒢 i).IsMatrixLinearEqPred1266 0 x') :
    defect x x' Φ'.H₀ ≤ defect x x' Φ.H₀ := by
  rw [defect, defect, h.H₀]
  linarith [h.convex_measure_iff_lem_230 (fun i => (hx i).1) Φ.H₀, h.convex_measure_iff_lem_230 (fun i => (hx i).2) Φ.H₀]
theorem sig (hc : ∀ i, ConvexMeasureNs92 X (𝒢 i)) (hV : defect X.V X.V' Φ.H₀ ≤ 0) : Φ'.sig = D.convexMeasureDef_370 Φ.sig := by
  have V := h.fix X.V fun i => (convex_measure_le_lem_1322 (hc i)).1
  have V' := h.fix X.V' fun i => (convex_measure_le_lem_1322 (hc i)).2
  have abs_le_lem_984 := convex_measure_eq_lem_402 D (by rw [V, V']; exact X.matrix_linear_ne_zero_lem_712) (X.matrix_linear_ne_zero_lem_712.matrix_linear_prop_lem_2440 (neg_nonpos.1 hV))
  rw [TensorLiouvilleUltraNs.sig, TensorLiouvilleUltraNs.sig, convex_measure_eq_lem_5672 D (by rw [convex_measure_eq_lem_6384, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, abs_le_lem_984.2.2]), convex_measure_eq_lem_6384, V',
    h.H₀]
end ConvexMeasureNs98

variable [IsAlgClosed K] (hM : M.mass_2 = 1) (hc : ∀ i, ConvexMeasureNs92 X (𝒢 i))
include hM hc
theorem convex_measure_exists_lem_252 (i : ι) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∃ η > 0, ∀ Φ : TensorLiouvilleUltraNs X η,
    ∃ (Φ' : TensorLiouvilleUltraNs X ε) (D : ConvexMeasureNs826.ConvexMeasureNs2184 M M), ConvexMeasureNs98 𝒢 Φ Φ' D ∧ defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  obtain ⟨η, hη, cut⟩ := TensorLiouvilleUltraNs.deriv_exists_of_mvpoly_poly_lem_14 hM X hε
  obtain ⟨κ, small, hκ⟩ := ((convex_measure_eventually_of_cont_lem (E := fun κ => 2 * κ * (norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + ε)) (by fun_prop) (by simp)
    hδ).and self_mem_nhdsWithin).exists
  have hκ : 0 < κ := hκ
  have IsConvexMeasureLePred64 : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j, hj⟩ := (IsConvexMeasureLePred64.eventually (eventually_le_nhds (half_pos hκ))).exists
  obtain ⟨ϱ, h_lt_hyp_82⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 ((𝒢 i).f 0)).eventually (eventually_le_nhds (half_pos hκ))).exists
  have coreArithmeticDef_826 := convex_measure_prop_lem_1804 hM (𝒢 i) j (θ := 0) ⟨le_rfl, zero_lt_one⟩ ϱ
  set c := convexMeasureDef_230 p (𝒢 i).matrix_linear_eq_lem_3368 j 0 ϱ
  refine ⟨η, hη, fun Φ => ?_⟩
  obtain ⟨Φ', hH, schemes_curves_eq_lem_248⟩ := cut Φ c coreArithmeticDef_826.inv fun n _ =>
    ⟨coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (abs_eq_lem_776 (hc i) n).1, coreArithmeticDef_826.polynomial_rings_prop_lem_2038 _ (abs_eq_lem_776 (hc i) n).2⟩
  refine ⟨Φ', c.core_arithmetic_le_of_poly_lem_2, ⟨hH _, fun x hx => convex_measure_eq_lem_5256 c (coreArithmeticDef_826.polynomial_rings_prop_lem_2038 x (hx i)), schemes_curves_eq_lem_248⟩, ?_⟩
  have abs_le_lem_984 : FilteredRingGrading.WittSubspacePointsNs4 c.z c.z' Φ'.H₀ := by
    rw [TensorLiouvilleUltraNs.H₀, hH]
    exact fun _ => c.convex_measure_eq_lem_4312 _
  refine (coreArithmeticDef_826.abelian_heights_le_lem_270 abs_le_lem_984).trans (le_trans ?_ small)
  gcongr
  · exact convex_measure_eq_zero_lem_728 _
  · linarith
  · exact convex_measure_le_lem_2946 Φ'
theorem convex_measure_exists_lem_444 (h : ∀ i k, ConvexMeasureNs92 (𝒢 i) (𝒢 k)) {δ : ℝ} (hδ : 0 < δ) (s : Finset ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ Φ : TensorLiouvilleUltraNs X η, ∃ (Φ' : TensorLiouvilleUltraNs X ε) (D : ConvexMeasureNs826.ConvexMeasureNs2184 M M), ConvexMeasureNs98 𝒢 Φ Φ' D ∧
      ∀ i ∈ s, defect ((𝒢 i).f 0) ((𝒢 i).h 0) Φ'.H₀ ≤ δ := by
  induction s using Finset.cons_induction generalizing ε with
  | empty => exact ⟨ε, hε, fun Φ => ⟨Φ, _, .core_arithmetic_eq_lem_114 Φ, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨η₁, hη₁, last⟩ := convex_measure_exists_lem_252 hM hc i hε hδ
    obtain ⟨η, hη, first⟩ := ih hη₁
    refine ⟨η, hη, fun Φ => ?_⟩
    obtain ⟨Φ₁, D, cut, small⟩ := first Φ
    obtain ⟨Φ', D', h_step_hyp_37222, artin_galois_le_of_matrix_prime_lem⟩ := last Φ₁
    refine ⟨Φ', _, cut.trans h_step_hyp_37222, (Finset.forall_mem_cons _ _).2 ⟨artin_galois_le_of_matrix_prime_lem, fun k hk => ?_⟩⟩
    exact (h_step_hyp_37222.abelian_heights_le_lem_270 fun m => abs_eq_lem_776 (h k m) 0).trans (small k hk)

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
