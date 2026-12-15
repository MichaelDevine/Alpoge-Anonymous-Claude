import Proofs.MatrixLinear.MCardStruct150
import Proofs.CombinatoricsGraph.PolynomialRingsNs1818CombinatoricsGraphLe
import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.M.TensorLiouvilleNs172
open PureShimura PureShimura.L Matrix Filter PureShimuraBounds.K

theorem core_arithmetic_eq_lem_19298 {F : ℕ → ℕ} (G : PolynomialRingsNs712 F) : IsPrimeLePred48 (IsCombinatoricsGraphLePred60 F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, abs_lt_lem_418, al, _⟩ hr rR ⟨abelianHeightsDef_526, hm, β, _, _, e, deriv_norm_integral_le_lem_2⟩ t i j
  have b := sd.1
  have := MatrixLinearNs502.coreArithmeticDef_2880 CoreArithmeticNs186.core_arithmetic_eq_lem_4836 b
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 b) D 0 := ⟨sd⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 b) c 0 := ⟨al⟩
  have : LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 b) (D.exp_norm_exists_lem_6 c) 12 := ⟨core_arithmetic_le_lem (coreArithmeticDef_2880 b) 12⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) r 0 := ⟨rR⟩
  have fx : submoduleMatrixMatrixDef_2 δ *ᵥ c = c := (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 δ).mulVecLin .id)).2
    (fun a k => (matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (t.2.1 a k))) abs_lt_lem_418.1.2.2
  have q := Z.PolynomialRingsNs1818.combinatorics_graph_eq_lem_3962 (L := D.L) (submodule_abs_mem_lem_16 hm) ((matrix_eq_lem_2850 δ β).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans matrix_eq_lem_870)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(matrix_linear_mem_lem_2370 D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_14 D.mem).isUnit, one_mulVec]⟩
  have k := (CoreArithmeticNs186.convex_measure_eq_lem_4730 _ ((coreArithmeticDef_2880 b).abs_lt_lem_418 40)).1 (fun s => ∀ u : IsPolynomialRingsEqPred490 D.n ℝ, u ⬝ᵥ D.exp_norm_exists_lem_6 c *ᵥ u = D.exp_norm_exists_lem_6 c j j → |u i| ≤ s) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 b) 40)
    ((eventually_ge_atTop (D.exp_norm_exists_lem_6 c j j * (v ⬝ᵥ matrixMatrixDef_250 D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.PolynomialRingsNs1818.combinatorics_graph_le_lem_1756 (connectedComponentIn_subset _ _ abs_lt_lem_418.1.1) u v
      rw [core_arithmetic_eq_lem_15176, dotProduct_single_one, show u ⬝ᵥ matrixMatrixDef_250 D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 41 : ℕ) := k.trans_eq (congrArg _ ((coreArithmeticDef_2880 b).computable_eq_lem_30 40).symm)
  replace k : |δ i j| ≤ ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (deriv_norm_integral_le_lem_2 i j).1
  have l : (coreArithmeticDef_2880 b).convex_measure_le_lem_54 42 ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_2526 G (j := 42) (n := 99) (by decide) R
  refine Z.PolynomialRingsNs1818.tensor_liouville_eq_of_abs_lem_2 (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 abelianHeightsDef_526) (Nat.cast_le.2 ((absDef (coreArithmeticDef_2880 b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((absDef (coreArithmeticDef_2880 b) (r * (coreArithmeticDef_2880 b).convex_measure_le_lem_54 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end PureShimuraBounds.M.TensorLiouvilleNs172
