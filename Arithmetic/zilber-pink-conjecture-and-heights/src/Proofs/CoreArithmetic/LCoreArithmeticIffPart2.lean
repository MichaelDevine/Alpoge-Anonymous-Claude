import Proofs.MatrixLinear.LCoreArithmeticNs1650
import Proofs.CoreArithmetic.LPolynomialRingsEq
import Proofs.MatrixLinear.LieMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem core_arithmetic_iff_lem_818 : b ∈ Lie.pp L y ↔ MatrixLinearNs2128 L y b := by
  rw [matrix_linear_iff_lem_1210, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem MatrixLinearNs2470.core_arithmetic_eq_lem_16290 {κ : Type} [Fintype κ] (o : MatrixLinearNs2470 L y e) (σ : κ ≃ ι) : MatrixLinearNs2470 L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.polynomialRingsDef_124 _ _).1, fun d => (o.polynomialRingsDef_124 _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.IsCombinatoricsGraphLtPred14 (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem core_arithmetic_mem_lem_860 [DecidableEq ι] (i : ι) : CoreArithmeticNs1650 L y e (Pi.single i 1) = sumDef L y (e i) := by
  rw [CoreArithmeticNs1650, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ matrix_linear_nonempty_lem_12 L) (o : MatrixLinearNs2470 L y e)
include h o
theorem MatrixLinearNs2470.core_arithmetic_eq_zero_lem_634 (i : ι) : ad L ℝ (sumDef L y (e i)) *ᵥ matrixDef_210 L y *ᵥ e i = -(matrixDef_210 L y *ᵥ e i) :=
  ((sum_exists_lem_280 h _).norm_le_of_matrix_abs_lem_2 h ((o.coreArithmeticDef_42 i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem MatrixLinearNs2470.core_arithmetic_eq_zero_lem_932 {i j : ι} (d : i ≠ j) : ad L ℝ (sumDef L y (e i)) *ᵥ matrixDef_210 L y *ᵥ e j = 0 :=
  ((sum_exists_lem_280 h _).norm_le_of_matrix_abs_lem_2 h ((o.IsCoreArithmeticLePred4 d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem MatrixLinearNs2470.core_arithmetic_eq_lem_17634 (i : ι) : ad L ℝ (sumDef L y (e i)) *ᵥ y = e i - matrixDef_210 L y *ᵥ e i := by
  classical
  have := o.tensorLiouvilleDef_12 h (Pi.single i 1)
  rw [core_arithmetic_mem_lem_860, zero_smul, sumDef_200, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.IsCoreArithmeticLePred4 d.symm, o.core_arithmetic_eq_zero_lem_932 h d.symm, add_zero]) (by simp),
    mulVec_add, o.coreArithmeticDef_42, o.core_arithmetic_eq_zero_lem_634 h, sub_eq_add_neg]
theorem MatrixLinearNs2470.core_arithmetic_eq_lem_16434 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (CoreArithmeticNs1650 L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else matrixDef_210 L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then matrixDef_210 L y *ᵥ e i else e i
  have sum_eq_lem_1946 := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (core_arithmetic_exists_lem_1350 (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • CoreArithmeticNs1650 L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [sum_eq_lem_2168 fun i j d => ?_, CoreArithmeticNs1650, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, sumDef]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, matrix_eq_lem_1910]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.polynomialRingsDef_124 i j).2 d, (o.polynomialRingsDef_124 i j).1, by rw [← (matrix_linear_eq_lem_8440 h.1).matrix_linear_le_of_matrix_lem_2, (o.polynomialRingsDef_124 i j).1, mulVec_zero],
        by rw [matrix_eq_lem_1910, (o.polynomialRingsDef_124 j i).2 d.symm, neg_zero]]
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.coreArithmeticDef_20 h, a]; module
    · rw [o.matrix_linear_mem_lem_16, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.witt_subspace_exists_lem_2 h _ _ sum_eq_lem_1946.symm
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.matrix_linear_mem_lem_16, a]; module
    · rw [o.coreArithmeticDef_20 h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.witt_subspace_exists_lem_2 h _ _ sum_eq_lem_1946
  · rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, k]; module
theorem MatrixLinearNs2470.core_arithmetic_eq_zero_lem_332 {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (CoreArithmeticNs1650 L y e ε) * (ad L ℝ (CoreArithmeticNs1650 L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (CoreArithmeticNs1650 L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) ((matrix_linear_eq_lem_6326 (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.core_arithmetic_eq_lem_16434 h t k d
    have matrix_linear_mem_lem_1776 : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have matrix_linear_ne_zero_lem_38 : -2 ≤ z := by exact_mod_cast (by linarith [o.suppSumProdDef h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem core_arithmetic_eq_lem_10876 : Lie.MvpolyPolyCoeffStruct60 := by
  intro n L y h b hb
  have p := core_arithmetic_iff_lem_818.1 hb
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.core_arithmetic_eq_lem_16290 T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have matrix_linear_le_lem_2088 := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 matrix_linear_le_lem_2088
  have he := fun a => c.matrix_linear_lt_lem_158 (τ a) y
  refine ⟨_, τ, fun a => sumDef L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(matrix_linear_le_lem_2088 a).1, fun z => (matrix_linear_le_lem_2088 a).2 ?_, core_arithmetic_iff_lem_818.2 (sum_exists_lem_280 h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.coreArithmeticDef_42 a, z, sum_eq_zero_lem_176, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.core_arithmetic_eq_lem_17634 h, mulVec_sub, o.coreArithmeticDef_42, o.core_arithmetic_eq_zero_lem_634 h, mulVec_sub, mulVec_neg, o.coreArithmeticDef_42,
      o.core_arithmetic_eq_zero_lem_634 h, neg_neg]
  · have := o.complexAnalyticDef_2 h (Pi.single a 1) (Pi.single a' 1)
    rwa [core_arithmetic_mem_lem_860, core_arithmetic_mem_lem_860] at this
  · rw [Lie.matrix_linear_le_of_matrix_lem_2, Lie.matrix_linear_le_of_matrix_lem_2, o.core_arithmetic_eq_lem_17634 h, mulVec_sub, o.IsCoreArithmeticLePred4 d, o.core_arithmetic_eq_zero_lem_932 h d, sub_self]
  · have := o.core_arithmetic_eq_zero_lem_332 h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [CoreArithmeticNs1650, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := matrix_linear_lt_lem_284 (matrix_linear_eq_lem_5762 h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (matrix_linear_le_lem_2088 a).2
    nlinarith [(matrix_linear_le_lem_2088 a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.norm_le_of_matrix_abs_lem_2 a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (matrix_linear_le_lem_2088 i).1).trans_lt (m i)
      have linear_recurrence_eq_lem_486 := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have linear_recurrence_eq_lem_500 := o.suppSumProdDef h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (matrix_linear_le_lem_2088 a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, matrix_eq_lem_1910]
      exact c.artin_galois_exists_of_submodule_lem (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end PureShimura.L
