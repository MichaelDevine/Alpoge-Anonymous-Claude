module
public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure52Part2
public import Proofs.CombinatoricsGraph.PlaquetteModelsCoreArithmeticLePart2
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticLePart5
import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticLePart4

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def coreArithmeticDef_2612 (x C K v w : ℕ) : CoreArithmeticNs3738 := ⟨3, C * K * v * matrixLinearDef_900 w, C * K * v * matrixLinearDef_900 w, 0, x * v⟩

def IsCoreArithmeticLePred120 (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (MatrixLinearNs718 : Frame) (T h i₀ i₁ v₀ K n : ℕ), IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : CoreArithmeticNs3738), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    ArtinGaloisNs42 MatrixLinearNs718 T h (i + 3) p W' (c₂ * N) (τ + C) w → ArtinGaloisNs42 MatrixLinearNs718 T h i (coreArithmeticDef_2612 x C K (W * N * w) w + p) W N τ (x * w)

private lemma core_arithmetic_exists_lem_266 (a b c : ℕ) : a + (b + c) = a + c + b := by
  omega

theorem submoduleSubmoduleDef (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ IsCoreArithmeticLePred120 x c c₂ C := by
  obtain ⟨l, hl, IdealPrimeStruct52⟩ := CoreArithmeticNs24.core_arithmetic_le_lem_4498
  obtain ⟨x, j, hxj, hx⟩ := CoreArithmeticNs24.core_arithmetic_le_lem_6756 e l
  obtain ⟨C₁, ComplexAnalyticNs108⟩ := @transfer Val.witt_subspace_exists_lem_2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, HI⟩ := @core_arithmetic_exists_lem_202 Val.witt_subspace_exists_lem_2 x C₁
  obtain ⟨C, val_fld_5610, val_fld_1540, val_fld_1626⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + (C₂ + 1) ≤ C ∧
      400000 * (C₂ + 1 + 2) + (C₂ + 1) * (2 * (1000 * (x + 3) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have val_fld_1682 : 1 ≤ l ^ 2 * (j + 1) ^ 5 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 ≤ l * (j + 1) * 2 ^ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨x, 64 * l ^ 2 * (j + 1) ^ 5, l * (j + 1) * 2 ^ j * 64, C,
    (by norm_num : 2 ≤ 64 * 1).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 64 val_fld_1682), hx,
    (by norm_num : 2 ≤ 1 * 64).trans (Nat.mul_le_mul_right 64 polynomial_rings_mem_of_mvpoly_poly_lem_170),
    val_fld_5610.trans Nat.lt_two_pow_self.le, by omega, ?_⟩
  intro V MatrixLinearNs718 T h i₀ i₁ v₀ K n ConvexMeasureNs1330 i W W' N k τ w p hi₀ hi₁ h_le_hyp_9864 h_step_hyp_41374 h_le_hyp_8244 h_step_hyp_41738 h_le_hyp_4810 hW h_step_hyp_43998 h_le_hyp_10528 hv₀ h_step_hyp_42952 HP
  obtain ⟨h_finite_hyp_214, hΔ, h_eq_hyp_7790, core_arithmetic_le_lem_1142, h_le_hyp_8126, hK0, C₀, C₀', β, φ, h_step_hyp_55370, h_mem_hyp_342, h1, h2, h3, hD⟩ := ConvexMeasureNs1330
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero (by rintro rfl; simp at h_le_hyp_10528; omega)
  have val_fld_2744 : W ≤ 2 ^ T := le_trans (calc W = 1 * (W * 1) := by ring
    _ ≤ C * (W * N) := by gcongr; omega) h_step_hyp_43998
  have val_fld_6406 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right (by norm_num)).1 (hW.trans val_fld_2744)
  have h_log_le_hyp_870 : C ≤ W := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW)
  have hw1 : 1 ≤ w := by omega
  have hlg : 1 ≤ matrixLinearDef_900 w := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hws : w ≤ K * w * matrixLinearDef_900 w := calc w = 1 * w * 1 := by ring
    _ ≤ K * w * matrixLinearDef_900 w := by gcongr; omega
  have hQ : ∀ i', i₀ ≤ i' → i' < i₁ → ∀ x' ≤ x + 1, CoreArithmeticNs2110 MatrixLinearNs718.D i' (tensorLiouvilleDef_116 K (x + 1) C₀ C₀' β w) x' w (K * w * matrixLinearDef_900 w) :=
    fun i' a b x' hx' => h_step_hyp_55370.2 V MatrixLinearNs718.D i' w x' (h_mem_hyp_342 i' a b) hD h_step_hyp_41738 h_le_hyp_4810 hx'
  have hI := HI V MatrixLinearNs718.D i _ w _
    (CoreArithmeticNs24.core_arithmetic_eq_lem_23124 (core_arithmetic_eq_lem_6366 (hQ i hi₀ (by omega) x (by omega)) hws) (by gcongr; omega))
    fun x' hx' => ComplexAnalyticNs108 V MatrixLinearNs718.D (i + 1) _ x' w _ hx' (core_arithmetic_prop_lem_166 (hQ (i + 1) (by omega) (by omega) x' hx') hx' hws)
  have h_step_hyp_60436 : (C₂ + 1) * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_le_hyp_8244
  have h_dvd_hyp_98 : 8 * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ (by omega)).trans h_le_hyp_8244
  have h_step_hyp_22412 : τ + C₂ + 1 ≤ w := by
    have := Nat.le_mul_of_pos_left τ (show 0 < C by omega)
    rw [Nat.mul_succ] at h_le_hyp_8244; omega
  have h_step_hyp_47464 : C ≤ 2 ^ T * W * N := h_log_le_hyp_870.trans (calc W = 1 * W * 1 := by ring
    _ ≤ 2 ^ T * W * N := by gcongr; exact Nat.one_le_two_pow)
  have h_step_hyp_20162 := CoreArithmeticNs24.core_arithmetic_prop_lem_1452 (K := K) (β := β) (by omega) hw1 h_step_hyp_47464
    (h1.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C₀ hv₀)) (by ring))) h2 h3
  have matrixLinearDef_962 := CoreArithmeticNs24.core_arithmetic_eq_lem_10632 (U := C * K * (W * N * w) * matrixLinearDef_900 w) val_fld_1626 hw1 hws
    (CoreArithmeticNs24.sqrt_norm_sum_le_lem (by omega) hW (by omega) h_le_hyp_10528) (by ring)
  intro Q J WittSubspaceNs754 Kv _ _ _ _ matrix_linear_eq_lem_12664 h_mem_hyp_1720 h_step_hyp_13734 h_step_hyp_18030
  have H := CoreArithmeticNs24.core_arithmetic_exists_lem_400 (E := C₂ + 1) (σ := 2 ^ T * W * N / (8 * (x + 2))) hI
    (h_finite_hyp_214.core_arithmetic_prop_lem_12 hi₀ (by omega) hi₁) Q J WittSubspaceNs754 matrix_linear_eq_lem_12664 h_mem_hyp_1720 h_le_hyp_9864 h_step_hyp_13734 h_step_hyp_41374 (by omega) (by omega) h_step_hyp_60436
    (le_of_eq_of_le (by ring) ((Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega)).trans h_step_hyp_43998))
    (CoreArithmeticNs24.core_arithmetic_eq_lem_7872 h_step_hyp_20162 (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ (show C₂ + 1 ≤ C by omega))))
    (Nat.mul_div_le _ _) (hΔ.trans (le_of_le_of_eq (Nat.mul_le_mul_right _ hv₀) (by ring))) le_rfl
    fun J' _ hJ' => IdealPrimeStruct52 (i := i + 3) (τ := τ + C₂) (p := p) Q J' matrix_linear_eq_lem_12664
      (hJ'.trans (Nat.mul_le_mul_right N hxj)) h_le_hyp_9864 ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hW) val_fld_2744
      (by omega) h_le_hyp_10528 h_step_hyp_22412 (by omega) (by omega) h_step_hyp_42952 HP
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_3016 (by simpa using h_step_hyp_18030) (CoreArithmeticNs24.core_arithmetic_prop_lem_852 H (core_arithmetic_exists_lem_266 3 p.tensor_liouville_eq_lem 0) ?_ ?_
    (show 0 + (p.α + 0) ≤ 0 + p.α by omega) ?_)
  · exact (core_arithmetic_exists_lem_266 _ _ _).trans_le (Nat.add_le_add_right matrixLinearDef_962.1 _)
  · exact (core_arithmetic_exists_lem_266 _ _ _).trans_le (Nat.add_le_add_right matrixLinearDef_962.2 _)
  · exact le_of_eq (show W * (N * (x * w)) + (p.S + 0) = x * (W * N * w) + p.S by ring)

end
end PlacedTensorLiouville.PlaquetteModels
