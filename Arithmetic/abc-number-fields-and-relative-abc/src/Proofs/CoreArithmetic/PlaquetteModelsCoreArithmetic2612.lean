module

public import Proofs.CoreArithmetic.PlaquetteModelsConvexMeasure52
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticLePart3
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticLePart3
import Proofs.CoreArithmetic.CoreArithmeticNs24CoreArithmeticLePart2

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

private lemma core_arithmetic_exists_lem_266 (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem submoduleSubmoduleDef (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ IsCoreArithmeticLePred120 x c c₂ C := by
  obtain ⟨l, convexMeasureDef_642, injSumDef_2⟩ := CoreArithmeticNs24.core_arithmetic_le_lem_4498
  obtain ⟨x, j, hj, hx⟩ := CoreArithmeticNs24.core_arithmetic_le_lem_6756 e l
  obtain ⟨C₁, tr⟩ := @transfer Val.witt_subspace_exists_lem_2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @core_arithmetic_exists_lem_202 Val.witt_subspace_exists_lem_2 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V MatrixLinearNs718 T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, convex_measure_prop_lem_1812, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ i W W' N k τ w p
    i0 core_arithmetic_le_lem_4728 hN hk hw normSumDef_16 h_norm_hyp_120 hW h_le_hyp_8788 h_eq_hyp_5880 core_arithmetic_eq_lem_15176 hc pb Q J WittSubspaceNs754 Kv _ _ _ _ hQ matrix_eq_zero_lem_168 h_step_hyp_13734 h_step_hyp_18030
  have h_step_hyp_22614 : E ≤ C := by omega
  have h_step_hyp_60436 : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ h_step_hyp_22614).trans hw
  have abelianHeightsDef_260 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at h_step_hyp_60436; omega
  have complexAnalyticDef_38 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have WittSubspaceWeightNs10 : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at h_eq_hyp_5880; omega
  have h_log_le_hyp_870 : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have h_norm_le_hyp_174 : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ WittSubspaceWeightNs10).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_le_hyp_8788)
  have h_step_hyp_23234 : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans h_norm_le_hyp_174)
  have h_step_hyp_47464 : C ≤ 2 ^ T * W * N :=
    h_log_le_hyp_870.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ WittSubspaceWeightNs10))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ core_arithmetic_eq_lem_15176).trans_eq (by ring)
  have ws : w ≤ K * w * matrixLinearDef_900 w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold matrixLinearDef_900; positivity))
  have convexMeasureDef_116 := fun i' x' a b c => hφ V MatrixLinearNs718.D i' w x' (convex_measure_prop_lem_1812 i' a b) matrix_linear_eq_lem_662 normSumDef_16 h_norm_hyp_120 c
  have HI := ins V MatrixLinearNs718.D i _ w _ (CoreArithmeticNs24.core_arithmetic_eq_lem_23124 (core_arithmetic_eq_lem_6366 (convexMeasureDef_116 i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V MatrixLinearNs718.D (i + 1) _ x' w _ a (core_arithmetic_prop_lem_166 (convexMeasureDef_116 (i + 1) x' (by omega) (by omega) a) a ws)
  have convex_measure_eq_zero_lem_160 := CoreArithmeticNs24.core_arithmetic_prop_lem_1452 (K := K) (by omega) (show 1 ≤ w by omega) h_step_hyp_47464
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 matrix_linear_eq_lem_9940
  have step := CoreArithmeticNs24.core_arithmetic_exists_lem_400 HI (hF.core_arithmetic_prop_lem_12 i0 (by omega) core_arithmetic_le_lem_4728) Q J WittSubspaceNs754 hQ matrix_eq_zero_lem_168 hN h_step_hyp_13734 hk (by omega) (by omega) h_step_hyp_60436
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_step_hyp_22614) h_le_hyp_8788)
    (CoreArithmeticNs24.core_arithmetic_eq_lem_7872 convex_measure_eq_zero_lem_160 (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ h_step_hyp_22614)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => injSumDef_2 Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) h_norm_le_hyp_174 (by omega) h_eq_hyp_5880 abelianHeightsDef_260 complexAnalyticDef_38 (by omega) hc pb
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := CoreArithmeticNs24.core_arithmetic_eq_lem_10632 (U := C * K * (W * N * w) * matrixLinearDef_900 w) matrix_linear_eq_lem_12938 (by omega) ws
    (CoreArithmeticNs24.sqrt_norm_sum_le_lem (by omega) hW (by omega) h_eq_hyp_5880) (by ring)
  refine CoreArithmeticNs24.core_arithmetic_prop_lem_852 (CoreArithmeticNs24.core_arithmetic_prop_lem_3016 (by simpa using h_step_hyp_18030) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (core_arithmetic_exists_lem_266 ..)) (Nat.add_le_add_right mvpoly_poly_eq_lem_1986 p.cm)
  · exact le_trans (le_of_eq (core_arithmetic_exists_lem_266 ..)) (Nat.add_le_add_right polynomial_rings_eq_lem_4406 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end PlacedTensorLiouville.PlaquetteModels
