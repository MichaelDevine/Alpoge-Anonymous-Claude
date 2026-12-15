module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2612
public import Proofs.CoreArithmetic.PlaquetteModelsAbsEq500
import Proofs.CoreArithmetic.CoreArithmeticNs2988CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs2988CoreArithmetic170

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

def coreArithmeticDef_2342 (C K L v u : ℕ) : CoreArithmeticNs3738 :=
  ⟨3 * L, C * K * L * v * matrixLinearDef_900 u, C * K * L * v * matrixLinearDef_900 u, 0, C * L * v⟩

def MatrixLinearReductionNs (x C C' : ℕ) : Prop := ∀ (V : Val) (MatrixLinearNs718 : Frame) (T h i₀ i₁ v₀ K n : ℕ), IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → ArtinGaloisNs42 MatrixLinearNs718 T h i (coreArithmeticDef_2342 C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem IsConvexMeasureLePred100 {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : IsCoreArithmeticLePred120 x c c₂ C) :
    ∃ C', MatrixLinearReductionNs x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW core_arithmetic_eq_lem_15176 hv₀ hT
  obtain ⟨hF, -, MatrixLinearNs2180, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have exp_eventually_lem_18 : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have IsTendstoNeZeroPred2 : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact exp_eventually_lem_18 _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) core_arithmetic_eq_lem_15176
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * matrixLinearDef_900 (x ^ L * w) := ⟨_, rfl⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (CoreArithmeticNs2988.core_arithmetic_le_lem_5174 _))
  have all := CoreArithmeticNs2988.prime_exists_lem (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (exp_eventually_lem_18 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) polynomial_rings_eq_of_mvpoly_poly_lem_408) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have sumDef_256 : (L + 1) * (A * y) ≤ C' * K * L * v * matrixLinearDef_900 (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact CoreArithmeticNs2988.core_arithmetic_eq_lem_19438 all ⟨le_rfl, sumDef_256, sumDef_256, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.core_arithmetic_prop_lem_12 hi (by omega) hi')

def IsCoreArithmeticExistsPred204 (x C C' : ℕ) : Prop := ∀ (V : Val) (MatrixLinearNs718 : Frame) (T h i₀ i₁ v₀ K n : ℕ), IsCoreArithmeticExistsPred48 V MatrixLinearNs718 x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    IsCoreArithmeticLePred434 MatrixLinearNs718 T h i (coreArithmeticDef_2342 C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem core_arithmetic_exists_lem_636 {x C C' : ℕ} (h1 : 2 ≤ x) (H : MatrixLinearReductionNs x C C') : ∃ C'', IsCoreArithmeticExistsPred204 x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN core_arithmetic_eq_lem_15176 hv₀ hT
  obtain ⟨hF, -, MatrixLinearNs2180, n0, matrix_linear_mem_lem_2576, K0, -⟩ := id E
  have tensorPower : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := tensorPower 0 (by omega)
  have ArtinGaloisStruct252 : v / u * u ≤ v := Nat.div_mul_le_self v u
  have IsPolynomialRingsExistsPred208 : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans core_arithmetic_eq_lem_15176
  obtain ⟨W, k, hk, hW, red⟩ := CoreArithmeticNs2988.core_arithmetic_prop_lem_170 (V := V) (MatrixLinearNs718 := MatrixLinearNs718) (h := h) (i := i) MatrixLinearNs2180
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (matrix_linear_mem_of_mvpoly_poly_lem_134 _ (by omega)))
    (by have := small 16 (by omega); omega) (tensorPower 12 (by omega)) ArtinGaloisStruct252 (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := CoreArithmeticNs2988.core_arithmetic_exists_lem_888 (x := x) (C := C') (u := u) (by omega) (by omega) n0 matrix_linear_mem_lem_2576 (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (tensorPower _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' complexAnalyticDef_38 complexAnalyticDef_128
  have inner := H V MatrixLinearNs718 T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans complexAnalyticDef_66) abelianHeightsDef_260
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW complexAnalyticDef_128
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ complexAnalyticDef_128
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := matrix_linear_mem_of_mvpoly_poly_lem_134 _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.core_arithmetic_prop_lem_12 hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (CoreArithmeticNs2988.core_arithmetic_prop_lem_114 inner le_rfl le_rfl le_rfl complexAnalyticDef_38)
  have polynomial_rings_eq_of_mvpoly_poly_lem_408 : v ≤ K * L * v * matrixLinearDef_900 u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (CoreArithmeticNs2988.core_arithmetic_le_lem_5174 u))
  have sumDef_256 : C' * K * l * (49152 * v) * matrixLinearDef_900 (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * matrixLinearDef_900 u + 0 :=
    calc C' * K * l * (49152 * v) * matrixLinearDef_900 (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * matrixLinearDef_900 u) + 10 ^ 19 * (K * L * v * matrixLinearDef_900 u) := by
          gcongr; exact (CoreArithmeticNs2988.core_arithmetic_le_lem_1328 complexAnalyticDef_128).trans (CoreArithmeticNs2988.core_arithmetic_le_lem_3800 u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * matrixLinearDef_900 u) := by ring
      _ ≤ C'' * (K * L * v * matrixLinearDef_900 u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine CoreArithmeticNs2988.core_arithmetic_le_lem_954 out ⟨?_, sumDef_256, sumDef_256, le_rfl, ?_⟩ (hF.core_arithmetic_prop_lem_12 hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end PlacedTensorLiouville.PlaquetteModels
