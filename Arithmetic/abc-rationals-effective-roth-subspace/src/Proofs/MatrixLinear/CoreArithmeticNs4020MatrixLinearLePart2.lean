import Proofs.CoreArithmetic.CoreArithmeticNs4020DefsMatrixLinearNs1420
import Proofs.CoreArithmetic.ConvexMeasureNs2096CoreArithmeticEq
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureNe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 Finset

namespace MatrixLinearNs1420

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem matrix_linear_le_lem_2404 [Infinite K] (D D' : ConvexMeasureNs2026.Data2 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (D.z b) + norm_integral_eq_of_measurable_lem (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : ConvexMeasureNs2026.Data2 M (j + 1) → ConvexMeasureNs2026.Data2 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using ConvexMeasureNs2096.convex_measure_iff_lem_104
               · simpa [Function.update_of_ne h] using E.int a }
  let IsCombinatoricsGraphLtPred14 : ConvexMeasureNs2026.Data2 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      IsMatrixLePred24 := fun v w h => D.IsMatrixLePred24 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have sum_ne_zero_of_abs_lem : ∀ E : ConvexMeasureNs2026.Data2 M (j + 1), dist (E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ((drop E).matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ norm_integral_eq_of_measurable_lem (E.z b) := fun E => by
    refine (ConvexMeasureNs2026.sum_le_lem_754 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, norm_integral_eq_of_measurable_lem]
  have left : ∀ E : ConvexMeasureNs2026.Data2 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).matrixLinearDef_38.convex_measure_eq_lem_120 p = IsCombinatoricsGraphLtPred14.matrixLinearDef_38.convex_measure_eq_lem_120 p := fun E hE h_exp_le_hyp_114 => by
    have := ConvexMeasureNs2026.sum_eq_lem_1406 IsCombinatoricsGraphLtPred14 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, IsCombinatoricsGraphLtPred14, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, IsCombinatoricsGraphLtPred14, h_exp_le_hyp_114 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := sum_ne_zero_of_abs_lem D
  have n₂ := sum_ne_zero_of_abs_lem D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) (IsCombinatoricsGraphLtPred14.matrixLinearDef_38.convex_measure_eq_lem_120 p)]


def coreArithmeticDef_22 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem inj_eq_lem_146 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (coreArithmeticDef_22 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem core_arithmetic_exists_of_card_lem_6 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ coreArithmeticDef_22 σ a ∧ coreArithmeticDef_22 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem matrix_linear_eq_lem_13292 {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    coreArithmeticDef_22 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [coreArithmeticDef_22]

theorem matrix_linear_eq_lem_6908 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    coreArithmeticDef_22 (Function.update σ b i) a = coreArithmeticDef_22 σ a := by
  simp [coreArithmeticDef_22, Function.update_of_ne h]

variable [CharZero K]

def injDef_72 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ConvexMeasureNs2026.ConvexMeasureNs836 (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    ConvexMeasureNs2026.Data2 M k where
  g a := matrixMatrixDef_262 K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  IsMatrixLePred24 a b h := by simpa [matrixMatrixDef_262] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem sum_le_of_inj_lem_4 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, ConvexMeasureNs2026.ConvexMeasureNs836 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (injDef_72 z hz x hx).matrixLinearDef_38.convexMeasureDef_492 (injDef_72 z hz x hx).matrixLinearDef_38 ≤
      ∑ a, tensorLiouvilleDef_126 (z (x a)) ((injDef_72 z hz x hx).matrixLinearDef_38.convex_measure_eq_lem_120 ((x a : K), 1)) := by
  rw [← ConvexMeasureNs2026.Data2.convex_measure_eq_lem_2138, ConvexMeasureNs2026.Data2.PolynomialRingsLemmasNs]
  have dg := ConvexMeasureNs2096.convex_measure_le_lem_2296 (injDef_72 z hz x hx).matrixLinearDef_38
  have artin_galois_eq_lem_548 : ∀ a, (injDef_72 z hz x hx).matrixLinearDef_38.matrixDef_630 ((injDef_72 z hz x hx).g a) ((injDef_72 z hz x hx).z a)
      ((injDef_72 z hz x hx).R a) ≤ tensorLiouvilleDef_126 (z (x a)) ((injDef_72 z hz x hx).matrixLinearDef_38.convex_measure_eq_lem_120 ((x a : K), 1)) := fun a => by
    have := (ConvexMeasureNs2026.matrix_linear_le_lem_220 ((injDef_72 z hz x hx).det a) (injDef_72 z hz x hx).matrixLinearDef_38 _ _
      ((injDef_72 z hz x hx).int a)).2
    have e : (-(injDef_72 z hz x hx).g a 0 1, (injDef_72 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [injDef_72, matrixMatrixDef_262]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => artin_galois_eq_lem_548 a]

theorem matrix_linear_le_lem_322 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have matrixDef_808 := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end MatrixLinearNs1420

open MatrixLinearNs1420 in
theorem matrix_linear_eq_lem_12814 : MatrixLinearNs1420 := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → ConvexMeasureNs2026.Data2 M k := fun σ => injDef_72 z hz (coreArithmeticDef_22 σ) (inj_eq_lem_146 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).matrixLinearDef_38.convex_measure_eq_lem_120 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).matrixLinearDef_38.convexMeasureDef_492 (D σ).matrixLinearDef_38
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => tensorLiouvilleDef_126 (z (coreArithmeticDef_22 σ b)) (h σ (coreArithmeticDef_22 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    tensorLiouvilleDef_126 (z (coreArithmeticDef_22 (Function.update σ b i) b)) (h σ (coreArithmeticDef_22 (Function.update σ b i) b))
  have abelianHeightsDef_526 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => sum_le_of_inj_lem_4 z hz (coreArithmeticDef_22 σ) (inj_eq_lem_146 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (convex_measure_le_lem_66 _ _ _).trans ?_
    have sum_ne_zero_of_abs_lem : dist (h (Function.update σ b i) (coreArithmeticDef_22 (Function.update σ b i) b))
        (h σ (coreArithmeticDef_22 (Function.update σ b i) b)) ≤ r + r :=
      (matrix_linear_le_lem_2404 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, injDef_72, matrix_linear_eq_lem_6908 σ ha])
        (fun a ha => by simp [D, injDef_72, matrix_linear_eq_lem_6908 σ ha]) (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => tensorLiouvilleDef_126 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, matrix_linear_eq_lem_13292]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => ConvexMeasureNs2096.core_arithmetic_eq_lem_21838 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨coreArithmeticDef_22 σ, D σ, core_arithmetic_exists_of_card_lem_6 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, norm_integral_eq_of_measurable_lem (h σ x) ^ 2 = G σ := fun x => ((D σ).matrixLinearDef_38.matrix_linear_le_lem_1108 (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * tensorLiouvilleDef_126 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, hr, mul_pow, norm]
    push_cast
    ring
  have zero : norm_integral_eq_of_measurable_lem ((k : ℝ≥0)⁻¹ • (D σ).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [convex_measure_eq_lem_6884, mul_pow, ← (D σ).matrixLinearDef_38.matrix_linear_le_lem_1108 (ConvexMeasureNs2096.convex_measure_ne_zero_lem_80 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact matrix_linear_le_lem_322 (by exact_mod_cast hk) hσ

end Arithmetic2.E.CoreArithmeticNs4020
