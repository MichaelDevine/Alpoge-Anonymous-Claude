module

public import Proofs.ConvexMeasure.ScLogCardLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (IsLogLePred30 ConvexMeasureExactNs IsRat ConvexMeasureNs2124 convex_measure_eq_lem_2252 convex_measure_ne_of_inj_lem)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (det_ne_zero_lem_110 det_inj_ne_zero_lem_2 convex_measure_le_of_log_sum_lem zmodZmodDef convex_measure_le_lem_2554 convex_measure_eq_lem_1674)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_prop_lem_1016)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.IsRat
export _root_.PlacedTensorLiouville.MatrixLinearNs370.IsRat (matrix_linear_eq_lem_3254)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.IsRat
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Sc (convexMeasureDef_126)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Sc
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
section Data
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}
def injDef_48 (hc : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) : ConvexMeasureNs2026.Data2 M 3 where
  g v := ConvexMeasureNs2026.matrixDef_26 (((convexMeasureDef_106 v : ℤ) : K) : OnePoint K)
  det _ := det_inj_ne_zero_lem_2 _
  IsMatrixLePred24 := convex_measure_ne_of_inj_lem hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ}
theorem matrix_eq_lem_2940 : (injDef_48 hc z ρ h).PolynomialRingsNs1248 = 3 * ρ := by
  simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, injDef_48]
def matrixDef_254 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(convexMeasureDef_106 v : ℤ); 0, 1]
theorem convex_measure_le_lem_58 (v : Fin 3) : (injDef_48 hc z ρ h).g v = matrixMatrixDef_262 K (matrixDef_254 v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [injDef_48, matrixDef_254, det_ne_zero_lem_110, matrixMatrixDef_262]
theorem core_arithmetic_le_lem_3750 (v : Fin 3) : matrixMatrixDef_2 (matrixDef_254 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixDef_254, convexMeasureDef_106]
theorem convex_measure_ne_zero_lem_70 : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem convex_measure_eq_lem_4682 (core_arithmetic_eq_lem_23628 : ∀ v, ((6 - convexMeasureDef_106 v : ℤ) : K) ≠ 0) :
    (injDef_48 hc z ρ h).MatrixLinearNs2764 (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨convex_measure_ne_zero_lem_70, fun v => by simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, injDef_48, det_ne_zero_lem_110, sub_eq_add_neg] using core_arithmetic_eq_lem_23628 v⟩
theorem matrix_linear_le_lem_470 {y : M.F} (h : ConvexMeasureNs2026.ConvexMeasureNs836 y ρ) : ConvexMeasureExactNs y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem sum_le_lem_1494 [Infinite K] (hM : M.mass_2 = 1) {p : K × K} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem ((injDef_48 hc z ρ h).matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) := by
  have val_fld_3274 : ConvexMeasureNs2026.ConvexMeasureNs836 (0 : M.F) 0 :=
    ⟨fun a => by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, Int.ceil_le], by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168],
      by simp [FilteredRingGrading.convex_measure_ne_zero_lem_168]⟩
  let D₀ : ConvexMeasureNs2026.Data2 M 3 := { injDef_48 hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => val_fld_3274 }
  obtain ⟨e, top, bot⟩ : ConvexMeasureNs2026.ConvexMeasureNs836 (D₀.matrixLinearDef_38.convex_measure_eq_lem_120 p) 0 := by
    simpa [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, D₀] using D₀.convex_measure_eq_lem_882 hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.matrixLinearDef_38.convex_measure_eq_lem_120 p = 0 := FilteredRingGrading.ext <| funext fun a => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti one)
  have IsSumZmodLePred8 := ConvexMeasureNs2026.sum_le_lem_754 (injDef_48 hc z ρ h) D₀ rfl p hp
  rw [zero] at IsSumZmodLePred8
  simpa [norm_integral_eq_of_measurable_lem, D₀, injDef_48] using IsSumZmodLePred8
end Data
theorem abs_le_lem_2408 {L : Type*} [CoreArithmeticExtendNs4 L] (hL : mass_2 L = 1) (x : FilteredRingGrading L) :
    dist x.matrix_linear_eq_lem_3254 x = |x.integrable_integral_eq_of_tendsto_lem| := by
  have sq := FilteredRingGrading.convex_measure_le_lem_2794 hL x.matrix_linear_eq_lem_3254 x
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hL, dist_self, FilteredRingGrading.convex_measure_eq_zero_lem_532 hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {C₀ : ℕ}
theorem core_arithmetic_eq_zero_lem_838 (P) (y : A.M.F) : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, (convex_measure_eq_lem_1674 P y).1]; rfl
theorem inj_ne_zero_lem_16 : Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [convexMeasureDef_106] at e
theorem prime_ne_zero_lem (v : Fin 3) : ((6 - convexMeasureDef_106 v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [convexMeasureDef_106]
theorem convex_measure_ne_zero_of_prime_lem (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - convexMeasureDef_106 v : ℤ) : PrimeZmodPrimeStruct P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P.1]
  have pos : (0 : ℤ) < 6 - convexMeasureDef_106 v := by fin_cases v <;> simp [convexMeasureDef_106]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def IsConvexMeasureEqPred144 (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)) :
    MatrixLinearNs110.WittSubspaceNs624 A 3 :=
  ⟨injDef_48 inj_ne_zero_lem_16 z ρ h, matrixDef_254, convex_measure_le_lem_58, fun v => by simp [matrixDef_254], fin, 3, core_arithmetic_le_lem_3750⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v))
theorem convex_measure_eq_lem_5570 : (IsConvexMeasureEqPred144 z ρ h fin).PolynomialRingsNs1248 = 3 * ρ := matrix_eq_lem_2940 (hc := inj_ne_zero_lem_16)
theorem sum_le_lem_1114 : (IsConvexMeasureEqPred144 z ρ h fin).MatrixLinearNs2764 (primeDef (6, 1)) := convex_measure_eq_lem_4682 (hc := inj_ne_zero_lem_16) prime_ne_zero_lem
theorem sum_le_lem_1540 : ConvexMeasureExactNs ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) (3 * ρ : ℕ) ∧
    ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))).integrable_integral_eq_of_tendsto_lem = ∑ v, (z v).integrable_integral_eq_of_tendsto_lem ∧
    norm_integral_eq_of_measurable_lem ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) ≤ ∑ v, norm_integral_eq_of_measurable_lem (z v) := by
  have off := sum_le_lem_1114 h fin
  rw [← (IsConvexMeasureEqPred144 z ρ h fin).convex_measure_ne_zero_lem_170 off]
  have range := matrix_linear_le_lem_470 ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_882 off.1)
  rw [convex_measure_eq_lem_5570] at range
  exact ⟨range, (IsConvexMeasureEqPred144 z ρ h fin).sum_eq_lem_2154 off.1, sum_le_lem_1494 (hc := inj_ne_zero_lem_16) A.mass off.1⟩
end Exact
theorem sum_le_lem_1320 (hA : IsLogLePred30 d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ)
    (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((IsConvexMeasureEqPred144 z ρ h fin).convex_measure_eq_lem_120 (primeDef (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.val_fld_4722 (IsConvexMeasureEqPred144 z ρ h fin) (6, 1) isCoprime_one_right (sum_le_lem_1114 h fin)
  have H : ((IsConvexMeasureEqPred144 z ρ h fin).H : ℝ) = 3 := by simp [IsConvexMeasureEqPred144]
  rw [H, convex_measure_eq_lem_5570, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have core_arithmetic_le_lem_4034 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have matrix_linear_le_lem_238 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have matrix_linear_le_lem_2088 := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have IsSchemesCurvesNeZeroPred10 : ∑ v, d.D ((IsConvexMeasureEqPred144 z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem inj_eq_of_prime_lem (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((convexMeasureDef_106 i : ℤ) : PrimeZmodPrimeStruct P) := fun i j e => by
  have d : ((convexMeasureDef_106 i - convexMeasureDef_106 j : ℤ) : PrimeZmodPrimeStruct P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) P.1] at d
  have b : ∀ i, convexMeasureDef_106 i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective convexMeasureDef_106) (by omega)
theorem convex_measure_eq_of_prime_lem_60 (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ) (fin : ∀ v, A.ConvexMeasureReductionNs2 (z v)) :
    ∃ E' : ConvexMeasureNs2026.Data2 (A.res P).M 3, (IsConvexMeasureEqPred144 z ρ h fin).ArtinGaloisNs1788 P E' ∧
      E'.MatrixLinearNs2764 ((6 : ℤ), (1 : ℤ)) ∧ E'.convex_measure_eq_lem_120 ((6 : ℤ), (1 : ℤ)) =
        IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod P)) P (fun v => (convexMeasureDef_106 v : ℤ))
          (fun v => A.primeDef_126 P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := inj_eq_of_prime_lem P hP
  have int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (A.primeDef_126 P (z v)) ρ := fun v =>
    have r := (convex_measure_prop_lem_1016 P (δ := 0)).1 (matrix_linear_le_lem_470 (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := convex_measure_eq_lem_4682 (hc := hc) (z := fun v => A.primeDef_126 P (z v)) (h := int) (convex_measure_ne_zero_of_prime_lem P hP)
  refine ⟨injDef_48 hc _ ρ int, ⟨convex_measure_le_lem_58, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ off, Int.cast_one]
  exact (convex_measure_eq_lem_7674 P hc (A.res P).mass (injDef_48 hc _ ρ int) (fun v => rfl) 6).symm
theorem convex_measure_eventually_lem_136 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in val_eq_lem_8, ∀ p : PolynomialRingsNs922 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [convex_measure_eventually_lem_42 7] with s matrix_eq_zero_lem_168 p
  exact_mod_cast (matrix_eq_zero_lem_168.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem sum_eventually_lem_10 (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ norm_integral_eq_of_measurable_lem w ≤ ∑ v, norm_integral_eq_of_measurable_lem (y v) + 6 ∧
      ConvexMeasureNs2124 (s.convexMeasureDef_126 c) fun p : PolynomialRingsNs922 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.primeDef_126 p.1 w) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6) ≤
          ∑ v, dist (A.primeDef_126 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [convex_measure_le_of_log_sum_lem hA h₀ (c + 1), convex_measure_eventually_lem_136 h₀, convex_measure_eventually_lem_46 ((6 + 6 * C) * 12 ^ 3 + 100),
    convex_measure_eventually_lem_42 2, convex_measure_lt_lem_288] with s fib computable_eq_lem_80 hl matrix_eq_zero_lem_168 ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have PolynomialRingsNs2010 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have MatrixLinearNs1918 : 0 ≤ R := (hy 0).range.convex_measure_le_lem_52 (convex_measure_eq_lem_2252 A)
  have matrixLinearDef_204 : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have h_le_hyp_7662 : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one MatrixLinearNs1918]
  generalize ⌈R⌉₊ + 2 = ρ at matrixLinearDef_204 h_le_hyp_7662
  choose z abelianHeightsDef_16 witt_subspace_eq_lem_2366 CombinatoricsGraphNs140 nz h_step_hyp_33574 using fun v => (hy v).convex_measure_prop_lem hA one_pos matrixLinearDef_204
  have int : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) ρ := fun v =>
    ⟨fun a => by simpa using (witt_subspace_eq_lem_2366 v).1 a, (witt_subspace_eq_lem_2366 v).2.1, (witt_subspace_eq_lem_2366 v).2.2 _ (by linarith)⟩
  obtain ⟨IsMatrixLinearLePred72, mean, coreArithmeticDef_414⟩ := sum_le_lem_1540 int abelianHeightsDef_16
  set F := (IsConvexMeasureEqPred144 z ρ int abelianHeightsDef_16).convex_measure_eq_lem_120 (primeDef (6, 1)) with hF
  have h_abs_le_hyp_66 : |F.integrable_integral_eq_of_tendsto_lem| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).integrable_integral_eq_of_tendsto_lem (z 1).integrable_integral_eq_of_tendsto_lem (z 2).integrable_integral_eq_of_tendsto_lem, h_step_hyp_33574 0, h_step_hyp_33574 1, h_step_hyp_33574 2]
  have h_exists_hyp_376 : ∀ v, norm_integral_eq_of_measurable_lem (z v) ≤ norm_integral_eq_of_measurable_lem (y v) + 2 := fun v => by
    unfold norm_integral_eq_of_measurable_lem; linarith [nz v, dist_triangle (z v) (y v) 0]
  have h_eq_hyp_6430 := sum_le_lem_1320 hA int abelianHeightsDef_16 (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((IsConvexMeasureEqPred144 z ρ int abelianHeightsDef_16).H : ℝ) = 3 := by simp [IsConvexMeasureEqPred144]
  have convexMeasureDef_102 := fib (IsConvexMeasureEqPred144 z ρ int abelianHeightsDef_16) (by rw [convex_measure_eq_lem_5570]; push_cast; linarith)
    (by rw [H, convex_measure_eq_lem_5570]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [CombinatoricsGraphNs140 0, CombinatoricsGraphNs140 1, CombinatoricsGraphNs140 2, pow_le_pow_left₀ (by norm_num) matrix_eq_zero_lem_168 3])
  refine ⟨F.matrix_linear_eq_lem_3254, (IsRat.matrix_linear_eq_lem_3254 hA (MatrixLinearNs110.witt_subspace_eq_lem_3204 _ abelianHeightsDef_16 _) IsMatrixLinearLePred72).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at h_eq_hyp_6430; linarith [CombinatoricsGraphNs140 0, CombinatoricsGraphNs140 1, CombinatoricsGraphNs140 2]), ?_,
    convexMeasureDef_102.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at coreArithmeticDef_414 ⊢
    linarith [h_exists_hyp_376 0, h_exists_hyp_376 1, h_exists_hyp_376 2, FilteredRingGrading.matrix_linear_le_lem_668 (convex_measure_eq_lem_2252 A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := convex_measure_eq_of_prime_lem_60 p.1 (computable_eq_lem_80 p) int abelianHeightsDef_16
  have sum_ne_zero_of_abs_lem : dist (A.primeDef_126 p.1 F) (E'.convex_measure_eq_lem_120 ((6 : ℤ), (1 : ℤ))) ≤ s.convexMeasureDef_126 (c + 1) := hp E' red (6, 1) off
  have IsSumZmodLePred8 := sum_le_lem_792 p.1 (inj_eq_of_prime_lem p.1 (computable_eq_lem_80 p)) (fun v => A.primeDef_126 p.1 (z v)) yb 6
  have submoduleDef_248 := abs_le_lem_2408 (show mass_2 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.primeDef_126 p.1 F)
  rw [(convex_measure_eq_lem_1674 p.1 F).1] at submoduleDef_248
  rw [eq] at sum_ne_zero_of_abs_lem
  have det_eq_lem_342 : ∀ v, dist (A.primeDef_126 p.1 (z v)) (yb v) ≤ dist (A.primeDef_126 p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.primeDef_126 p.1 (z v)) (A.primeDef_126 p.1 (y v)) (yb v), convex_measure_le_lem_2554 p.1 (z v) (y v),
      nz v]
  have ti1 : s.convexMeasureDef_126 (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.convexMeasureDef_126])
  rw [core_arithmetic_eq_zero_lem_838, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at IsSumZmodLePred8
  linarith [dist_triangle4 (A.primeDef_126 p.1 F).matrix_linear_eq_lem_3254 (A.primeDef_126 p.1 F) (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (convexMeasureDef_106 v : ℤ)) (fun v => A.primeDef_126 p.1 (z v)) 6)
    (IsConvexMeasureExistsPred82 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (convexMeasureDef_106 v : ℤ)) yb 6), det_eq_lem_342 0, det_eq_lem_342 1, det_eq_lem_342 2]
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Lift
