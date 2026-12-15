module

public import Proofs.CoreArithmetic.CoreArithmeticNs240MatrixLinearNs1402Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CoreArithmeticNs240
open ConvexMeasureNs30 (coreArithmeticDef_100)

def tensorLiouvilleDef_24 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem log_le_of_prime_lem_14 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ tensorLiouvilleDef_24 m ℓ := by
  unfold tensorLiouvilleDef_24; positivity
theorem supp_lt_lem_16 {m : ℕ} (ℓ : coreArithmeticDef_100 m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem core_arithmetic_le_lem_1518 {m : ℕ} (ℓ : coreArithmeticDef_100 m) : 0 < tensorLiouvilleDef_24 m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem log_lt_of_sum_lem {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : coreArithmeticDef_100 m, tensorLiouvilleDef_24 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [tensorLiouvilleDef_24, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (coreArithmeticDef_100 m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    ConvexMeasureNs30.coreArithmeticDef_100]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def tensorLiouvilleDef_6 {m : ℕ} (ℓ : coreArithmeticDef_100 m) : {c : ℝ // 0 < c} :=
  ⟨√(tensorLiouvilleDef_24 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (core_arithmetic_le_lem_1518 ℓ) (supp_lt_lem_16 ℓ))⟩

variable (A : MatrixLinearNs110)
abbrev PrimeAbsPrimeStruct (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).convex_measure_eq_lem_7024 n = 0}
instance (ℓ : Nat.Primes) : CoreArithmeticNs176 (PrimeAbsPrimeStruct A ℓ) := (A.pl ℓ).abs_eq_zero_lem_220.convex_measure_mem_lem_2
def CoreArithmeticNs1816 (m : ℕ) : Type := PiLp 2 fun ℓ : coreArithmeticDef_100 m => convexMeasureDef_66 (tensorLiouvilleDef_6 ℓ) (PrimeAbsPrimeStruct A ℓ.1)
instance (m : ℕ) : MetricSpace (CoreArithmeticNs1816 A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : coreArithmeticDef_100 m => convexMeasureDef_66 (tensorLiouvilleDef_6 ℓ) (PrimeAbsPrimeStruct A ℓ.1)))
instance (m : ℕ) : CoreArithmeticNs176 (CoreArithmeticNs1816 A m) :=
  inferInstanceAs (CoreArithmeticNs176 (PiLp 2 fun ℓ : coreArithmeticDef_100 m => convexMeasureDef_66 (tensorLiouvilleDef_6 ℓ) (PrimeAbsPrimeStruct A ℓ.1)))

namespace CoreArithmeticNs1816
variable {A} {m : ℕ}
def artinGaloisDef_50 (p : CoreArithmeticNs1816 A m) (ℓ : coreArithmeticDef_100 m) : A.X ℓ.1 := (show PrimeAbsPrimeStruct A ℓ.1 from WithLp.ofLp p ℓ).1
theorem prime_abs_eq_zero_lem (p : CoreArithmeticNs1816 A m) (ℓ : coreArithmeticDef_100 m) : (A.pl ℓ.1).convex_measure_eq_lem_7024 (p.artinGaloisDef_50 ℓ) = 0 := 
  (show PrimeAbsPrimeStruct A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem abs_eq_zero_of_prime_lem {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).convex_measure_eq_lem_7024 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).convex_measure_eq_lem_7024 n = 0} := 
  ⟨A.prop_fld_412 ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : coreArithmeticDef_100 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).convex_measure_eq_lem_7024 (n ℓ) = 0) : CoreArithmeticNs1816 A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, abs_eq_zero_of_prime_lem (h ℓ)⟩ : PrimeAbsPrimeStruct A ℓ.1)
@[simp] theorem core_arithmetic_eq_lem_11442 (n : ∀ ℓ : coreArithmeticDef_100 m, A.X ℓ.1) (h) (ℓ : coreArithmeticDef_100 m) :
    (mk n h).artinGaloisDef_50 ℓ = n ℓ := rfl
theorem ext {p q : CoreArithmeticNs1816 A m} (h : ∀ ℓ, p.artinGaloisDef_50 ℓ = q.artinGaloisDef_50 ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem integral_eq_lem_174 (p q : CoreArithmeticNs1816 A m) :
    dist p q ^ 2 =
      ∑ ℓ : coreArithmeticDef_100 m, tensorLiouvilleDef_24 m ℓ.1 / m.factorization ℓ.1 * dist (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(tensorLiouvilleDef_24 m ℓ.1 / m.factorization ℓ.1) * dist (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (log_le_of_prime_lem_14 _ _) (supp_lt_lem_16 ℓ).le)]
theorem core_arithmetic_eq_lem_5854 (p q : CoreArithmeticNs1816 A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : coreArithmeticDef_100 m) :
    (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 p q t).artinGaloisDef_50 ℓ = CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ) t := 
  (congrArg Subtype.val (CoreArithmeticNs176.convex_measure_eq_lem_6800 p q ht ℓ)).trans
    ((congrArg Subtype.val (CoreArithmeticNs176.convex_measure_prop_lem_122 (tensorLiouvilleDef_6 ℓ)
      (show PrimeAbsPrimeStruct A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).abs_eq_zero_lem_220.convex_measure_prop_lem_474 _ _ ht))
theorem log_sum_eventually_lem (hm : 2 ≤ m) (p q : CoreArithmeticNs1816 A m) :
    ∑ ℓ : coreArithmeticDef_100 m, tensorLiouvilleDef_24 m ℓ.1 * dist (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : coreArithmeticDef_100 m =>
    tensorLiouvilleDef_24 m ℓ.1 * dist (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ)) fun ℓ _ => mul_pos (core_arithmetic_le_lem_1518 ℓ) (supp_lt_lem_16 ℓ)
  rw [log_lt_of_sum_lem hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (integral_eq_lem_174 p q).symm)
  field_simp [(core_arithmetic_le_lem_1518 ℓ).ne', (supp_lt_lem_16 ℓ).ne'] <;> ring
def matrix_linear_eq_lem_120 (g : SchemesCurvesNs400) (p : CoreArithmeticNs1816 A m) : CoreArithmeticNs1816 A m :=
  mk (fun ℓ => g • p.artinGaloisDef_50 ℓ) fun ℓ => (A.witt_subspace_eq_lem_2598 ℓ.1 g _).1.trans (p.prime_abs_eq_zero_lem ℓ)
theorem submodule_eq_lem_66 (p : CoreArithmeticNs1816 A m) : matrix_linear_eq_lem_120 1 p = p := 
  CoreArithmeticNs1816.ext fun ℓ => one_smul SchemesCurvesNs400 (p.artinGaloisDef_50 ℓ)
theorem submodule_eq_lem_418 (g h : SchemesCurvesNs400) (p : CoreArithmeticNs1816 A m) : matrix_linear_eq_lem_120 (g * h) p = matrix_linear_eq_lem_120 g (matrix_linear_eq_lem_120 h p) := 
  CoreArithmeticNs1816.ext fun ℓ => mul_smul g h (p.artinGaloisDef_50 ℓ)
instance : MulAction SchemesCurvesNs400 (CoreArithmeticNs1816 A m) where
  smul := matrix_linear_eq_lem_120
  one_smul := submodule_eq_lem_66
  mul_smul := submodule_eq_lem_418
@[simp] theorem matrix_linear_eq_lem_8292 (g : SchemesCurvesNs400) (p : CoreArithmeticNs1816 A m) (ℓ : coreArithmeticDef_100 m) :
    (g • p).artinGaloisDef_50 ℓ = g • p.artinGaloisDef_50 ℓ := rfl
theorem core_arithmetic_eq_lem_274 (g : SchemesCurvesNs400) : Isometry fun p : CoreArithmeticNs1816 A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [CoreArithmeticNs1816.integral_eq_lem_174, matrix_linear_eq_lem_8292, _root_.dist_smul])
instance : IsIsometricSMul SchemesCurvesNs400 (CoreArithmeticNs1816 A m) := ⟨core_arithmetic_eq_lem_274⟩
def ArtinGaloisStruct12 : CoreArithmeticNs1816 A m := mk (fun _ => Chain2.o) fun ℓ => (A.pl ℓ.1).convex_measure_eq_zero_lem_570
theorem core_arithmetic_eq_lem_22546 (g : SchemesCurvesNs400) : g • (ArtinGaloisStruct12 : CoreArithmeticNs1816 A m) = ArtinGaloisStruct12 := 
  CoreArithmeticNs1816.ext fun ℓ => (A.witt_subspace_eq_lem_2598 ℓ.1 g Chain2.o).2
def nu_2 (y : A.M.F) : CoreArithmeticNs1816 A m :=
  mk (fun ℓ => (A.pl ℓ.1).nu_2 ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).abs_eq_zero_lem_218 _ 0).2.1
def b (y : A.M.F) (p : CoreArithmeticNs1816 A m) : ℝ := ∑ ℓ : coreArithmeticDef_100 m, tensorLiouvilleDef_24 m ℓ.1 * (A.pl ℓ.1).b y (p.artinGaloisDef_50 ℓ)

variable (hm : 2 ≤ m)

private theorem core_arithmetic_eq_of_prime_lem_118 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).convex_measure_eq_lem_1024 t 0, FilteredRingGrading.convex_measure_eq_lem_2798]
include hm in
private theorem core_arithmetic_eq_of_sum_lem_40 (a : ℝ) :
    ∑ ℓ : coreArithmeticDef_100 m, tensorLiouvilleDef_24 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← log_lt_of_sum_lem hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(supp_lt_lem_16 ℓ).ne'] <;> ring
include hm in
private theorem core_arithmetic_le_lem_6818 (y y' : A.M.F) : dist (nu_2 y : CoreArithmeticNs1816 A m) (nu_2 y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [CoreArithmeticNs1816.integral_eq_lem_174, ← core_arithmetic_eq_of_sum_lem_40 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).abs_eq_zero_lem_218 _ _).1.trans ?_) 2) (div_nonneg (log_le_of_prime_lem_14 _ _) (supp_lt_lem_16 ℓ).le)
  rw [FilteredRingGrading.abs_eq_lem_792, FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (FilteredRingGrading.abs_le_lem_1176 (A.pl ℓ.1).convex_measure_eq_lem_1214 y y') (supp_lt_lem_16 ℓ).le
include hm in
private theorem core_arithmetic_le_lem_5604 (y : A.M.F) : dist (nu_2 y : CoreArithmeticNs1816 A m) ArtinGaloisStruct12 = CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  refine (pow_left_inj₀ dist_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 ?_
  rw [CoreArithmeticNs1816.integral_eq_lem_174, ← core_arithmetic_eq_of_sum_lem_40 hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).abs_eq_zero_lem_38 _).trans ?_)
  rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, NNReal.coe_natCast]
include hm in
private theorem core_arithmetic_le_lem_1526 (y y' : A.M.F) (p q : CoreArithmeticNs1816 A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_sum_eventually_lem hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).abs_eq_zero_lem_218 y y').2.2.2.2 _ _ (p.prime_abs_eq_zero_lem ℓ)
    (q.prime_abs_eq_zero_lem ℓ)).trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 (A.pl ℓ.1).convex_measure_eq_lem_1214 y y')
    dist_nonneg)), log_le_of_prime_lem_14 m ℓ.1]
include hm in
private theorem core_arithmetic_le_lem_6208 (y z : A.M.F) : CoreArithmeticNs3666.tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254 ≤ b y (nu_2 z : CoreArithmeticNs1816 A m) := by
  rw [← one_mul (CoreArithmeticNs3666.tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254), ← log_lt_of_sum_lem hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (log_le_of_prime_lem_14 _ _))
  rw [← NNReal.coe_natCast, ← CoreArithmeticNs3666.convex_measure_eq_lem_5064, ← FilteredRingGrading.abs_eq_lem_792]
  exact ((A.pl ℓ.1).convex_measure_eq_zero_lem_526 y _).1
include hm in
private theorem core_arithmetic_le_lem_2450 (y : A.M.F) (p : CoreArithmeticNs1816 A m) :
    dist p (nu_2 y) ^ 2 ≤ dist p ArtinGaloisStruct12 ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y ^ 2 - 2 * b y p := by
  have := FilteredRingGrading.matrix_linear_le_lem_668 (A.pl default).convex_measure_eq_lem_1214 y
  refine le_trans ?_
    (by nlinarith [CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 y.matrix_linear_eq_lem_3254] : dist p ArtinGaloisStruct12 ^ 2 + CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ^ 2 - 2 * b y p ≤ _)
  rw [CoreArithmeticNs1816.integral_eq_lem_174, CoreArithmeticNs1816.integral_eq_lem_174, ← core_arithmetic_eq_of_sum_lem_40 hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).convex_measure_eq_zero_lem_526 ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.prime_abs_eq_zero_lem ℓ)
  rw [FilteredRingGrading.abs_eq_lem_792, CoreArithmeticNs3666.convex_measure_eq_lem_6884, core_arithmetic_eq_of_prime_lem_118, NNReal.coe_natCast] at this
  simp only [nu_2, ArtinGaloisStruct12, core_arithmetic_eq_lem_11442]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (log_le_of_prime_lem_14 _ _) (supp_lt_lem_16 ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.artinGaloisDef_50 ℓ) * div_mul_cancel₀ (tensorLiouvilleDef_24 m ℓ.1) (supp_lt_lem_16 ℓ).ne'
private theorem convex_measure_eq_lem_3856 (g : SchemesCurvesNs400) (y : A.M.F) : (nu_2 (g • y) : CoreArithmeticNs1816 A m) = g • nu_2 y := 
  CoreArithmeticNs1816.ext fun ℓ => (congrArg (A.pl ℓ.1).nu_2 (A.toConvexMeasureNs210.convex_measure_eq_lem_4068 g _ y).symm).trans
    (A.convex_measure_eq_lem_3856 ℓ.1 g _ 0 Chain2.o).1
private theorem abs_le_lem_368 (y : A.M.F) : CoreArithmeticNs176.IsConvexMeasureLePred68 (b y : CoreArithmeticNs1816 A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, core_arithmetic_eq_lem_5854 p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).abs_le_lem_368 y (p.artinGaloisDef_50 ℓ) (q.artinGaloisDef_50 ℓ) t ht, log_le_of_prime_lem_14 m ℓ.1]
private theorem core_arithmetic_eq_zero_lem_512 (y : A.M.F) : b y (ArtinGaloisStruct12 : CoreArithmeticNs1816 A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).convex_measure_eq_zero_lem_268 y)
private theorem convex_measure_eq_lem_1024 (t : ℝ≥0) (y : A.M.F) (p : CoreArithmeticNs1816 A m) : b (t • y) p = t * b y p := by
  simp only [b, core_arithmetic_eq_of_prime_lem_118, Finset.mul_sum, mul_left_comm]
private theorem core_arithmetic_eq_lem_3396 (g : SchemesCurvesNs400) (y : A.M.F) (p : CoreArithmeticNs1816 A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (tensorLiouvilleDef_24 m ℓ.1 * ·) (A.convex_measure_eq_lem_3856 ℓ.1 g 0 y (p.artinGaloisDef_50 ℓ)).2
end CoreArithmeticNs1816

def log_exp_le_of_norm_lem_12 (m : ℕ) : MatrixLinearNs1402 A :=
  { P := CoreArithmeticNs1816 A m, o := .ArtinGaloisStruct12, prop_fld_1068 := CoreArithmeticNs1816.core_arithmetic_eq_lem_22546, ν := CoreArithmeticNs1816.nu_2,
    b := CoreArithmeticNs1816.b }

theorem core_arithmetic_prop_lem_3214 {m : ℕ} (hm : 2 ≤ m) : (log_exp_le_of_norm_lem_12 A m).CoreArithmeticNs134 := 
  ⟨CoreArithmeticNs1816.convex_measure_eq_lem_3856, CoreArithmeticNs1816.core_arithmetic_le_lem_6818 hm, CoreArithmeticNs1816.core_arithmetic_le_lem_5604 hm, CoreArithmeticNs1816.abs_le_lem_368,
    CoreArithmeticNs1816.core_arithmetic_eq_zero_lem_512 (m := m), CoreArithmeticNs1816.convex_measure_eq_lem_1024, CoreArithmeticNs1816.core_arithmetic_eq_lem_3396, CoreArithmeticNs1816.core_arithmetic_le_lem_1526 hm,
    CoreArithmeticNs1816.core_arithmetic_le_lem_6208 hm,
    CoreArithmeticNs1816.core_arithmetic_le_lem_2450 hm⟩
end PlacedTensorLiouville.Heights.CoreArithmeticNs240
