module

public import Proofs.Topology.TendstoEventuallyNhdsDefs3
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs472
open AuxStruct10 (aux_decl_429)

def aux_sym_631 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem aux_le_lem_3971 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ aux_sym_631 m ℓ := by
  unfold aux_sym_631; positivity
theorem aux_lt_lem_1339 {m : ℕ} (ℓ : aux_decl_429 m) : (0 : ℝ) < m.factorization ℓ.1 := 
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1
    ((Nat.support_factorization m).symm ▸ Finset.mem_subtype.1 ℓ.2)))
theorem aux_lt_lem_289 {m : ℕ} (ℓ : aux_decl_429 m) : 0 < aux_sym_631 m ℓ.1 := 
  div_pos (Real.log_pos (Nat.one_lt_cast.2 ℓ.1.2.one_lt)) (Real.log_pos (Nat.one_lt_cast.2
    (ℓ.1.2.one_lt.trans_le (Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)))))
theorem sum_eq_lem_265 {m : ℕ} (hm : 2 ≤ m) :
    ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  simp only [aux_sym_631, div_mul_eq_mul_div, mul_comm (Real.log _), ← Finset.sum_div,
    div_eq_one_iff_eq (Real.log_pos (Nat.one_lt_cast.2 hm)).ne']
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    Finset.sum_coe_sort (aux_decl_429 m) fun ℓ : Nat.Primes => (m.factorization ℓ : ℝ) * Real.log ℓ,
    AuxStruct10.aux_decl_429]
  exact (Finset.sum_subtype_eq_sum_filter fun p => (m.factorization p : ℝ) * Real.log p).trans
    (by rw [Finset.filter_true_of_mem fun p => Nat.prime_of_mem_primeFactors])
def aux_sym_226 {m : ℕ} (ℓ : aux_decl_429 m) : {c : ℝ // 0 < c} :=
  ⟨√(aux_sym_631 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ))⟩

variable (A : aux_sym_279)
abbrev auxDef_9087 (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).aux_sym_10069 n = 0}
instance (ℓ : Nat.Primes) : AuxNs355 (auxDef_9087 A ℓ) := (A.pl ℓ).aux_lem_15692.aux_lem_152
def AuxNs3124 (m : ℕ) : Type := PiLp 2 fun ℓ : aux_decl_429 m => auxDef_515 (aux_sym_226 ℓ) (auxDef_9087 A ℓ.1)
instance (m : ℕ) : MetricSpace (AuxNs3124 A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : aux_decl_429 m => auxDef_515 (aux_sym_226 ℓ) (auxDef_9087 A ℓ.1)))
instance (m : ℕ) : AuxNs355 (AuxNs3124 A m) :=
  inferInstanceAs (AuxNs355 (PiLp 2 fun ℓ : aux_decl_429 m => auxDef_515 (aux_sym_226 ℓ) (auxDef_9087 A ℓ.1)))

namespace AuxNs3124
variable {A} {m : ℕ}
def aux_sym_271 (p : AuxNs3124 A m) (ℓ : aux_decl_429 m) : A.X ℓ.1 := (show auxDef_9087 A ℓ.1 from WithLp.ofLp p ℓ).1
theorem aux_eq_zero_lem_366 (p : AuxNs3124 A m) (ℓ : aux_decl_429 m) : (A.pl ℓ.1).aux_sym_10069 (p.aux_sym_271 ℓ) = 0 := 
  (show auxDef_9087 A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem aux_eq_zero_lem_1155 {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).aux_sym_10069 n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).aux_sym_10069 n = 0} := 
  ⟨A.fld_550 ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : aux_decl_429 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).aux_sym_10069 (n ℓ) = 0) : AuxNs3124 A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, aux_eq_zero_lem_1155 (h ℓ)⟩ : auxDef_9087 A ℓ.1)
@[simp] theorem aux_eq_lem_7344 (n : ∀ ℓ : aux_decl_429 m, A.X ℓ.1) (h) (ℓ : aux_decl_429 m) :
    (mk n h).aux_sym_271 ℓ = n ℓ := rfl
theorem ext {p q : AuxNs3124 A m} (h : ∀ ℓ, p.aux_sym_271 ℓ = q.aux_sym_271 ℓ) : p = q := 
  WithLp.ofLp_injective 2 (funext fun ℓ => Subtype.ext (h ℓ))
theorem aux_sym_4449 (p q : AuxNs3124 A m) :
    dist p q ^ 2 =
      ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) ^ 2 := by
  refine (congrArg (· ^ 2) (PiLp.dist_eq_sum (by norm_num) p q)).trans ?_
  simp only [ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  change (√(aux_sym_631 m ℓ.1 / m.factorization ℓ.1) * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ)) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (div_nonneg (aux_le_lem_3971 _ _) (aux_lt_lem_1339 ℓ).le)]
theorem aux_eq_lem_3870 (p q : AuxNs3124 A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : aux_decl_429 m) :
    (AuxNs355.aux_sym_3431 p q t).aux_sym_271 ℓ = AuxNs355.aux_sym_3431 (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) t := 
  (congrArg Subtype.val (AuxNs355.aux_eq_lem_14714 p q ht ℓ)).trans
    ((congrArg Subtype.val (AuxNs355.aux_eq_lem_1275 (aux_sym_226 ℓ)
      (show auxDef_9087 A ℓ.1 from WithLp.ofLp p ℓ) (WithLp.ofLp q ℓ) ht)).trans
      ((A.pl ℓ.1).aux_lem_15692.aux_eq_lem_4594 _ _ ht))
theorem dist_sum_le_lem (hm : 2 ≤ m) (p q : AuxNs3124 A m) :
    ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) ≤ dist p q := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  have := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun ℓ : aux_decl_429 m =>
    aux_sym_631 m ℓ.1 * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ)) fun ℓ _ => mul_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)
  rw [sum_eq_lem_265 hm, div_one] at this
  refine this.trans_eq ((Finset.sum_congr rfl fun ℓ _ => ?_).trans (aux_sym_4449 p q).symm)
  field_simp [(aux_lt_lem_289 ℓ).ne', (aux_lt_lem_1339 ℓ).ne'] <;> ring
def aux_sym_192 (g : aux_sym_4202) (p : AuxNs3124 A m) : AuxNs3124 A m :=
  mk (fun ℓ => g • p.aux_sym_271 ℓ) fun ℓ => (A.aux_eq_lem_12039 ℓ.1 g _).1.trans (p.aux_eq_zero_lem_366 ℓ)
theorem aux_sym_1759 (p : AuxNs3124 A m) : aux_sym_192 1 p = p := 
  AuxNs3124.ext fun ℓ => one_smul aux_sym_4202 (p.aux_sym_271 ℓ)
theorem aux_lem_29333 (g h : aux_sym_4202) (p : AuxNs3124 A m) : aux_sym_192 (g * h) p = aux_sym_192 g (aux_sym_192 h p) := 
  AuxNs3124.ext fun ℓ => mul_smul g h (p.aux_sym_271 ℓ)
instance : MulAction aux_sym_4202 (AuxNs3124 A m) where
  smul := aux_sym_192
  one_smul := aux_sym_1759
  mul_smul := aux_lem_29333
@[simp] theorem aux_eq_lem_9751 (g : aux_sym_4202) (p : AuxNs3124 A m) (ℓ : aux_decl_429 m) :
    (g • p).aux_sym_271 ℓ = g • p.aux_sym_271 ℓ := rfl
theorem aux_lem_559 (g : aux_sym_4202) : Isometry fun p : AuxNs3124 A m => g • p := 
  Isometry.of_dist_eq fun p q => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1
    (by simp only [AuxNs3124.aux_sym_4449, aux_eq_lem_9751, _root_.dist_smul])
instance : IsIsometricSMul aux_sym_4202 (AuxNs3124 A m) := ⟨aux_lem_559⟩
def aux_sym_363 : AuxNs3124 A m := mk (fun _ => AuxNs423.o) fun ℓ => (A.pl ℓ.1).aux_eq_zero_lem_1065
theorem aux_eq_lem_14539 (g : aux_sym_4202) : g • (aux_sym_363 : AuxNs3124 A m) = aux_sym_363 := 
  AuxNs3124.ext fun ℓ => (A.aux_eq_lem_12039 ℓ.1 g AuxNs423.o).2
def aux_sym_344 (y : A.M.F) : AuxNs3124 A m :=
  mk (fun ℓ => (A.pl ℓ.1).aux_sym_344 ((m.factorization ℓ.1 : ℝ≥0) • y))
    fun ℓ => ((A.pl ℓ.1).dist_nnreal_eq_zero_lem _ 0).2.1
def b (y : A.M.F) (p : AuxNs3124 A m) : ℝ := ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * (A.pl ℓ.1).b y (p.aux_sym_271 ℓ)

variable (hm : 2 ≤ m)

private theorem eq_of_nnreal_lem_486 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]
include hm in
private theorem sum_eq_lem_518 (a : ℝ) :
    ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_eq_lem_265 hm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ℓ _ => by field_simp [(aux_lt_lem_1339 ℓ).ne'] <;> ring
include hm in
private theorem dist_le_lem_381 (y y' : A.M.F) : dist (aux_sym_344 y : AuxNs3124 A m) (aux_sym_344 y') ≤ dist y y' := by
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg ?_
  rw [AuxNs3124.aux_sym_4449, ← sum_eq_lem_518 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
    (((A.pl ℓ.1).dist_nnreal_eq_zero_lem _ _).1.trans ?_) 2) (div_nonneg (aux_le_lem_3971 _ _) (aux_lt_lem_1339 ℓ).le)
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (aux_sym_6440.dist_le_lem_184 (A.pl ℓ.1).aux_sym_1852 y y') (aux_lt_lem_1339 ℓ).le
include hm in
private theorem dist_eq_lem_128 (y : A.M.F) : dist (aux_sym_344 y : AuxNs3124 A m) aux_sym_363 = aux_sym_10020.aux_sym_2804 y.aux_sym_2728 := by
  refine (pow_left_inj₀ dist_nonneg (aux_sym_10020.aux_sym_6881 _) two_ne_zero).1 ?_
  rw [AuxNs3124.aux_sym_4449, ← sum_eq_lem_518 hm]
  refine Finset.sum_congr rfl fun ℓ _ => congrArg (_ * · ^ 2) (((A.pl ℓ.1).dist_eq_lem_21 _).trans ?_)
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_natCast]
include hm in
private theorem aux_sym_2541 (y y' : A.M.F) (p q : AuxNs3124 A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dist_sum_le_lem hm p q) dist_nonneg)
  simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(le_abs_self _).trans ((((A.pl ℓ.1).dist_nnreal_eq_zero_lem y y').2.2.2.2 _ _ (p.aux_eq_zero_lem_366 ℓ)
    (q.aux_eq_zero_lem_366 ℓ)).trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 (A.pl ℓ.1).aux_sym_1852 y y')
    dist_nonneg)), aux_le_lem_3971 m ℓ.1]
include hm in
private theorem aux_sym_10076 (y z : A.M.F) : aux_sym_10020.aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ b y (aux_sym_344 z : AuxNs3124 A m) := by
  rw [← one_mul (aux_sym_10020.aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728), ← sum_eq_lem_265 hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => (mul_assoc _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ?_ (aux_le_lem_3971 _ _))
  rw [← NNReal.coe_natCast, ← aux_sym_10020.eq_of_nnreal_lem_359, ← aux_sym_6440.eq_of_nnreal_lem_268]
  exact ((A.pl ℓ.1).dist_eq_zero_lem_4 y _).1
include hm in
private theorem dist_le_lem_137 (y : A.M.F) (p : AuxNs3124 A m) :
    dist p (aux_sym_344 y) ^ 2 ≤ dist p aux_sym_363 ^ 2 + aux_sym_10020.aux_sym_2804 y ^ 2 - 2 * b y p := by
  have := aux_sym_6440.aux_le_lem_2853 (A.pl default).aux_sym_1852 y
  refine le_trans ?_
    (by nlinarith [aux_sym_10020.aux_sym_6881 y.aux_sym_2728] : dist p aux_sym_363 ^ 2 + aux_sym_10020.aux_sym_2804 y.aux_sym_2728 ^ 2 - 2 * b y p ≤ _)
  rw [AuxNs3124.aux_sym_4449, AuxNs3124.aux_sym_4449, ← sum_eq_lem_518 hm, b, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have := ((A.pl ℓ.1).dist_eq_zero_lem_4 ((m.factorization ℓ.1 : ℝ≥0) • y) y).2 _ (p.aux_eq_zero_lem_366 ℓ)
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, eq_of_nnreal_lem_486, NNReal.coe_natCast] at this
  simp only [aux_sym_344, aux_sym_363, aux_eq_lem_7344]
  linear_combination mul_le_mul_of_nonneg_left this (div_nonneg (aux_le_lem_3971 _ _) (aux_lt_lem_1339 ℓ).le) -
    2 * (A.pl ℓ.1).b y (p.aux_sym_271 ℓ) * div_mul_cancel₀ (aux_sym_631 m ℓ.1) (aux_lt_lem_1339 ℓ).ne'
private theorem aux_eq_lem_8588 (g : aux_sym_4202) (y : A.M.F) : (aux_sym_344 (g • y) : AuxNs3124 A m) = g • aux_sym_344 y := 
  AuxNs3124.ext fun ℓ => (congrArg (A.pl ℓ.1).aux_sym_344 (A.toAuxStruct53.eq_of_nnreal_lem_290 g _ y).symm).trans
    (A.aux_eq_lem_8588 ℓ.1 g _ 0 AuxNs423.o).1
private theorem aux_sym_1938 (y : A.M.F) : AuxNs355.auxDef_7301 (b y : AuxNs3124 A m → ℝ) := by
  intro p q t ht
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, aux_eq_lem_3870 p q ht]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  nlinarith [(A.pl ℓ.1).aux_sym_1938 y (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) t ht, aux_le_lem_3971 m ℓ.1]
private theorem aux_sym_5405 (y : A.M.F) : b y (aux_sym_363 : AuxNs3124 A m) = 0 := 
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).aux_eq_zero_lem_492 y)
private theorem aux_sym_1544 (t : ℝ≥0) (y : A.M.F) (p : AuxNs3124 A m) : b (t • y) p = t * b y p := by
  simp only [b, eq_of_nnreal_lem_486, Finset.mul_sum, mul_left_comm]
private theorem aux_sym_1591 (g : aux_sym_4202) (y : A.M.F) (p : AuxNs3124 A m) : b (g • y) (g • p) = b y p := 
  Finset.sum_congr rfl fun ℓ _ => congrArg (aux_sym_631 m ℓ.1 * ·) (A.aux_eq_lem_8588 ℓ.1 g 0 y (p.aux_sym_271 ℓ)).2
end AuxNs3124

def aux_sym_8607 (m : ℕ) : AuxNs3481 A :=
  { P := AuxNs3124 A m, o := .aux_sym_363, fld_1359 := AuxNs3124.aux_eq_lem_14539, ν := AuxNs3124.aux_sym_344,
    b := AuxNs3124.b }

theorem aux_lem_27465 {m : ℕ} (hm : 2 ≤ m) : (aux_sym_8607 A m).AuxNs263 := 
  ⟨AuxNs3124.aux_eq_lem_8588, AuxNs3124.dist_le_lem_381 hm, AuxNs3124.dist_eq_lem_128 hm, AuxNs3124.aux_sym_1938,
    AuxNs3124.aux_sym_5405 (m := m), AuxNs3124.aux_sym_1544, AuxNs3124.aux_sym_1591, AuxNs3124.aux_sym_2541 hm,
    AuxNs3124.aux_sym_10076 hm,
    AuxNs3124.dist_le_lem_137 hm⟩
end aux_sym_4249.AuxNs1028.AuxNs472
