module

public import Proofs.Topology.TendstoEventuallyNhdsDefs
import Proofs.Measure.MeasureIntegrableIntegralDefs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs472
open AuxStruct10 (aux_decl_429)

def aux_sym_631 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem aux_le_lem_3971 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ aux_sym_631 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem aux_lt_lem_1339 {m : ℕ} (ℓ : aux_decl_429 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem aux_lt_lem_289 {m : ℕ} (ℓ : aux_decl_429 m) : 0 < aux_sym_631 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_eq_lem_265 {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (aux_decl_429 m) fun ℓ => aux_sym_631 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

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
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).aux_sym_10069 n = 0} := ⟨A.fld_550 ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : aux_decl_429 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).aux_sym_10069 (n ℓ) = 0) : AuxNs3124 A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, aux_eq_zero_lem_1155 (h ℓ)⟩ : auxDef_9087 A ℓ.1)
@[simp] theorem aux_eq_lem_7344 (n : ∀ ℓ : aux_decl_429 m, A.X ℓ.1) (h) (ℓ : aux_decl_429 m) : (mk n h).aux_sym_271 ℓ = n ℓ := rfl
theorem ext {p q : AuxNs3124 A m} (h : ∀ ℓ, p.aux_sym_271 ℓ = q.aux_sym_271 ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem aux_sym_4449 (p q : AuxNs3124 A m) :
    dist p q ^ 2 = ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)).le, ← mul_pow]
  rfl

theorem aux_eq_lem_3870 (p q : AuxNs3124 A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : aux_decl_429 m) :
    (AuxNs355.aux_sym_3431 p q t).aux_sym_271 ℓ = AuxNs355.aux_sym_3431 (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) t :=
  (congrArg Subtype.val ((AuxNs355.aux_eq_lem_14714 p q ht ℓ).trans 
    (AuxNs355.aux_eq_lem_1275 (aux_sym_226 ℓ) (X := auxDef_9087 A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).aux_lem_15692.aux_eq_lem_4594 _ _ ht)

theorem dist_sum_le_lem (hm : 2 ≤ m) (p q : AuxNs3124 A m) :
    ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * dist (p.aux_sym_271 ℓ) (q.aux_sym_271 ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [aux_sym_4449, ← one_mul (∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * _), ← sum_eq_lem_265 hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(aux_lt_lem_1339 ℓ).ne']

def aux_sym_192 (g : aux_sym_4202) (p : AuxNs3124 A m) : AuxNs3124 A m :=
  mk (fun ℓ => g • p.aux_sym_271 ℓ) fun ℓ => (A.aux_eq_lem_12039 ℓ.1 g _).1.trans (p.aux_eq_zero_lem_366 ℓ)
theorem aux_sym_1759 (p : AuxNs3124 A m) : aux_sym_192 1 p = p := ext fun ℓ => one_smul _ (p.aux_sym_271 ℓ)
theorem aux_lem_29333 (g h : aux_sym_4202) (p : AuxNs3124 A m) : aux_sym_192 (g * h) p = aux_sym_192 g (aux_sym_192 h p) := ext fun ℓ => mul_smul g h (p.aux_sym_271 ℓ)
instance : MulAction aux_sym_4202 (AuxNs3124 A m) where
  smul := aux_sym_192
  one_smul := aux_sym_1759
  mul_smul := aux_lem_29333
@[simp] theorem aux_eq_lem_9751 (g : aux_sym_4202) (p : AuxNs3124 A m) (ℓ : aux_decl_429 m) : (g • p).aux_sym_271 ℓ = g • p.aux_sym_271 ℓ := rfl
theorem aux_lem_559 (g : aux_sym_4202) : Isometry fun p : AuxNs3124 A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, aux_sym_4449, aux_sym_4449]
  simp only [aux_eq_lem_9751, dist_smul]
instance : IsIsometricSMul aux_sym_4202 (AuxNs3124 A m) := ⟨aux_lem_559⟩
def aux_sym_363 : AuxNs3124 A m := mk (fun _ => AuxNs423.o) fun ℓ => (A.pl ℓ.1).aux_eq_zero_lem_1065
theorem aux_eq_lem_14539 (g : aux_sym_4202) : g • (aux_sym_363 : AuxNs3124 A m) = aux_sym_363 := ext fun ℓ => (A.aux_eq_lem_12039 ℓ.1 g AuxNs423.o).2
def aux_sym_344 (y : A.M.F) : AuxNs3124 A m :=
  mk (fun ℓ => (A.pl ℓ.1).aux_sym_344 ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).dist_nnreal_eq_zero_lem _ 0).2.1
def b (y : A.M.F) (p : AuxNs3124 A m) : ℝ := ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 * (A.pl ℓ.1).b y (p.aux_sym_271 ℓ)

variable (hm : 2 ≤ m)

private theorem eq_of_nnreal_lem_486 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).aux_sym_1544 t 0, aux_sym_6440.aux_eq_lem_6083]

include hm in
private theorem sum_eq_lem_518 (a : ℝ) :
    ∑ ℓ : aux_decl_429 m, aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_eq_lem_265 hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(aux_lt_lem_1339 ℓ).ne']

include hm in
private theorem dist_le_lem_381 (y y' : A.M.F) : dist (aux_sym_344 y : AuxNs3124 A m) (aux_sym_344 y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [aux_sym_4449, ← sum_eq_lem_518 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)).le
  exact (((A.pl ℓ.1).dist_nnreal_eq_zero_lem _ _).1.trans (aux_sym_6440.dist_le_lem_184 (A.pl ℓ.1).aux_sym_1852 _ _)).trans_eq (aux_sym_10020.dist_eq_of_nnreal_lem _ y y')

include hm in
private theorem dist_eq_lem_128 (y : A.M.F) : dist (aux_sym_344 y : AuxNs3124 A m) aux_sym_363 = aux_sym_10020.aux_sym_2804 y.aux_sym_2728 := by
  rw [← sq_eq_sq₀ dist_nonneg (aux_sym_10020.aux_sym_6881 _), aux_sym_4449, ← sum_eq_lem_518 hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [aux_sym_344, aux_sym_363, aux_eq_lem_7344, aux_sym_9762.dist_eq_lem_21, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.aux_eq_lem_14871, NNReal.coe_natCast]

include hm in
private theorem aux_sym_2541 (y y' : A.M.F) (p q : AuxNs3124 A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (dist_sum_le_lem hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (aux_le_lem_3971 _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).dist_nnreal_eq_zero_lem y y').2.2.2.2 _ _ (p.aux_eq_zero_lem_366 ℓ) (q.aux_eq_zero_lem_366 ℓ))).trans
    (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 (A.pl ℓ.1).aux_sym_1852 _ _) dist_nonneg)

include hm in
private theorem aux_sym_10076 (y z : A.M.F) : aux_sym_10020.aux_sym_6129 y.aux_sym_2728 z.aux_sym_2728 ≤ b y (aux_sym_344 z : AuxNs3124 A m) := by
  rw [← one_mul (aux_sym_10020.aux_sym_6129 _ _), ← sum_eq_lem_265 hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_step_38383 := ((A.pl ℓ.1).dist_eq_zero_lem_4 y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at h_step_38383
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h_step_38383 (aux_le_lem_3971 _ _)

include hm in
private theorem dist_le_lem_137 (y : A.M.F) (p : AuxNs3124 A m) :
    dist p (aux_sym_344 y) ^ 2 ≤ dist p aux_sym_363 ^ 2 + aux_sym_10020.aux_sym_2804 y ^ 2 - 2 * b y p := by
  rw [aux_sym_4449, aux_sym_4449, ← sum_eq_lem_518 hm (aux_sym_10020.aux_sym_2804 y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h_step_38383 := ((A.pl ℓ.1).dist_eq_zero_lem_4 ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.aux_eq_zero_lem_366 ℓ)
  have aux_sym_2728 := pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _)
    (aux_sym_6440.aux_le_lem_2853 (A.pl ℓ.1).aux_sym_1852 ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [eq_of_nnreal_lem_486, NNReal.coe_natCast] at h_step_38383
  rw [aux_sym_10020.aux_eq_lem_14871, NNReal.coe_natCast] at aux_sym_2728
  refine (mul_le_mul_of_nonneg_left (h_step_38383.trans (sub_le_sub_right (add_le_add_right aux_sym_2728 _) _))
    (div_pos (aux_lt_lem_289 ℓ) (aux_lt_lem_1339 ℓ)).le).trans_eq ?_
  simp only [aux_sym_363, aux_eq_lem_7344]
  field_simp [(aux_lt_lem_1339 ℓ).ne']

private theorem aux_eq_lem_8588 (g : aux_sym_4202) (y : A.M.F) : (aux_sym_344 (g • y) : AuxNs3124 A m) = g • aux_sym_344 y := ext fun ℓ => by
  refine Eq.trans ?_ (A.aux_eq_lem_8588 ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 AuxNs423.o).1
  rw [AuxStruct53.eq_of_nnreal_lem_290]
  rfl

private theorem aux_sym_1938 (y : A.M.F) : AuxNs355.auxDef_7301 (b y : AuxNs3124 A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, aux_eq_lem_3870 _ _ ht, mul_left_comm _ (aux_sym_631 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).aux_sym_1938 y _ _ t ht) (aux_le_lem_3971 _ _)

private theorem aux_sym_5405 (y : A.M.F) : b y (aux_sym_363 : AuxNs3124 A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).aux_eq_zero_lem_492 y)

private theorem aux_sym_1544 (t : ℝ≥0) (y : A.M.F) (p : AuxNs3124 A m) : b (t • y) p = t * b y p := by
  simp only [b, eq_of_nnreal_lem_486, Finset.mul_sum, mul_left_comm]

private theorem aux_sym_1591 (g : aux_sym_4202) (y : A.M.F) (p : AuxNs3124 A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.aux_eq_lem_8588 ℓ.1 g 0 y _).2
end AuxNs3124

def aux_sym_8607 (m : ℕ) : AuxNs3481 A :=
  { P := AuxNs3124 A m, o := .aux_sym_363, fld_1359 := AuxNs3124.aux_eq_lem_14539, ν := AuxNs3124.aux_sym_344, b := AuxNs3124.b }

theorem aux_lem_27465 {m : ℕ} (hm : 2 ≤ m) : (aux_sym_8607 A m).AuxNs263 where
  fld_1903 := AuxNs3124.aux_eq_lem_8588
  dist_fld_9 := AuxNs3124.dist_le_lem_381 hm
  dist_fld_11 := AuxNs3124.dist_eq_lem_128 hm
  aux_sym_1938 := AuxNs3124.aux_sym_1938
  aux_sym_5405 := AuxNs3124.aux_sym_5405 (A := A) (m := m)
  aux_sym_1544 := AuxNs3124.aux_sym_1544
  fld_1775 := AuxNs3124.aux_sym_1591
  aux_sym_2541 := AuxNs3124.aux_sym_2541 hm
  aux_sym_10076 := AuxNs3124.aux_sym_10076 hm
  dist_fld_8 := AuxNs3124.dist_le_lem_137 hm

end aux_sym_4249.AuxNs1028.AuxNs472
