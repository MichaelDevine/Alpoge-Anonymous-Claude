import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

structure ArtinGaloisNs1096 (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop where
  prime : p.Prime
  lt : ‖(p : C)‖ < 1
  matrix_linear_eq_lem_10600 : ∀ a : K, a ≠ 0 → ∃ n : ℤ, ‖algebraMap K C a‖ = ‖(p : C)‖ ^ n
structure Base (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop extends ArtinGaloisNs1096 K C p where
  abs_eq_lem_542 : ∀ a : K, ‖algebraMap K C a‖ ≤ 1 → ∃ b : K, ‖algebraMap K C (a - b ^ p)‖ < 1
  iso : ∀ (σ : C ≃ₐ[K] C) x, ‖σ x‖ = ‖x‖
def IsNormAbsExistsPred (K C : Type) [Field K] [Field C] [Algebra K C] (p : ℕ) : IntermediateField K C := adjoin K {z | ∃ n, z ^ p ^ n = 1}

theorem log_le_lem_14 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a + b‖ ≤ t := (norm_add_le_max a b).trans (max_le x y)
theorem combinatorics_graph_le_lem_32 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a - b‖ ≤ t := by
  rw [sub_eq_add_neg]; exact log_le_lem_14 x ((norm_neg b).trans_le y)
omit [IsUltrametricDist C] in
theorem tensor_liouville_le_lem_8 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ 1) : ‖a * b‖ ≤ t :=
  (norm_mul a b).trans_le ((mul_le_of_le_one_right (norm_nonneg a) y).trans x)
omit [IsUltrametricDist C] in
theorem artin_galois_le_of_nat_deg_lem {a : C} (x : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := (norm_pow a n).trans_le (pow_le_one₀ (norm_nonneg a) x)
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {a b : C} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := (norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)
def CoreArithmeticNs16 (C : Type) [NormedField C] [IsUltrametricDist C] : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := tensor_liouville_le_lem_8
  one_mem' := norm_one.le
  add_mem' := log_le_lem_14
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' {x} h := (norm_neg x).trans_le h
theorem matrix_linear_exists_lem (hp : p.Prime) {a b : C} (x : ‖a‖ ≤ 1) (y : ‖b‖ ≤ 1) : ‖(a + b) ^ p - a ^ p - b ^ p‖ ≤ ‖(p : C)‖ * ‖b‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨a, x⟩ : CoreArithmeticNs16 C) ⟨b, y⟩
  have e : (a + b) ^ p = a ^ p + b ^ p + p * a * b * r := congrArg Subtype.val hr
  rw [show (a + b) ^ p - a ^ p - b ^ p = p * b * (a * r) by rw [e]; ring]
  exact tensor_liouville_le_lem_8 (norm_mul _ _).le (tensor_liouville_le_lem_8 x r.2)
theorem abelian_heights_le_lem {ι : Type} (s : Finset ι) (f : ι → C) {y : C} {t : ℝ} (t0 : 0 ≤ t) (hy : ‖y‖ ≤ 1)
    (h : ∀ i, ‖f i‖ ≤ 1 ∧ ‖f i - y‖ ≤ t) : ‖∏ i ∈ s, f i - y ^ s.card‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, show f a * ∏ i ∈ s, f i - y ^ (s.card + 1) =
      (∏ i ∈ s, f i - y ^ s.card) * f a + (f a - y) * y ^ s.card by ring]
    exact log_le_lem_14 (tensor_liouville_le_lem_8 ih (h a).1) (tensor_liouville_le_lem_8 (h a).2 (artin_galois_le_of_nat_deg_lem hy _))
theorem norm_ne_zero_lem_12 {u : C} (h : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  simpa using abelian_heights_le_lem (Finset.range n) (fun _ => u) (norm_nonneg _) norm_one.le fun _ => ⟨h, le_rfl⟩
theorem norm_sum_le_lem_58 {ζ μ : C} {n : ℕ} (n0 : n ≠ 0) (h : IsPrimitiveRoot ζ n) (m : μ ^ n = 1) : ‖μ - 1‖ ≤ ‖ζ - 1‖ := by
  haveI := NeZero.mk n0
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one m
  exact norm_ne_zero_lem_12 (h.isOfFinOrder n0).norm_eq_one.le i
theorem norm_eq_of_prime_lem_10 (hp : p.Prime) {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ n * (p - 1)) = ‖(p : C)‖ := by
  haveI := Fact.mk hp
  have n0 := pow_pos hp.pos (n + 1)
  rw [← Polynomial.eval_one_cyclotomic_prime_pow (R := C) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun μ m => ?_
  rw [mem_primitiveRoots n0] at m
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_sub_rev 1]
  exact le_antisymm (norm_sum_le_lem_58 n0.ne' m h.pow_eq_one) (norm_sum_le_lem_58 n0.ne' h m.pow_eq_one)

variable [CharZero C]
section
variable (B : ArtinGaloisNs1096 K C p)
include B
omit [IsUltrametricDist C] in
theorem ArtinGaloisNs1096.nat_deg_exists_lem_2 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 B.prime.ne_zero)
theorem ArtinGaloisNs1096.matrix_linear_exists_of_poly_lem {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) : 0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 := by
  have e := norm_eq_of_prime_lem_10 B.prime h
  have n0 : p ^ n * (p - 1) ≠ 0 := Nat.mul_ne_zero (pow_pos B.prime.pos n).ne' (by have := B.prime.two_le; omega)
  exact ⟨(norm_nonneg _).lt_of_ne' fun z => B.nat_deg_exists_lem_2.ne (by rw [← e, z, zero_pow n0]),
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (e.trans_lt B.lt)⟩
theorem ArtinGaloisNs1096.tendsto_eq_lem_376 {r : ℝ} (hr : r < 1) : ∃ m, ∀ n ≥ m, ∀ ζ : C, IsPrimitiveRoot ζ (p ^ (n + 1)) → r < ‖ζ - 1‖ := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one B.nat_deg_exists_lem_2 hr
  refine ⟨m, fun n mvpolyPolySumDef_62 ζ h => not_le.1 fun c => hm.not_ge ?_⟩
  have := B.prime.two_le
  rw [← norm_eq_of_prime_lem_10 B.prime h]
  exact (pow_le_pow_of_le_one (norm_nonneg _) (B.matrix_linear_exists_of_poly_lem h).2.le ((mvpolyPolySumDef_62.trans (Nat.lt_pow_self this).le).trans
    (Nat.le_mul_of_pos_right _ (by omega)))).trans (pow_le_pow_left₀ (norm_nonneg _) c m)
omit [IsUltrametricDist C] in
theorem ArtinGaloisNs1096.rep {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {a : C} (ha : a ∈ K⟮ζ⟯) : ∃ g : Polynomial K,
    g.natDegree < p ^ n * (p - 1) ∧ a = ∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i := by
  have ideal_norm_ideal_iff_lem : Polynomial.aeval ζ (Polynomial.cyclotomic (p ^ (n + 1)) K) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact h.isRoot_cyclotomic (pow_pos B.prime.pos _)
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral K ζ := ⟨_, Polynomial.cyclotomic.monic _ K, ideal_norm_ideal_iff_lem⟩
  obtain ⟨f, f1, f2⟩ := (adjoin.powerBasis core_arithmetic_eq_of_matrix_lem_184).exists_eq_aeval ⟨a, ha⟩
  replace f1 : f.natDegree < p ^ n * (p - 1) := f1.trans_le ((Polynomial.natDegree_le_natDegree
    (minpoly.min K ζ (Polynomial.cyclotomic.monic _ K) ideal_norm_ideal_iff_lem)).trans_eq (by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ B.prime]))
  refine ⟨Polynomial.taylor 1 f, (Polynomial.natDegree_taylor f 1).trans_lt f1, ?_⟩
  refine Eq.trans ?_ ((Polynomial.aeval_def (ζ - 1) _).trans Polynomial.eval₂_eq_sum)
  rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
  simpa using (congrArg Subtype.val f2).trans (Polynomial.aeval_algHom_apply (K⟮ζ⟯).val _ f).symm
theorem ArtinGaloisNs1096.matrix_linear_eq_zero_lem_1342 {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {g : Polynomial K} (g1 : g.natDegree < p ^ n * (p - 1)) :
    ‖∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ =
      g.support.sup fun i => ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ :=
  nnnorm_sum_eq_sup_of_pairwise_ne fun i hi j hj mvpolyPolyAbsDef_78 e => mvpolyPolyAbsDef_78 (by
    obtain ⟨convexMeasureDef_642, l1⟩ := B.matrix_linear_exists_of_poly_lem h
    obtain ⟨x, hx⟩ := B.matrix_linear_eq_lem_10600 _ (Polynomial.mem_support_iff.1 hi)
    obtain ⟨y, hy⟩ := B.matrix_linear_eq_lem_10600 _ (Polynomial.mem_support_iff.1 hj)
    have core_arithmetic_le_lem_4728 := (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt g1
    have mvpolyPolyDef_950 := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt g1
    replace e := congrArg NNReal.toReal e
    simp only [coe_nnnorm, norm_mul, norm_pow, hx, hy, ← norm_eq_of_prime_lem_10 B.prime h] at e
    generalize p ^ n * (p - 1) = E at e core_arithmetic_le_lem_4728 mvpolyPolyDef_950
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ convexMeasureDef_642.ne'] at e
    have := congrArg (· % (E : ℤ)) (zpow_right_injective₀ convexMeasureDef_642 l1.ne e)
    simp only [Int.mul_add_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt core_arithmetic_le_lem_4728, Nat.mod_eq_of_lt mvpolyPolyDef_950] at this
    exact_mod_cast this)
end
omit [IsUltrametricDist C] in
theorem ArtinGaloisNs1096.convexMeasureDef_16 (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (h : ∀ a : K, ‖algebraMap K C a‖ < 1 → ‖algebraMap K C a‖ ≤ ‖(p : C)‖) :
    ArtinGaloisNs1096 K C p := ⟨hp, lt, fun a a0 => by
  have p0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨n, n1, polynomial_rings_not_lem_24⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 ((map_ne_zero (algebraMap K C)).2 a0)) ((one_lt_inv₀ p0).2 lt)
  rw [inv_zpow'] at n1 polynomial_rings_not_lem_24
  refine ⟨_, polynomial_rings_not_lem_24.eq_of_not_lt fun l => n1.not_ge ?_⟩
  have := h (a / p ^ (-(n + 1)))
  rw [map_div₀, map_zpow₀, map_natCast, norm_div, norm_zpow, div_lt_one (zpow_pos p0 _), div_le_iff₀ (zpow_pos p0 _),
    ← zpow_one_add₀ p0.ne', show 1 + -(n + 1) = -n by ring] at this
  exact this l⟩
theorem Base.combinatorics_graph_eq_lem_26 (B : Base K C p) {ξ ζ : C} {n : ℕ} (h2 : IsPrimitiveRoot ξ (p ^ (1 + 1))) (h : IsPrimitiveRoot ζ (p ^ (n + 1 + 1)))
    (τ : C ≃ₐ[K] C) (ht : τ (ζ ^ p) = ζ ^ p) {a : C} (ha : a ∈ K⟮ζ⟯) : ‖τ a - a‖ ≤ ‖ξ - 1‖ * ‖a‖ := by
  classical
  have two := B.prime.two_le
  have n0 := pow_pos B.prime.pos (n + 1 + 1)
  obtain ⟨convexMeasureDef_642, l1⟩ := B.matrix_linear_exists_of_poly_lem h
  have h_step_hyp_50664 := norm_pos_iff.1 convexMeasureDef_642
  have z0 := h.ne_zero n0.ne'
  have e1 : ‖ξ - 1‖ = ‖ζ - 1‖ ^ p ^ n := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 1).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [norm_eq_of_prime_lem_10 B.prime h2, ← pow_mul, ← mul_assoc, ← pow_add, norm_eq_of_prime_lem_10 B.prime h])
  have h1 : IsPrimitiveRoot (ζ ^ p ^ (n + 1)) (p ^ (0 + 1)) := h.pow n0 (by ring)
  have e2 : ‖ζ ^ p ^ (n + 1) - 1‖ = ‖ζ - 1‖ ^ p ^ (n + 1) := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 0).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [norm_eq_of_prime_lem_10 B.prime h1, ← pow_mul, ← mul_assoc, ← pow_add, norm_eq_of_prime_lem_10 B.prime h])
  obtain ⟨u, hu⟩ : ∃ u, τ (ζ - 1) = u * (ζ - 1) := ⟨_, (div_mul_cancel₀ _ h_step_hyp_50664).symm⟩
  have u1 : ‖u‖ = 1 := mul_right_cancel₀ convexMeasureDef_642.ne' (by rw [← norm_mul, ← hu, B.iso, one_mul])
  have core_arithmetic_eq_lem_20322 : ‖u - 1‖ ≤ ‖ξ - 1‖ := le_of_mul_le_mul_right (by
    rw [← norm_mul, sub_mul, ← hu, map_sub, map_one, show τ ζ - 1 - 1 * (ζ - 1) = (τ ζ / ζ - 1) * ζ by field_simp; ring, e1,
      ← pow_succ]
    refine tensor_liouville_le_lem_8 ((norm_sum_le_lem_58 (by positivity) h1 (by
      rw [zero_add, pow_one, div_pow, ← map_pow, ht, div_self (pow_ne_zero _ z0)])).trans (e2.trans_le
        (pow_le_pow_of_le_one convexMeasureDef_642.le l1.le (Nat.pow_lt_pow_right two n.lt_succ_self)))) (h.isOfFinOrder n0.ne').norm_eq_one.le) convexMeasureDef_642
  obtain ⟨g, g1, g2⟩ := B.rep h ha
  have o := B.matrix_linear_eq_zero_lem_1342 h g1
  rw [← g2] at o
  conv_lhs => rw [g2, map_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [map_mul, map_pow, hu, τ.commutes, mul_pow, mul_left_comm, ← sub_one_mul, norm_mul]
  exact mul_le_mul ((norm_ne_zero_lem_12 u1.le i).trans core_arithmetic_eq_lem_20322) (NNReal.coe_le_coe.2 ((Finset.le_sup (f := fun i =>
    ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊) hi).trans_eq o.symm)) (norm_nonneg _) (norm_nonneg _)

end
end PureShimura.ComplexAnalyticNs108.ArtinGaloisNs1388
