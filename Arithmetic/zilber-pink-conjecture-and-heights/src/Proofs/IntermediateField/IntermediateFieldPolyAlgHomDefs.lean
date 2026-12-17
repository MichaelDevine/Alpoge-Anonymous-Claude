import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_6671.aux_sym_6091.AuxNs3154
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

structure AuxNs2491 (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop where
  prime : p.Prime
  lt : ‖(p : C)‖ < 1
  aux_sym_8326 : ∀ a : K, a ≠ 0 → ∃ n : ℤ, ‖algebraMap K C a‖ = ‖(p : C)‖ ^ n
structure Base (K C : Type) [Field K] [NormedField C] [Algebra K C] (p : ℕ) : Prop extends AuxNs2491 K C p where
  aux_sym_3853 : ∀ a : K, ‖algebraMap K C a‖ ≤ 1 → ∃ b : K, ‖algebraMap K C (a - b ^ p)‖ < 1
  iso : ∀ (σ : C ≃ₐ[K] C) x, ‖σ x‖ = ‖x‖
def intermediateFieldDef_6 (K C : Type) [Field K] [Field C] [Algebra K C] (p : ℕ) : IntermediateField K C := adjoin K {z | ∃ n, z ^ p ^ n = 1}

theorem aux_sym_266 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a + b‖ ≤ t := (norm_add_le_max a b).trans (max_le x y)
theorem aux_lem_490 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ t) : ‖a - b‖ ≤ t := by
  rw [sub_eq_add_neg]; exact aux_sym_266 x ((norm_neg b).trans_le y)
omit [IsUltrametricDist C] in
theorem aux_sym_351 {a b : C} {t : ℝ} (x : ‖a‖ ≤ t) (y : ‖b‖ ≤ 1) : ‖a * b‖ ≤ t :=
  (norm_mul a b).trans_le ((mul_le_of_le_one_right (norm_nonneg a) y).trans x)
omit [IsUltrametricDist C] in
theorem aux_sym_32 {a : C} (x : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := (norm_pow a n).trans_le (pow_le_one₀ (norm_nonneg a) x)
theorem aux_sym_94 {a b : C} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := (norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)
def AuxStruct4 (C : Type) [NormedField C] [IsUltrametricDist C] : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := aux_sym_351
  one_mem' := norm_one.le
  add_mem' := aux_sym_266
  zero_mem' := norm_zero.trans_le zero_le_one
  neg_mem' {x} h := (norm_neg x).trans_le h
theorem aux_sym_53 (hp : p.Prime) {a b : C} (x : ‖a‖ ≤ 1) (y : ‖b‖ ≤ 1) : ‖(a + b) ^ p - a ^ p - b ^ p‖ ≤ ‖(p : C)‖ * ‖b‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (⟨a, x⟩ : AuxStruct4 C) ⟨b, y⟩
  have e : (a + b) ^ p = a ^ p + b ^ p + p * a * b * r := congrArg Subtype.val hr
  rw [show (a + b) ^ p - a ^ p - b ^ p = p * b * (a * r) by rw [e]; ring]
  exact aux_sym_351 (norm_mul _ _).le (aux_sym_351 x r.2)
theorem aux_decl_17 {ι : Type} (s : Finset ι) (f : ι → C) {y : C} {t : ℝ} (t0 : 0 ≤ t) (hy : ‖y‖ ≤ 1)
    (h : ∀ i, ‖f i‖ ≤ 1 ∧ ‖f i - y‖ ≤ t) : ‖∏ i ∈ s, f i - y ^ s.card‖ ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using t0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, show f a * ∏ i ∈ s, f i - y ^ (s.card + 1) =
      (∏ i ∈ s, f i - y ^ s.card) * f a + (f a - y) * y ^ s.card by ring]
    exact aux_sym_266 (aux_sym_351 ih (h a).1) (aux_sym_351 (h a).2 (aux_sym_32 hy _))
theorem norm_le_lem_60 {u : C} (h : ‖u‖ ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ ‖u - 1‖ := by
  simpa using aux_decl_17 (Finset.range n) (fun _ => u) (norm_nonneg _) norm_one.le fun _ => ⟨h, le_rfl⟩
theorem aux_lem_11135 {ζ μ : C} {n : ℕ} (n0 : n ≠ 0) (h : IsPrimitiveRoot ζ n) (m : μ ^ n = 1) : ‖μ - 1‖ ≤ ‖ζ - 1‖ := by
  haveI := NeZero.mk n0
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one m
  exact norm_le_lem_60 (h.isOfFinOrder n0).norm_eq_one.le i
theorem norm_eq_of_prime_lem_3 (hp : p.Prime) {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ n * (p - 1)) = ‖(p : C)‖ := by
  haveI := Fact.mk hp
  have n0 := pow_pos hp.pos (n + 1)
  rw [← Polynomial.eval_one_cyclotomic_prime_pow (R := C) n, Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots h,
    Polynomial.eval_prod, norm_prod, ← Nat.totient_prime_pow_succ hp, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun μ m => ?_
  rw [mem_primitiveRoots n0] at m
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_sub_rev 1]
  exact le_antisymm (aux_lem_11135 n0.ne' m h.pow_eq_one) (aux_lem_11135 n0.ne' h m.pow_eq_one)

variable [CharZero C]
section
variable (B : AuxNs2491 K C p)
include B
omit [IsUltrametricDist C] in
theorem AuxNs2491.aux_sym_233 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 B.prime.ne_zero)
theorem AuxNs2491.aux_sym_196 {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) : 0 < ‖ζ - 1‖ ∧ ‖ζ - 1‖ < 1 := by
  have e := norm_eq_of_prime_lem_3 B.prime h
  have n0 : p ^ n * (p - 1) ≠ 0 := Nat.mul_ne_zero (pow_pos B.prime.pos n).ne' (by have := B.prime.two_le; omega)
  exact ⟨(norm_nonneg _).lt_of_ne' fun z => B.aux_sym_233.ne (by rw [← e, z, zero_pow n0]),
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (e.trans_lt B.lt)⟩
theorem AuxNs2491.aux_sym_6638 {r : ℝ} (hr : r < 1) : ∃ m, ∀ n ≥ m, ∀ ζ : C, IsPrimitiveRoot ζ (p ^ (n + 1)) → r < ‖ζ - 1‖ := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one B.aux_sym_233 hr
  refine ⟨m, fun n aux_sym_6281 ζ h => not_le.1 fun c => hm.not_ge ?_⟩
  have := B.prime.two_le
  rw [← norm_eq_of_prime_lem_3 B.prime h]
  exact (pow_le_pow_of_le_one (norm_nonneg _) (B.aux_sym_196 h).2.le ((aux_sym_6281.trans (Nat.lt_pow_self this).le).trans
    (Nat.le_mul_of_pos_right _ (by omega)))).trans (pow_le_pow_left₀ (norm_nonneg _) c m)
omit [IsUltrametricDist C] in
theorem AuxNs2491.rep {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {a : C} (ha : a ∈ K⟮ζ⟯) : ∃ g : Polynomial K,
    g.natDegree < p ^ n * (p - 1) ∧ a = ∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i := by
  have aux_sym_1371 : Polynomial.aeval ζ (Polynomial.cyclotomic (p ^ (n + 1)) K) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact h.isRoot_cyclotomic (pow_pos B.prime.pos _)
  have aux_sym_2279 : IsIntegral K ζ := ⟨_, Polynomial.cyclotomic.monic _ K, aux_sym_1371⟩
  obtain ⟨f, f1, f2⟩ := (adjoin.powerBasis aux_sym_2279).exists_eq_aeval ⟨a, ha⟩
  replace f1 : f.natDegree < p ^ n * (p - 1) := f1.trans_le ((Polynomial.natDegree_le_natDegree
    (minpoly.min K ζ (Polynomial.cyclotomic.monic _ K) aux_sym_1371)).trans_eq (by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ B.prime]))
  refine ⟨Polynomial.taylor 1 f, (Polynomial.natDegree_taylor f 1).trans_lt f1, ?_⟩
  refine Eq.trans ?_ ((Polynomial.aeval_def (ζ - 1) _).trans Polynomial.eval₂_eq_sum)
  rw [Polynomial.taylor_apply, Polynomial.aeval_comp]
  simpa using (congrArg Subtype.val f2).trans (Polynomial.aeval_algHom_apply (K⟮ζ⟯).val _ f).symm
theorem AuxNs2491.aux_sym_8686 {ζ : C} {n : ℕ} (h : IsPrimitiveRoot ζ (p ^ (n + 1))) {g : Polynomial K} (g1 : g.natDegree < p ^ n * (p - 1)) :
    ‖∑ i ∈ g.support, algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ =
      g.support.sup fun i => ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊ :=
  nnnorm_sum_eq_sup_of_pairwise_ne fun i hi j hj aux_sym_9412 e => aux_sym_9412 (by
    obtain ⟨aux_sym_7933, l1⟩ := B.aux_sym_196 h
    obtain ⟨x, hx⟩ := B.aux_sym_8326 _ (Polynomial.mem_support_iff.1 hi)
    obtain ⟨y, hy⟩ := B.aux_sym_8326 _ (Polynomial.mem_support_iff.1 hj)
    have aux_sym_7635 := (Polynomial.le_natDegree_of_mem_supp i hi).trans_lt g1
    have aux_sym_7167 := (Polynomial.le_natDegree_of_mem_supp j hj).trans_lt g1
    replace e := congrArg NNReal.toReal e
    simp only [coe_nnnorm, norm_mul, norm_pow, hx, hy, ← norm_eq_of_prime_lem_3 B.prime h] at e
    generalize p ^ n * (p - 1) = E at e aux_sym_7635 aux_sym_7167
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ aux_sym_7933.ne'] at e
    have := congrArg (· % (E : ℤ)) (zpow_right_injective₀ aux_sym_7933 l1.ne e)
    simp only [Int.mul_add_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt aux_sym_7635, Nat.mod_eq_of_lt aux_sym_7167] at this
    exact_mod_cast this)
end
omit [IsUltrametricDist C] in
theorem AuxNs2491.aux_decl_157 (hp : p.Prime) (lt : ‖(p : C)‖ < 1) (h : ∀ a : K, ‖algebraMap K C a‖ < 1 → ‖algebraMap K C a‖ ≤ ‖(p : C)‖) :
    AuxNs2491 K C p := ⟨hp, lt, fun a a0 => by
  have p0 : 0 < ‖(p : C)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨n, n1, aux_sym_6544⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 ((map_ne_zero (algebraMap K C)).2 a0)) ((one_lt_inv₀ p0).2 lt)
  rw [inv_zpow'] at n1 aux_sym_6544
  refine ⟨_, aux_sym_6544.eq_of_not_lt fun l => n1.not_ge ?_⟩
  have := h (a / p ^ (-(n + 1)))
  rw [map_div₀, map_zpow₀, map_natCast, norm_div, norm_zpow, div_lt_one (zpow_pos p0 _), div_le_iff₀ (zpow_pos p0 _),
    ← zpow_one_add₀ p0.ne', show 1 + -(n + 1) = -n by ring] at this
  exact this l⟩
theorem Base.aux_decl_229 (B : Base K C p) {ξ ζ : C} {n : ℕ} (h2 : IsPrimitiveRoot ξ (p ^ (1 + 1))) (h : IsPrimitiveRoot ζ (p ^ (n + 1 + 1)))
    (τ : C ≃ₐ[K] C) (ht : τ (ζ ^ p) = ζ ^ p) {a : C} (ha : a ∈ K⟮ζ⟯) : ‖τ a - a‖ ≤ ‖ξ - 1‖ * ‖a‖ := by
  classical
  have two := B.prime.two_le
  have n0 := pow_pos B.prime.pos (n + 1 + 1)
  obtain ⟨aux_sym_7933, l1⟩ := B.aux_sym_196 h
  have h_step_44865 := norm_pos_iff.1 aux_sym_7933
  have z0 := h.ne_zero n0.ne'
  have e1 : ‖ξ - 1‖ = ‖ζ - 1‖ ^ p ^ n := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 1).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [norm_eq_of_prime_lem_3 B.prime h2, ← pow_mul, ← mul_assoc, ← pow_add, norm_eq_of_prime_lem_3 B.prime h])
  have h1 : IsPrimitiveRoot (ζ ^ p ^ (n + 1)) (p ^ (0 + 1)) := h.pow n0 (by ring)
  have e2 : ‖ζ ^ p ^ (n + 1) - 1‖ = ‖ζ - 1‖ ^ p ^ (n + 1) := (pow_left_inj₀ (norm_nonneg _) (by positivity)
    (Nat.mul_ne_zero (pow_pos B.prime.pos 0).ne' (by omega : p - 1 ≠ 0))).1 (by
      rw [norm_eq_of_prime_lem_3 B.prime h1, ← pow_mul, ← mul_assoc, ← pow_add, norm_eq_of_prime_lem_3 B.prime h])
  obtain ⟨u, hu⟩ : ∃ u, τ (ζ - 1) = u * (ζ - 1) := ⟨_, (div_mul_cancel₀ _ h_step_44865).symm⟩
  have u1 : ‖u‖ = 1 := mul_right_cancel₀ aux_sym_7933.ne' (by rw [← norm_mul, ← hu, B.iso, one_mul])
  have aux_sym_8753 : ‖u - 1‖ ≤ ‖ξ - 1‖ := le_of_mul_le_mul_right (by
    rw [← norm_mul, sub_mul, ← hu, map_sub, map_one, show τ ζ - 1 - 1 * (ζ - 1) = (τ ζ / ζ - 1) * ζ by field_simp; ring, e1,
      ← pow_succ]
    refine aux_sym_351 ((aux_lem_11135 (by positivity) h1 (by
      rw [zero_add, pow_one, div_pow, ← map_pow, ht, div_self (pow_ne_zero _ z0)])).trans (e2.trans_le
        (pow_le_pow_of_le_one aux_sym_7933.le l1.le (Nat.pow_lt_pow_right two n.lt_succ_self)))) (h.isOfFinOrder n0.ne').norm_eq_one.le) aux_sym_7933
  obtain ⟨g, g1, g2⟩ := B.rep h ha
  have o := B.aux_sym_8686 h g1
  rw [← g2] at o
  conv_lhs => rw [g2, map_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
  rw [map_mul, map_pow, hu, τ.commutes, mul_pow, mul_left_comm, ← sub_one_mul, norm_mul]
  exact mul_le_mul ((norm_le_lem_60 u1.le i).trans aux_sym_8753) (NNReal.coe_le_coe.2 ((Finset.le_sup (f := fun i =>
    ‖algebraMap K C (g.coeff i) * (ζ - 1) ^ i‖₊) hi).trans_eq o.symm)) (norm_nonneg _) (norm_nonneg _)

end
end aux_sym_6671.aux_sym_6091.AuxNs3154
