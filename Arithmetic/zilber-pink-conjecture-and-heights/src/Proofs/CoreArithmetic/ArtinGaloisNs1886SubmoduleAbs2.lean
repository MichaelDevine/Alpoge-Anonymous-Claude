import Proofs.MatrixLinear.MatrixLinearNs1454ConvexMeasureNs860

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.ArtinGaloisNs1886
open Filter Topology Finset
variable {p : ℕ} [Fact p.Prime] {S : ConvexMeasureNs860 p} {ζ : ℕ → S.Λ} {A : Subalgebra ℚ_[p] S.Λ} {γ g : S.G} {x : S.Λ} {r : ℝ}
  {N : Subgroup S.G}
theorem submoduleAbsDef_2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem tensorLiouvilleDef_20 : (0 : ℝ) < p := one_pos.trans submoduleAbsDef_2
theorem polynomial_rings_eq_lem_24 (g h : S.G) (x : S.Λ) : S.a (g * h) x = S.a g (S.a h x) := by rw [map_mul]; rfl
theorem polynomial_rings_le_lem_12 (x : S.Λ) : S.a 1 x = x := by rw [map_one]; rfl
theorem matrix_le_lem_102 {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {a b : E} (h : ‖a‖ ≤ r) (h' : ‖b‖ ≤ r) : ‖a - b‖ ≤ r :=
  (sub_eq_add_neg a b).symm ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ((norm_neg b).trans_le h'))
theorem IsInfPlaceFinPlaceEqPred {ι : Type} {s : Finset ι} {f : ι → S.Λ} (abelianHeightsDef_526 : 0 ≤ r) (h : ∀ i, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg abelianHeightsDef_526 fun i _ => h i
def SchemesCurvesNs30 (p : ℕ) [Fact p.Prime] : Prop := ∀ z w : ℚ_[p], ‖z - 1‖ < 1 → z ≠ 1 → ‖w - 1‖ ≤ ‖z - 1‖ → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
theorem den (matrixLinearDef_900 : IsMatrixPrimeNormExistsPred) (h : 2 < p) : SchemesCurvesNs30 p := fun z w a b c ε d =>
  (matrixLinearDef_900 p ⟨ℚ_[p], Unit, 1, 1, ∅⟩ Empty 1 z (inferInstanceAs (CompleteSpace ℚ_[p])) h (fun i => i.elim) a b).2 w ε c d
def complex_analytic_eq_lem_4 (S : ConvexMeasureNs860 p) (g : S.G) : ℚ_[p] := (S.χ g : ℤ_[p])
theorem core_arithmetic_eq_lem_2722 (k : ℕ) : complex_analytic_eq_lem_4 S (γ ^ k) = complex_analytic_eq_lem_4 S γ ^ k := by simp [complex_analytic_eq_lem_4]
theorem prod_eq_lem_84 (g : S.G) : S.z g = complex_analytic_eq_lem_4 S g - 1 := rfl
theorem matrix_linear_ne_zero_lem_212 (h : S.χ γ ≠ 1) : complex_analytic_eq_lem_4 S γ ≠ 1 := fun e => h (Units.ext (Subtype.ext e))
def CoreArithmeticNs3798 (S : ConvexMeasureNs860 p) : AddSubgroup S.Λ where
  carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ g, ‖S.z g‖ ≤ ε → S.a g x = x}
  zero_mem' := ⟨1, one_pos, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨ε, a, b⟩ ⟨ε', a', b'⟩ => ⟨_, lt_min a a', fun g h => by
    rw [map_add, b g (h.trans (min_le_left _ _)), b' g (h.trans (min_le_right _ _))]⟩
  neg_mem' := fun ⟨ε, a, b⟩ => ⟨ε, a, fun g h => by rw [map_neg, b g h]⟩
theorem CoreArithmeticNs3798.abs_exists_lem (h : x ∈ CoreArithmeticNs3798 S) : S.SchemesCurvesNs450 S.χ.ker x := fun g u => h.elim fun _ b => b.2 g (by
  rw [ConvexMeasureNs860.z, MonoidHom.mem_ker.1 u]; simpa using b.1.le)
def IsCoreArithmeticEqPred2670 (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) (r : ℝ) : AddSubgroup S.Λ :=
  .closure {w | ∃ c ∈ A, ∃ j i, S.SchemesCurvesNs450 ⊤ c ∧ ‖c‖ ≤ r ∧ w = c * ζ j ^ i}
theorem core_arithmetic_eq_lem_10910 (c : ℚ_[p]) {r' : ℝ} (e : ‖c‖ * r ≤ r') (h : x ∈ IsCoreArithmeticEqPred2670 ζ A r) : c • x ∈ IsCoreArithmeticEqPred2670 ζ A r' :=
  (AddSubgroup.closure_le ((IsCoreArithmeticEqPred2670 ζ A r').comap (DistribSMul.toAddMonoidHom S.Λ c))).2 (by
    rintro _ ⟨d, a, j, i, f, n, rfl⟩
    exact AddSubgroup.subset_closure ⟨c • d, A.smul_mem a c, j, i, fun g u => by rw [map_smul, f g u],
      (norm_smul c d).trans_le ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans e), (smul_mul_assoc c d _).symm⟩) h
def mvpoly_poly_eq_lem_4 (N : Subgroup S.G) (x : S.Λ) : S.Λ := ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x
theorem core_arithmetic_eq_lem_8 (h : S.SchemesCurvesNs450 (N ⊓ S.χ.ker) x) (u : S.χ.ker) : S.a (u : S.χ.ker ⧸ N.subgroupOf S.χ.ker).out.1 x = S.a u.1 x := by
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf S.χ.ker) u
  rw [e, Subgroup.coe_mul, polynomial_rings_eq_lem_24, h n.1.1 ⟨n.2, n.1.2⟩]
theorem cont_eq_lem_40 {y : S.Λ} (h : S.SchemesCurvesNs450 N x) (h' : S.SchemesCurvesNs450 N y) : S.SchemesCurvesNs450 N (x * y) := fun g u => by rw [map_mul, h g u, h' g u]

variable (T : S.IsMatrixLinearEqPred1230 ζ A)
include T
theorem matrix_linear_le_lem_368 (g : S.G) : Continuous (S.a g) := (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous
theorem deriv_coeff_abs_mem_lem (j k : ℕ) : ζ (k + j) ^ p ^ j = ζ k := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, (T.IsMvpolyPolyCoeffNeZeroPred.2.2 _).1, ih]
theorem arithmeticAction {j n : ℕ} (h : ‖complex_analytic_eq_lem_4 S g - n‖ ≤ (p : ℝ) ^ (-j : ℤ)) : S.a g (ζ j) = ζ j ^ n := by
  have o : ζ j ^ p ^ j = 1 := by simpa [T.IsMvpolyPolyCoeffNeZeroPred.1] using deriv_coeff_abs_mem_lem T j 0
  have a := (PadicInt.norm_le_pow_iff_mem_span_pow _ j).2 ((S.χ g).1.appr_spec j)
  have b : ‖(S.χ g).1 - n‖ ≤ (p : ℝ) ^ (-j : ℤ) := h
  have : (S.χ g).1.appr j ≡ n [MOD p ^ j] := (Nat.modEq_iff_dvd).2 (by
    rw [Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa using matrix_le_lem_102 a b)
  rw [(T.IsMvpolyPolyCoeffNeZeroPred.2.2 j).2.2, pow_eq_pow_mod _ o, this, ← pow_eq_pow_mod _ o]
theorem artin_galois_eq_lem_6336 (abelianHeightsDef_526 : 0 ≤ r) (h : x ∈ IsCoreArithmeticEqPred2670 ζ A r) : x ∈ CoreArithmeticNs3798 S ∧ ‖x‖ ≤ r ∧ ∀ g, S.a g x ∈ IsCoreArithmeticEqPred2670 ζ A r := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨c, a, j, i, f, n, rfl⟩ := h
    exact ⟨⟨_, zpow_pos tensorLiouvilleDef_20 (-j : ℤ), fun g u => by rw [map_mul, map_pow, f g trivial, arithmeticAction T (n := 1) (by simpa [prod_eq_lem_84] using u), pow_one]⟩,
      (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ((norm_pow_le _ _).trans
        (pow_le_one₀ (norm_nonneg _) (T.IsMvpolyPolyCoeffNeZeroPred.2.2 j).2.1))).trans n), fun g => AddSubgroup.subset_closure
      ⟨c, a, j, _, f, n, by rw [map_mul, map_pow, f g trivial, (T.IsMvpolyPolyCoeffNeZeroPred.2.2 j).2.2, ← pow_mul]⟩⟩
  | zero => exact ⟨zero_mem _, norm_zero.trans_le abelianHeightsDef_526, fun g => (map_zero (S.a g)).symm ▸ zero_mem _⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.2.1 b.2.1),
      fun g => (map_add (S.a g) _ _).symm ▸ add_mem (a.2.2 g) (b.2.2 g)⟩
  | neg _ _ a => exact ⟨neg_mem a.1, (norm_neg _).trans_le a.2.1, fun g => (map_neg (S.a g) _).symm ▸ neg_mem (a.2.2 g)⟩
theorem abs_mem_of_norm_lem (a : x ∈ A) (f : S.SchemesCurvesNs450 S.χ.ker x) (n : ‖x‖ ≤ r) : x ∈ IsCoreArithmeticEqPred2670 ζ A (p ^ 2 * r) := by
  rcases n.eq_or_lt' |>.imp_right id, eq_or_ne x 0 with ⟨-, rfl | z⟩
  · exact zero_mem _
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 z) (submoduleAbsDef_2 (p := p))
  have c0 : (p : ℚ_[p]) ^ (k + 1) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [← inv_smul_smul₀ c0 x]
  refine core_arithmetic_eq_lem_10910 _ ?_ (T.cyc _ (A.smul_mem a _) (fun g u => by rw [map_smul, f g u]) ?_)
  · rw [norm_inv, Padic.norm_p_zpow, zpow_neg, inv_inv, zpow_add_one₀ tensorLiouvilleDef_20.ne', mul_assoc, ← pow_two, mul_comm]
    exact mul_le_mul_of_nonneg_left (linear_recurrence_eq_lem_486.le.trans n) (by positivity)
  · rw [norm_smul, Padic.norm_p_zpow, zpow_neg, inv_mul_le_one₀ (zpow_pos tensorLiouvilleDef_20 _)]
    exact linear_recurrence_eq_lem_500
theorem mvpoly_poly_eq_lem_20 {w : S.Λ} (h : w ∈ CoreArithmeticNs3798 S) (f : S.a γ (S.a γ w - w) = S.a γ w - w) : S.a γ w - w = 0 := by
  obtain ⟨ε, e, h⟩ := h
  obtain ⟨N, n, q⟩ := T.polynomial_rings_prop_of_mvpoly_poly_lem_412 ε e
  obtain ⟨_, i, -⟩ := T.matrix_linear_prop_lem_2132 N n
  have k : ∀ k : ℕ, S.a (γ ^ k) w = w + (k : ℚ_[p]) • (S.a γ w - w) := fun k => by
    induction k with
    | zero => rw [pow_zero, polynomial_rings_le_lem_12, Nat.cast_zero, zero_smul, add_zero]
    | succ k ih => rw [pow_succ', polynomial_rings_eq_lem_24, ih, map_add, map_smul, f, Nat.cast_succ]; module
  have := k N.index
  rw [h _ (q _ (N.pow_index_mem γ)), left_eq_add] at this
  exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 i.index_ne_zero)
theorem norm_sum_le_lem_138 (n : N ∈ S.𝒪) : ∃ _ : Fintype (S.χ.ker ⧸ N.subgroupOf S.χ.ker), (∀ x, mvpoly_poly_eq_lem_4 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x) ∧
    (∀ x, ‖mvpoly_poly_eq_lem_4 N x‖ ≤ ‖x‖) ∧ ∀ x, S.SchemesCurvesNs450 (N ⊓ S.χ.ker) x → S.SchemesCurvesNs450 S.χ.ker (mvpoly_poly_eq_lem_4 N x) ∧ ∀ γ ∈ N, S.a γ (mvpoly_poly_eq_lem_4 N x) = mvpoly_poly_eq_lem_4 N (S.a γ x) := by
  obtain ⟨nm, i, -⟩ := T.matrix_linear_prop_lem_2132 N n
  letI := Fintype.ofFinite (S.χ.ker ⧸ N.subgroupOf S.χ.ker)
  have e : ∀ x, mvpoly_poly_eq_lem_4 N x = ∑ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 x := fun x => finsum_eq_sum_of_fintype _
  refine ⟨this, e, fun x => e x ▸ IsInfPlaceFinPlaceEqPred (norm_nonneg _) fun c => (T.iso _ x).le, fun x f => ⟨fun g u => ?_, fun γ u => ?_⟩⟩
  · rw [e, map_sum]
    refine Fintype.sum_equiv (MulAction.toPerm (⟨g, u⟩ : S.χ.ker)) _ _ fun c => ?_
    rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, core_arithmetic_eq_lem_8 f, ← polynomial_rings_eq_lem_24]
    rfl
  · rw [e, e, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← polynomial_rings_eq_lem_24, ← polynomial_rings_eq_lem_24, show γ * c.out.1 = c.out.1 * γ * (γ⁻¹ * (c.out.1⁻¹ * γ * c.out.1)) by group, polynomial_rings_eq_lem_24 _ (_ * _), f _
      (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem u) (nm.conj_mem' _ u _), by simp [MonoidHom.mem_ker]⟩)]
theorem artin_galois_exists_lem_8 (f : S.SchemesCurvesNs450 S.χ.ker x) {ε : ℝ} (e : 0 < ε) : ∃ y ∈ A, S.SchemesCurvesNs450 S.χ.ker y ∧ ‖x - y‖ ≤ ε := by
  obtain ⟨y, a, d⟩ := T.matrix_linear_le_lem_2338.1.exists_dist_lt x (div_pos e (tensorLiouvilleDef_20 (p := p)))
  obtain ⟨N, n, q⟩ := (T.matrix_linear_le_lem_2338.2 y a).2
  obtain ⟨_, _, _, α, b, -, t⟩ := T.bas N n
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := b α (.inl rfl)
  obtain ⟨_, t1, t2, matrix_linear_le_lem_2088⟩ := norm_sum_le_lem_138 T n
  refine ⟨mvpoly_poly_eq_lem_4 N (α * y), t1 _ ▸ sum_mem fun c _ => (T.matrix_linear_le_lem_2338.2 _ (mul_mem mvpoly_poly_eq_lem_1986 a)).1 _, (matrix_linear_le_lem_2088 _ (cont_eq_lem_40 polynomial_rings_eq_lem_4406 fun g u => q g u.1)).1, ?_⟩
  rw [show x - mvpoly_poly_eq_lem_4 N (α * y) = mvpoly_poly_eq_lem_4 N (α * (x - y)) by
    refine (congrArg (· - _) ((one_mul x).symm.trans (congrArg (· * x) (show mvpoly_poly_eq_lem_4 N α = 1 from t).symm))).trans ?_
    rw [t1, t1, t1, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by rw [mul_sub, map_sub, map_mul _ α x, f _ c.out.2]]
  refine (t2 _).trans ((norm_mul_le _ _).trans ((mul_le_mul polynomial_rings_eq_lem_3516 ((dist_eq_norm x y).ge.trans d.le) (norm_nonneg _) tensorLiouvilleDef_20.le).trans_eq ?_))
  exact mul_div_cancel₀ _ tensorLiouvilleDef_20.ne'
variable (deriv_norm_integral_le_lem_2 : SchemesCurvesNs30 p) (matrix_linear_mem_lem_1776 : ‖S.z γ‖ < 1) (z0 : S.χ γ ≠ 1)
include deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0
theorem polynomial_rings_exists_lem (n : N ∈ S.𝒪 ∨ N = ⊤) (u : γ ∈ N) (f : S.SchemesCurvesNs450 (N ⊓ S.χ.ker) x) (h : S.a γ x = x) (v : g ∈ N) (l : ‖S.z g‖ ≤ ‖S.z γ‖) :
    S.a g x = x := sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  obtain ⟨y, a, d⟩ := T.matrix_linear_le_lem_2338.1.exists_dist_lt x e
  obtain ⟨N₁, n₁, q⟩ := (T.matrix_linear_le_lem_2338.2 y a).2
  obtain ⟨N₂, n₂, le⟩ : ∃ N₂ ∈ S.𝒪, N₂ ≤ N₁ ⊓ N := n.elim ((T.matrix_linear_prop_lem_2132 N₁ n₁).2.2.1 N) fun n => ⟨N₁, n₁, by simp [n]⟩
  obtain ⟨δ, d0, s⟩ := (T.matrix_linear_prop_lem_2132 N₂ n₂).2.2.2
  obtain ⟨k, hk⟩ := deriv_norm_integral_le_lem_2 _ (complex_analytic_eq_lem_4 S g) matrix_linear_mem_lem_1776 (matrix_linear_ne_zero_lem_212 z0) l δ d0
  obtain ⟨g', m, e'⟩ := s (S.χ (g * (γ ^ k)⁻¹)) (by
    rw [← mul_one ‖_‖, ← PadicInt.norm_units (S.χ (γ ^ k)), ← norm_mul, sub_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right,
      one_mul, norm_sub_rev]
    exact (congrArg (‖· - _‖) (core_arithmetic_eq_lem_2722 k)).trans_le hk)
  have tensorPower : ∀ k : ℕ, S.a (γ ^ k) x = x := fun k => by
    induction k with
    | zero => rw [pow_zero, polynomial_rings_le_lem_12]
    | succ k ih => rw [pow_succ, polynomial_rings_eq_lem_24, h, ih]
  rw [show g = g' * (g'⁻¹ * (g * (γ ^ k)⁻¹) * γ ^ k) by group, polynomial_rings_eq_lem_24, polynomial_rings_eq_lem_24, tensorPower, f _ (Subgroup.mem_inf.2 ⟨mul_mem (inv_mem
    (Subgroup.mem_inf.1 (le m)).2) (mul_mem v (inv_mem (pow_mem u k))), by
      rw [MonoidHom.mem_ker, map_mul, ← e', map_inv, inv_mul_cancel]⟩), zero_add,
    show S.a g' x - x = S.a g' (x - y) - (x - y) by rw [map_sub, q _ (le m).1]; ring]
  rw [dist_eq_norm] at d
  exact matrix_le_lem_102 ((T.iso _ _).trans_le d.le) d.le))
theorem matrix_linear_exists_lem_22 (abelianHeightsDef_526 : 0 ≤ r) (h : x ∈ IsCoreArithmeticEqPred2670 ζ A r) :
    ∃ x₀ ∈ IsCoreArithmeticEqPred2670 ζ A r, ∃ y ∈ IsCoreArithmeticEqPred2670 ζ A (p * r), S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) := by
  induction h using AddSubgroup.closure_induction with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, map_zero _, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    obtain ⟨_, mvpoly_poly_eq_lem_1986, y', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩ := b
    exact ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, _, add_mem a2 polynomial_rings_eq_lem_4406, by rw [map_add, a3, polynomial_rings_eq_lem_3516], by rw [map_add]; ring⟩
  | neg _ _ a =>
    obtain ⟨_, a1, y, a2, a3, rfl⟩ := a
    exact ⟨_, neg_mem a1, _, neg_mem a2, by rw [map_neg, a3], by rw [map_neg]; ring⟩
  | mem _ h =>
  obtain ⟨c, a, j, i, f, n, rfl⟩ := h
  have m : ∀ j i, c * ζ j ^ i ∈ IsCoreArithmeticEqPred2670 ζ A r := fun j i => AddSubgroup.subset_closure ⟨c, a, j, i, f, n, rfl⟩
  have hp : p.Prime := Fact.out
  induction j generalizing i with
  | zero => exact ⟨_, m 0 i, 0, zero_mem _, by rw [T.IsMvpolyPolyCoeffNeZeroPred.1, one_pow, mul_one, f _ trivial], by simp⟩
  | succ j ih =>
  by_cases d : p ∣ i
  · obtain ⟨i, rfl⟩ := d
    rw [pow_mul, (T.IsMvpolyPolyCoeffNeZeroPred.2.2 j).1]
    exact ih i
  by_cases l : ‖S.z γ‖ < (p : ℝ) ^ (-j : ℤ)
  · refine ⟨_, m (j + 1) i, 0, zero_mem _, ?_, by simp⟩
    rw [map_mul, map_pow, f _ trivial, arithmeticAction T (n := 1) (j := j + 1) ((Padic.norm_le_pow_iff_norm_lt_pow_add_one _ _).2 (by simpa [prod_eq_lem_84] using l)), pow_one]
  obtain ⟨k, hk⟩ := deriv_norm_integral_le_lem_2 (complex_analytic_eq_lem_4 S γ) (1 + p ^ j : ℕ) matrix_linear_mem_lem_1776 (matrix_linear_ne_zero_lem_212 z0) (by simpa [prod_eq_lem_84] using l) _ (zpow_pos (tensorLiouvilleDef_20 (p := p)) (-(j + 1 : ℕ) : ℤ))
  have e1 : ζ (j + 1) ^ p ^ j = ζ 1 := add_comm 1 j ▸ deriv_coeff_abs_mem_lem T j 1
  have e0 : ζ 1 ^ p = 1 := (T.IsMvpolyPolyCoeffNeZeroPred.2.2 0).1.trans T.IsMvpolyPolyCoeffNeZeroPred.1
  have ideal_zmod_eventually_lem : j ≠ 0 := fun e => l (by simpa [e] using matrix_linear_mem_lem_1776)
  have b := arithmeticAction T (core_arithmetic_eq_lem_2722 (γ := γ) k ▸ hk)
  rw [pow_add, pow_one, e1] at b
  have b' : S.a (γ ^ k) (ζ 1) = ζ 1 := by
    rw [← e1, map_pow, b, mul_pow, ← Nat.succ_pred_eq_of_ne_zero ideal_zmod_eventually_lem, pow_succ' p, pow_mul (ζ 1), e0, one_pow, mul_one]
  have id : ∀ (η : S.Λ) (q : ℕ), (η - 1) * ∑ s ∈ range q, s • η ^ s = q • η ^ q - η * ∑ s ∈ range q, η ^ s := fun η q => by
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ, sum_range_succ, mul_add, ih]; simp only [nsmul_eq_mul]; push_cast; ring
  have pc : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have s0 : ∑ s ∈ range p, (ζ 1 ^ i) ^ s = 0 := by
    obtain ⟨i', -, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hp.coprime_iff_not_dvd.2 d).symm hp.one_lt
    obtain ⟨t, ht⟩ := sub_one_dvd_pow_sub_one (ζ 1 ^ i) i'
    have q := id (ζ 1) p
    rw [← pow_mul, pow_eq_pow_mod _ e0, e, pow_one] at ht
    rw [T.IsMvpolyPolyCoeffNeZeroPred.2.1, e0, mul_zero, sub_zero] at q
    refine (smul_eq_zero.1 (?_ : (p : ℚ_[p]) • (_ : S.Λ) = 0)).resolve_left pc
    rw [Nat.cast_smul_eq_nsmul, ← mul_one (∑ s ∈ range p, _), ← mul_smul_comm, ← q]
    conv_lhs => congr; rfl; congr; rw [ht]
    rw [mul_assoc, ← mul_assoc, geom_sum_mul, pow_right_comm, e0, one_pow, sub_self, zero_mul]
  have sumDef_200 : (p : ℚ_[p])⁻¹ • ∑ s ∈ range p, s • (c * ζ (j + 1) ^ i * (ζ 1 ^ i) ^ s) ∈ IsCoreArithmeticEqPred2670 ζ A (p * r) :=
    core_arithmetic_eq_lem_10910 _ (by rw [norm_inv, Padic.norm_p, inv_inv]) (sum_mem fun s _ => nsmul_mem (by
      rw [← e1, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; exact m _ _) _)
  refine ⟨0, zero_mem _, _, sum_mem (t := range k) fun s _ => (artin_galois_eq_lem_6336 T (mul_nonneg tensorLiouvilleDef_20.le abelianHeightsDef_526) sumDef_200).2.2 (γ ^ s), map_zero _, ?_⟩
  rw [zero_add, map_sum, ← sum_sub_distrib]
  simp only [← polynomial_rings_eq_lem_24, ← pow_succ']
  rw [sum_range_sub (fun s => S.a (γ ^ s) _), pow_zero, polynomial_rings_le_lem_12, map_smul, ← smul_sub, eq_inv_smul_iff₀ pc]
  simp only [map_sum, map_nsmul, map_mul, map_pow (S.a (γ ^ k)), b, b', f _ trivial, ← mul_smul_comm, ← mul_sum]
  have q := id (ζ 1 ^ i) p
  rw [s0, pow_right_comm, e0, one_pow, mul_zero, sub_zero] at q
  rw [Nat.cast_smul_eq_nsmul, mul_pow, nsmul_eq_mul]
  rw [nsmul_eq_mul] at q
  linear_combination -(c * ζ (j + 1) ^ i) * q
theorem sum_ne_zero_of_abs_lem (a : x ∈ A) (f : S.SchemesCurvesNs450 S.χ.ker x) (n : ‖S.a γ x - x‖ ≤ r) : ∃ y ∈ IsCoreArithmeticEqPred2670 ζ A (p * (p ^ 2 * r)), S.a γ (x - y) = x - y := by
  have abelianHeightsDef_526 := mul_nonneg (sq_nonneg (p : ℝ)) ((norm_nonneg _).trans n)
  have s := artin_galois_eq_lem_6336 T (by positivity) (abs_mem_of_norm_lem T a f le_rfl)
  obtain ⟨v, -, y, b, c, d⟩ := matrix_linear_exists_lem_22 T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 abelianHeightsDef_526 (abs_mem_of_norm_lem T (sub_mem ((T.matrix_linear_le_lem_2338.2 x a).1 γ) a)
    (CoreArithmeticNs3798.abs_exists_lem (sub_mem (artin_galois_eq_lem_6336 T (by positivity) (s.2.2 γ)).1 s.1)) n)
  have e : S.a γ (x - y) - (x - y) = v := by rw [map_sub]; linear_combination d
  exact ⟨y, b, sub_eq_zero.1 (mvpoly_poly_eq_lem_20 T (sub_mem s.1 (artin_galois_eq_lem_6336 T (mul_nonneg tensorLiouvilleDef_20.le abelianHeightsDef_526) b).1) (by rw [e, c]))⟩
theorem zmod_exists_lem_60 (f : S.SchemesCurvesNs450 S.χ.ker x) (h : S.a γ (S.a γ x - x) = S.a γ x - x) : S.a γ x = x :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => by
  have q : (1 : ℝ) ≤ p * p ^ 2 := one_le_mul_of_one_le_of_one_le submoduleAbsDef_2.le (one_le_pow₀ submoduleAbsDef_2.le)
  obtain ⟨x', a, f', d⟩ := artin_galois_exists_lem_8 T f (div_pos e (one_pos.trans_le q))
  have s := artin_galois_eq_lem_6336 T (by positivity) (abs_mem_of_norm_lem T a f' le_rfl)
  have d1 := matrix_le_lem_102 ((T.iso γ _).trans_le d) d
  obtain ⟨y, b, c⟩ := sum_ne_zero_of_abs_lem T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 (sub_mem ((T.matrix_linear_le_lem_2338.2 x' a).1 γ) a) (CoreArithmeticNs3798.abs_exists_lem (sub_mem (artin_galois_eq_lem_6336 T (by positivity) (s.2.2 γ)).1 s.1))
    (le_of_eq_of_le (congrArg norm (by simp only [map_sub] at h ⊢; linear_combination h)) (matrix_le_lem_102 d1 ((T.iso γ _).trans_le d1)))
  rw [← mul_assoc, mul_div_cancel₀ _ (one_pos.trans_le q).ne'] at b
  obtain ⟨y₀, matrix_linear_eq_lem_4104, y', mvpoly_poly_eq_lem_1986, c0, c1⟩ := matrix_linear_exists_lem_22 T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 e.le b
  have k : S.a γ (x' - y') - (x' - y') = S.a γ x' - x' - y + y₀ := by rw [map_sub]; linear_combination c1
  have := mvpoly_poly_eq_lem_20 T (γ := γ) (sub_mem s.1 (artin_galois_eq_lem_6336 T (mul_nonneg tensorLiouvilleDef_20.le e.le) mvpoly_poly_eq_lem_1986).1) (by rw [k, map_add, c, c0])
  rw [zero_add, show S.a γ x - x = S.a γ (x - x') - (x - x') - (y₀ - y) by rw [map_sub]; linear_combination this - k]
  exact matrix_le_lem_102 (d1.trans (div_le_self e.le q)) (matrix_le_lem_102 (artin_galois_eq_lem_6336 T e.le matrix_linear_eq_lem_4104).2.1 (artin_galois_eq_lem_6336 T e.le b).2.1)))
theorem primeCardDef [CompleteSpace S.Λ] (f : S.SchemesCurvesNs450 S.χ.ker x) : ∃ x₀ y, S.SchemesCurvesNs450 S.χ.ker y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧
    ‖x₀‖ ≤ p ^ 3 * ‖x‖ ∧ ‖y‖ ≤ p ^ 3 * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | z
  · exact ⟨0, 0, f, map_zero _, by simp, by simp, by simp⟩
  have o : ∀ n : ℕ, 0 < ‖x‖ * 2⁻¹ ^ n := fun n => mul_pos (norm_pos_iff.2 z) (by positivity)
  have : ∀ n : ℕ, ∃ y ∈ A, S.SchemesCurvesNs450 S.χ.ker y ∧ ‖x - y‖ ≤ ‖x‖ * 2⁻¹ ^ n ∧ (n = 0 → y = 0) := fun n => n.casesOn
    ⟨0, zero_mem _, fun _ _ => map_zero _, by simp, fun _ => rfl⟩ fun n => (artin_galois_exists_lem_8 T f (o _)).imp fun _ h => ⟨h.1, h.2.1, h.2.2, nofun⟩
  choose u a f' d u0 using this
  choose v _ y b c e using fun n => matrix_linear_exists_lem_22 T deriv_norm_integral_le_lem_2 matrix_linear_mem_lem_1776 z0 (mul_nonneg (sq_nonneg _) (o n).le) (abs_mem_of_norm_lem T (sub_mem (a (n + 1)) (a n))
    (fun g w => by rw [map_sub, f' _ g w, f' _ g w]) (le_of_eq_of_le (congrArg norm (by ring)) (matrix_le_lem_102 (d n) ((d (n + 1)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) (norm_nonneg _))))))
  have b' := fun n => artin_galois_eq_lem_6336 T (mul_nonneg tensorLiouvilleDef_20.le (mul_nonneg (sq_nonneg _) (o n).le)) (b n)
  have n1 : ∀ n, ‖y n‖ ≤ p ^ 3 * ‖x‖ * 2⁻¹ ^ n := fun n => (b' n).2.1.trans_eq (by ring)
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => ∑ i ∈ range n, y i) 2⁻¹ _ (by norm_num)
    fun n => by rw [dist_comm, dist_eq_norm, sum_range_succ, add_sub_cancel_left]; exact n1 n)
  have polynomial_rings_not_lem_24 : ‖Y‖ ≤ p ^ 3 * ‖x‖ := le_of_tendsto' hY.norm fun n => IsInfPlaceFinPlaceEqPred (by positivity) fun i =>
    (n1 i).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have core_arithmetic_eq_lem_19620 : Tendsto u atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_sub_rev _ _).trans_le (d n)) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul ‖x‖))
  have t0 : Tendsto (fun n => ∑ i ∈ range n, v i) atTop (𝓝 (x - (S.a γ Y - Y))) :=
    (core_arithmetic_eq_lem_19620.sub ((((matrix_linear_le_lem_368 T γ).tendsto Y).comp hY).sub hY)).congr fun n => by
      rw [Function.comp_apply, map_sum, ← sub_zero (u n), ← u0 0 rfl, ← sum_range_sub u, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [e i]; ring
  exact ⟨_, Y, fun g w => tendsto_nhds_unique ((((matrix_linear_le_lem_368 T g).tendsto Y).comp hY).congr fun n =>
      CoreArithmeticNs3798.abs_exists_lem (sum_mem fun i _ => (b' i).1) g w) hY,
    tendsto_nhds_unique ((((matrix_linear_le_lem_368 T γ).tendsto _).comp t0).congr fun n => (map_sum _ _ _).trans (sum_congr rfl fun i _ => c i)) t0,
    by ring, matrix_le_lem_102 (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ submoduleAbsDef_2.le)) (matrix_le_lem_102 ((T.iso _ _).trans_le polynomial_rings_not_lem_24) polynomial_rings_not_lem_24), polynomial_rings_not_lem_24⟩

end PureShimura.MatrixLinearNs1454.ArtinGaloisNs1886
