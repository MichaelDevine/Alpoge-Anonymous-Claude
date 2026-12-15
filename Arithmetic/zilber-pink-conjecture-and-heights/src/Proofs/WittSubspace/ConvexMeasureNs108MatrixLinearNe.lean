import Proofs.MatrixLinear.ConvexMeasureNs108Abs184

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs108
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y ζ : F} {l : ℕ}
theorem matrix_linear_ne_zero_lem_16 (h : v (x - 1) < 1) : v x = 1 := (v.map_eq_of_sub_lt (by rwa [map_one])).trans v.map_one
theorem subsetLogPrice (h : v y ≤ 1) (l : ℕ) : v (∑ j ∈ Finset.range l, y ^ j - l) ≤ v (y - 1) := by
  rw [show ∑ j ∈ Finset.range l, y ^ j - l = ∑ j ∈ Finset.range l, (y ^ j - 1) by simp]
  refine v.map_sum_le fun j _ => ?_
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' h i)
theorem artin_galois_lt_lem_298 (z : l ≠ 0) (h : v (y ^ l) = 1) : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le' z).1 (by rwa [← map_pow])
theorem coeffDef_70 (z : l ≠ 0) (h : ζ ^ l = 1) (n : ζ ≠ 1) : v l ≤ v (ζ - 1) := by
  have := subsetLogPrice v (artin_galois_lt_lem_298 v z (by rw [h, map_one])).le l
  rwa [(mul_eq_zero.1 ((geom_sum_mul ζ l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, v.map_neg] at this
theorem abs_le_lem_816 (l : ℕ) : v l ≤ 1 := by simpa using v.map_sum_le (s := Finset.range l) (f := fun _ => 1) fun _ _ => v.map_one.le
theorem IsMvpolyPolyCoeffNeZeroPred (h : IsPrimitiveRoot ζ l) (z : 0 < l) (a : v (x ^ l - 1) < v l ^ l) :
    ∃ i < l, v (x - ζ ^ i) < v l ∧ v l * v (x - ζ ^ i) = v (x ^ l - 1) := by
  have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h z (one_pow l))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at e
  obtain ⟨i, m, b⟩ : ∃ i ∈ Finset.range l, v (x - ζ ^ i) < v l := by_contra fun n => a.not_ge (by
    rw [e, map_prod]
    exact ((Finset.prod_const _).trans (by rw [Finset.card_range])).ge.trans
      (Finset.prod_le_prod' fun i m => not_lt.1 fun b => n ⟨i, m, b⟩))
  have p : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have u := artin_galois_lt_lem_298 v z.ne' (by rw [p, map_one])
  have c : v (x / ζ ^ i - 1) = v (x - ζ ^ i) := by rw [div_sub_one (v.ne_zero_iff.1 (u.trans_ne one_ne_zero)), map_div₀, u, div_one]
  refine ⟨i, Finset.mem_range.1 m, b, ?_⟩
  rw [← c, ← v.map_eq_of_sub_lt ((subsetLogPrice v (matrix_linear_ne_zero_lem_16 v (c.trans_lt (b.trans_le (abs_le_lem_816 v l)))).le l).trans_lt (c.trans_lt b)), ← map_mul,
    geom_sum_mul, div_pow, p, div_one]
end

abbrev MatrixLinearNs556 (F : Type) [Field F] := Additive Fˣ
section
variable {F : Type} [Field F] (x y : MatrixLinearNs556 F)
def u : F := x.toMul.1
def mk (a : F) (h : a ≠ 0) : MatrixLinearNs556 F := .ofMul (Units.mk0 a h)
theorem core_arithmetic_ne_zero_lem_16 : u x ≠ 0 := x.toMul.ne_zero
theorem witt_subspace_eq_lem_1476 : u (x + y) = u x * u y := rfl
theorem witt_subspace_eq_lem_2216 : u (x - y) = u x / u y := Units.val_div_eq_div_val _ _
theorem witt_subspace_eq_lem_1010 (n : ℕ) : u (n • x) = u x ^ n := Units.val_pow_eq_pow_val _ _
theorem witt_subspace_eq_lem_3356 {x y : MatrixLinearNs556 F} (h : u x = u y) : x = y := Units.ext h
end
variable (F : Type) [Field F] [NumberField F]
abbrev CoreArithmeticNs226 := HeightOneSpectrum (𝓞 F)
abbrev CoreArithmeticNs1746 := CoreArithmeticNs226 F →₀ ℤ
variable {F} {x y : MatrixLinearNs556 F} {v : CoreArithmeticNs226 F} {R S : Set (CoreArithmeticNs226 F)} {k l : ℕ}
abbrev polynomial_rings_eq_lem_1228 (v : CoreArithmeticNs226 F) := v.valuation F
abbrev ideal_zmod_eventually_lem : 𝓞 F →+* F := algebraMap _ _
theorem witt_subspace_ne_zero_lem_48 {a : F} (h : a ≠ 0) : polynomial_rings_eq_lem_1228 v a ≠ 0 := (Valuation.ne_zero_iff _).2 h
def nat_deg_exists_lem (v : CoreArithmeticNs226 F) : MatrixLinearNs556 F →+ ℤ := .mk' (fun x => -log (polynomial_rings_eq_lem_1228 v (u x))) fun x y => by
  rw [witt_subspace_eq_lem_1476, map_mul, log_mul (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 x)) (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 y)), neg_add]
theorem matrix_linear_eq_lem_226 : polynomial_rings_eq_lem_1228 v (u x) = exp (-nat_deg_exists_lem v x) := ((congrArg exp (neg_neg _)).trans (exp_log (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 x)))).symm
theorem card_eq_lem_2 {n : ℤ} : nat_deg_exists_lem v x = n ↔ polynomial_rings_eq_lem_1228 v (u x) = exp (-n) := by rw [matrix_linear_eq_lem_226, exp_inj, neg_inj]
theorem MatrixLinearStruct286 : nat_deg_exists_lem v x = 0 ↔ polynomial_rings_eq_lem_1228 v (u x) = 1 := card_eq_lem_2
theorem tot_deg_le_lem_164 (k : ℕ) : exp (-(k : ℤ)) ≤ 1 := exp_le_exp.2 (show -(k : ℤ) ≤ 0 by omega)
theorem IsIdealIffPred14 (a : 𝓞 F) : polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem a) ≤ 1 := valuation_le_one v a
theorem polynomial_rings_eq_lem_7108 {a : 𝓞 F} : polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem a) ≤ exp (-(k : ℤ)) ↔ a ∈ v.asIdeal ^ k :=
  (iff_of_eq (congrArg (· ≤ _) (valuation_of_algebraMap v a))).trans (intValuation_le_pow_iff_mem v a k)
theorem polynomialRingsDef_1212 {a b : 𝓞 F} : polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem a - ideal_zmod_eventually_lem b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← map_sub]; exact valuation_lt_one_iff_mem v _
def V (R : Set (CoreArithmeticNs226 F)) (k : ℕ) : AddSubgroup (MatrixLinearNs556 F) where
  carrier := {x | ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (u x - 1) < exp (-(k : ℤ))}
  zero_mem' v _ := (congrArg (polynomial_rings_eq_lem_1228 v) (sub_self 1)).trans_lt ((map_zero _).trans_lt exp_pos)
  add_mem' {x y} a b v h := by
    rw [witt_subspace_eq_lem_1476, show u x * u y - 1 = (u x - 1) * u y + (u y - 1) by ring]
    exact Valuation.map_add_lt _ (by rw [map_mul, matrix_linear_ne_zero_lem_16 _ ((b v h).trans_le (tot_deg_le_lem_164 k)), mul_one]; exact a v h) (b v h)
  neg_mem' {x} a v h := by
    rw [← zero_sub, witt_subspace_eq_lem_2216, div_sub_one (core_arithmetic_ne_zero_lem_16 x), map_div₀, matrix_linear_ne_zero_lem_16 _ ((a v h).trans_le (tot_deg_le_lem_164 k)), div_one, Valuation.map_sub_swap]
    exact a v h
def U (R : Set (CoreArithmeticNs226 F)) : AddSubgroup (MatrixLinearNs556 F) where
  carrier := {x | ∀ v ∈ R, nat_deg_exists_lem v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b v h := by rw [map_add, a v h, b v h, add_zero]
  neg_mem' a v h := by rw [map_neg, a v h, neg_zero]
theorem witt_subspace_le_lem_920 : V R k ≤ U R := fun _ a v h => MatrixLinearStruct286.2 (matrix_linear_ne_zero_lem_16 _ ((a v h).trans_le (tot_deg_le_lem_164 k)))
theorem LinearRecurrenceNs162 (a : R ⊆ S) (b : k ≤ l) : V S l ≤ V R k := fun _ c v h => (c v (a h)).trans_le (exp_le_exp.2 (by omega))
theorem tensorLiouvilleDef_40 : x - y ∈ V R k ↔ ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (u x - u y) < exp (-(k : ℤ)) * polynomial_rings_eq_lem_1228 v (u y) := forall₂_congr fun v _ => by
  rw [witt_subspace_eq_lem_2216, div_sub_one (core_arithmetic_ne_zero_lem_16 y), map_div₀, div_lt_iff₀ (zero_lt_iff.2 (witt_subspace_ne_zero_lem_48 (core_arithmetic_ne_zero_lem_16 y)))]
theorem matrix_linear_eq_of_finrank_lem (f : R.Finite) {γ : CoreArithmeticNs226 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) : ∃ k : ℕ, ∀ v ∈ R, exp (-(k : ℤ)) ≤ γ v :=
  (((Filter.eventually_all_finite f).2 fun v _ => (exists_exp_neg_natCast_lt (z v)).elim fun n e =>
    (Filter.eventually_ge_atTop n).mono fun _ a => le_trans (exp_le_exp.2 (by omega)) e.le : ∀ᶠ k : ℕ in Filter.atTop, _)).exists

theorem matrix_linear_exists_lem_20 (f : R.Finite) {t : CoreArithmeticNs226 F → F} (h : ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (t v) ≤ 1) {γ : CoreArithmeticNs226 F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) :
    ∃ a, ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem a - t v) < γ v := by
  have := f.to_subtype
  choose a ha using fun v : R => exists_valuation_sub_lt_of_integer v.1 (h v v.2) (Units.mk0 _ (z v))
  choose n hn using fun v => exists_exp_neg_natCast_lt (z v)
  obtain ⟨r, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : R => v.1.asIdeal ^ n v)
    (fun v w e => isCoprime_pow_of_ne _ _ (Subtype.coe_ne_coe.2 e) _ _) a
  refine ⟨r, fun v m => ?_⟩
  rw [← sub_add_sub_cancel _ (ideal_zmod_eventually_lem (a ⟨v, m⟩)), ← map_sub]
  exact Valuation.map_add_lt _ ((polynomial_rings_eq_lem_7108.2 (e ⟨v, m⟩)).trans_lt (hn v)) (ha ⟨v, m⟩)
theorem witt_subspace_exists_lem_106 (f : R.Finite) (y : CoreArithmeticNs226 F → MatrixLinearNs556 F) (k : ℕ) : ∃ x, ∀ v ∈ R, x - y v ∈ V {v} k := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) f.toFinset fun v => u (y v)
  have z : ideal_zmod_eventually_lem d.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨a, h⟩ := matrix_linear_exists_lem_20 f (t := fun v => ideal_zmod_eventually_lem d.1 * u (y v)) (fun v m => (e v (f.mem_toFinset.2 m)).elim fun r q =>
    (congrArg (polynomial_rings_eq_lem_1228 v) (q.trans (Algebra.smul_def _ _)).symm).trans_le (IsIdealIffPred14 r)) (γ := fun v => exp (-(k : ℤ)) * polynomial_rings_eq_lem_1228 v (ideal_zmod_eventually_lem d.1 * u (y v)))
    fun v => mul_ne_zero exp_ne_zero (witt_subspace_ne_zero_lem_48 (mul_ne_zero z (core_arithmetic_ne_zero_lem_16 _)))
  by_cases n : ideal_zmod_eventually_lem a = 0
  · exact ⟨0, fun v m => absurd (h v m) (by rw [n, zero_sub, Valuation.map_neg]; exact (mul_le_of_le_one_left' (tot_deg_le_lem_164 k)).not_gt)⟩
  refine ⟨mk _ n - mk _ z, fun v m => ?_⟩
  rw [sub_sub]
  exact tensorLiouvilleDef_40.2 fun _ q => q ▸ h v m
theorem val_exists_lem_54 (f : R.Finite) (n : CoreArithmeticNs226 F → ℤ) (k : ℕ) : ∃ x, ∀ v ∈ R, nat_deg_exists_lem v x = n v ∧ (n v = 0 → x ∈ V {v} k) := by
  choose π e using fun v : CoreArithmeticNs226 F => valuation_exists_uniformizer F v
  have z := fun v => (Valuation.ne_zero_iff _).1 ((e v).trans_ne exp_ne_zero)
  refine (witt_subspace_exists_lem_106 f (fun v => n v • mk _ (z v)) k).imp fun x h v m => ⟨?_, fun q => by simpa only [q, zero_smul, sub_zero] using h v m⟩
  have := witt_subspace_le_lem_920 (h v m) v rfl
  rwa [map_sub, map_zsmul, (card_eq_lem_2 (x := mk _ (z v)) (n := 1)).2 (e v), smul_eq_mul, mul_one, sub_eq_zero] at this

def polynomial_rings_eq_lem_96 (a : 𝓞 F) (h : a ≠ 0) : MatrixLinearNs556 F := mk (ideal_zmod_eventually_lem a) (RingOfIntegers.coe_ne_zero_iff.2 h)
theorem mvpoly_poly_exists_lem_126 (x : MatrixLinearNs556 F) : ∃ a p b q, x = polynomial_rings_eq_lem_96 a p - polynomial_rings_eq_lem_96 b q := by
  obtain ⟨a, b, q, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u x)
  exact ⟨a, fun z => core_arithmetic_ne_zero_lem_16 x (by rw [← e, z, map_zero, zero_div]), b, nonZeroDivisors.ne_zero q, witt_subspace_eq_lem_3356 ((witt_subspace_eq_lem_2216 _ _).trans e).symm⟩
def mvpolyPolyDerivDef_18 (I : Ideal (𝓞 F)) : CoreArithmeticNs1746 F := .ofSupportFinite (fun v => FractionalIdeal.count F v I) (FractionalIdeal.finite_factors _)
theorem ideal_eq_lem_312 {I J : Ideal (𝓞 F)} (a : I ≠ 0) (b : J ≠ 0) : mvpolyPolyDerivDef_18 (I * J) = mvpolyPolyDerivDef_18 I + mvpolyPolyDerivDef_18 J := Finsupp.ext fun v =>
  (congrArg _ (FractionalIdeal.coeIdeal_mul I J)).trans (FractionalIdeal.count_mul F v
    (FractionalIdeal.coeIdeal_ne_zero.2 a) (FractionalIdeal.coeIdeal_ne_zero.2 b))
theorem ideal_ne_zero_lem_32 (v : CoreArithmeticNs226 F) (n : ℕ) : mvpolyPolyDerivDef_18 (v.asIdeal ^ n) = .single v n := Finsupp.ext fun w => by
  change FractionalIdeal.count F w _ = _
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_maximal, Finsupp.single_apply, mul_boole]
theorem ideal_val_abs_lt_lem {a : 𝓞 F} (h : a ≠ 0) (v : CoreArithmeticNs226 F) : nat_deg_exists_lem v (polynomial_rings_eq_lem_96 a h) = mvpolyPolyDerivDef_18 (.span {a}) v := card_eq_lem_2.2 ((valuation_of_algebraMap v a).trans
  ((intValuation_if_neg v h).trans (congrArg (exp <| -·) (FractionalIdeal.count_coe F v (by simpa using h)).symm)))
def val_iff_lem_160 : MatrixLinearNs556 F →+ CoreArithmeticNs1746 F := .mk' (fun x => .ofSupportFinite (nat_deg_exists_lem · x) (by
  obtain ⟨a, p, b, q, rfl⟩ := mvpoly_poly_exists_lem_126 x
  simp only [map_sub, ideal_val_abs_lt_lem]
  exact (mvpolyPolyDerivDef_18 (.span {a}) - mvpolyPolyDerivDef_18 (.span {b})).hasFiniteSupport)) fun x y => Finsupp.ext fun v => map_add (nat_deg_exists_lem v) x y
theorem witt_subspace_ne_zero_lem_166 : val_iff_lem_160 x v = nat_deg_exists_lem v x := rfl
theorem witt_subspace_ne_zero_lem_228 {a : 𝓞 F} (h : a ≠ 0) : val_iff_lem_160 (polynomial_rings_eq_lem_96 a h) = mvpolyPolyDerivDef_18 (.span {a}) := Finsupp.ext (ideal_val_abs_lt_lem h)
theorem gen {H : AddSubgroup (CoreArithmeticNs1746 F)} {d : CoreArithmeticNs1746 F} (h : ∀ v, d v ≠ 0 → .single v 1 ∈ H) : d ∈ H := by
  rw [← d.sum_single]
  exact sum_mem fun v m => by rw [← Finsupp.smul_single_one]; exact zsmul_mem (h v (Finsupp.mem_support_iff.1 m)) _
variable (F) in
theorem complex_analytic_eq_lem_4 : ∃ h : ℕ, h ≠ 0 ∧ ∀ d : CoreArithmeticNs1746 F, ∃ x, val_iff_lem_160 x = h • d := by
  obtain ⟨h, z, p⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∀ c : ClassGroup (𝓞 F), c ^ h = 1 := ⟨_, Nat.card_pos.ne', fun _ => pow_card_eq_one'⟩
  refine ⟨h, z, fun d => gen (H := val_iff_lem_160.range.comap (nsmulAddMonoidHom h)) fun v _ => ?_⟩
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m h)).1 (by
    rw [← p (ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨polynomial_rings_eq_lem_96 a fun z => pow_ne_zero h v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [witt_subspace_ne_zero_lem_228, Ideal.span, ← e, ideal_ne_zero_lem_32, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]
variable (F) in
theorem matrixLinearDef_1376 : ∃ S : Set (CoreArithmeticNs226 F), S.Finite ∧ ∀ d : CoreArithmeticNs1746 F, ∃ x, ∀ v ∉ S, nat_deg_exists_lem v x = d v := by
  let c := fun v : CoreArithmeticNs226 F => ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨_, Set.finite_range (Set.rangeSplitting c), fun d => gen (H :=
    { carrier := {d | ∃ x, ∀ v ∉ Set.range (Set.rangeSplitting c), nat_deg_exists_lem v x = d v}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, fun v m => by rw [map_add, a v m, b v m]; rfl⟩
      neg_mem' := fun ⟨x, a⟩ => ⟨-x, fun v m => by rw [map_neg, a v m]; rfl⟩ }) fun v _ => ?_⟩
  obtain ⟨a, b, p, q, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (Set.apply_rangeSplitting c ⟨_, v, rfl⟩)
  refine ⟨polynomial_rings_eq_lem_96 a p - polynomial_rings_eq_lem_96 b q, fun w m => ?_⟩
  have k := fun v : CoreArithmeticNs226 F => (congrArg mvpolyPolyDerivDef_18 (pow_one v.asIdeal).symm).trans (ideal_ne_zero_lem_32 v 1)
  have := congrArg (mvpolyPolyDerivDef_18 · w) e
  simp only [ideal_eq_lem_312 (mt Ideal.span_singleton_eq_bot.1 p) (ne_bot _), ideal_eq_lem_312 (mt Ideal.span_singleton_eq_bot.1 q) (ne_bot _), k,
    Finsupp.add_apply, Finsupp.single_eq_of_ne' fun z => m ⟨_, z⟩, add_zero, Nat.cast_one] at this
  rw [map_sub, ideal_val_abs_lt_lem, ideal_val_abs_lt_lem, this, add_sub_cancel_left]
variable (F) in
theorem finrank_eq_lem_100 : Module.Finite ℤ (U (F := F) .univ) ∧ (IsTotallyComplex F → 2 * (finrank ℤ (U (F := F) .univ) + 1) = finrank ℚ F) := by
  let f : Additive (𝓞 F)ˣ →+ MatrixLinearNs556 F := (Units.map (ideal_zmod_eventually_lem (F := F)).toMonoidHom).toAdditive
  have e : Additive (𝓞 F)ˣ ≃ₗ[ℤ] f.range := (AddMonoidHom.ofInjective (f := f) (Units.map_injective RingOfIntegers.coe_injective)).toIntLinearEquiv
  rw [show U .univ = f.range from le_antisymm (fun x h => by
    obtain ⟨a, p⟩ := mem_integers_of_valuation_le_one F (u x) fun v => (MatrixLinearStruct286.1 (h v trivial)).le
    obtain ⟨b, q⟩ := mem_integers_of_valuation_le_one F (u (-x)) fun v => (MatrixLinearStruct286.1 (neg_mem h v trivial)).le
    exact ⟨.ofMul (Units.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by
      rw [map_mul, p, q, ← witt_subspace_eq_lem_1476, add_neg_cancel]; rfl))), witt_subspace_eq_lem_3356 p⟩) (by
    rintro _ ⟨a, rfl⟩ v -
    exact MatrixLinearStruct286.2 ((valuation_eq_one_iff_notMem v).2 fun m => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m a.toMul.isUnit)))]
  refine ⟨.equiv e, fun h => ?_⟩
  rw [← e.finrank_eq, NumberField.Units.finrank_eq, IsTotallyComplex.finrank, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
theorem det_eq_lem (f : R.Finite) (k : ℕ) : (V R k).relIndex (U R) ≠ 0 := by
  have := f.to_subtype
  have := fun v : R => Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.1.ne_bot)
  choose a h using fun x : U R => matrix_linear_exists_lem_20 f (t := fun _ => u x.1) (fun v m => (MatrixLinearStruct286.1 (x.2 v m)).le) fun _ => exp_ne_zero (a := -(k : ℤ))
  refine (IsArtinGaloisLtPred2 (fun x (v : R) => Ideal.Quotient.mk (v.1.asIdeal ^ (k + 1)) (a x)) fun x y e => tensorLiouvilleDef_40.2 fun v m => ?_).1
  rw [MatrixLinearStruct286.1 (y.2 v m), mul_one, show u x.1 - u y.1 = ideal_zmod_eventually_lem (a x - a y) - (ideal_zmod_eventually_lem (a x) - u x.1) + (ideal_zmod_eventually_lem (a y) - u y.1) by rw [map_sub]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ ((polynomial_rings_eq_lem_7108.2 (Ideal.Quotient.eq.1 (congrFun e ⟨v, m⟩))).trans_lt
    (exp_lt_exp.2 (by omega))) (h x v m)) (h y v m)
theorem finrank_card_ne_zero_lem (f : S.Finite) : Module.Finite ℤ (U Sᶜ) ∧ finrank ℤ (U Sᶜ) = Nat.card S + finrank ℤ (U (F := F) .univ) ∧
    ∀ k, (U Sᶜ ⊔ V S k).index ≠ 0 ∧ finrank ℤ ↥(U Sᶜ ⊓ V S k) = finrank ℤ (U (F := F) .univ) := by
  have := f.fintype
  have := (finrank_eq_lem_100 F).1
  let o : MatrixLinearNs556 F →+ S → ℤ := AddMonoidHom.pi fun v => nat_deg_exists_lem v.1
  have linear_recurrence_eq_lem_486 : o.ker = U S := AddSubgroup.ext fun x => funext_iff.trans Subtype.forall
  have linear_recurrence_eq_lem_500 : U Sᶜ ⊓ U S = U .univ := AddSubgroup.ext fun x => ⟨fun a v _ => (em (v ∈ S)).elim (a.2 v) (a.1 v),
    fun a => ⟨fun v _ => a v trivial, fun v _ => a v trivial⟩⟩
  have e : (⊤ : AddSubgroup (S → ℤ)) ≃ₗ[ℤ] S → ℤ := AddSubgroup.topEquiv.toIntLinearEquiv
  have := Module.Finite.equiv e.symm
  have := (artin_galois_finite_of_inj_lem_4 (le_top (a := (U Sᶜ).map o))).1
  have : Module.Finite ℤ ↥(U Sᶜ ⊓ o.ker) := by rwa [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  have := IsCoreArithmeticLtPred60 (H := U Sᶜ) o
  have z : ((U Sᶜ).map o).relIndex ⊤ ≠ 0 := fun z => by
    obtain ⟨h, p, q⟩ := complex_analytic_eq_lem_4 F
    refine pow_ne_zero _ p ((AddSubgroup.index_range_nsmul (S → ℤ) h).symm.trans ((AddSubgroup.relIndex_top_right _).symm.trans
      (AddSubgroup.relIndex_eq_zero_of_le_left ?_ z)))
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, a⟩ := q (.ofSupportFinite (fun v => if m : v ∈ S then d ⟨v, m⟩ else 0) (f.subset fun v m => by_contra fun n => m (dif_neg n)))
    exact ⟨x, fun v m => (DFunLike.congr_fun a v).trans ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (dif_neg m))),
      funext fun v => (DFunLike.congr_fun a v.1).trans ((Finsupp.smul_apply _ _ _).trans (congrArg (h • ·) (a₂ := d v) (dif_pos v.2)))⟩
  refine ⟨this, by rw [← (IsCoreArithmeticEqPred1214 (H := U Sᶜ) o).2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, (finrank_eq_lem_90 le_top z).2, e.finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card], fun k => ⟨?_, ?_⟩⟩
  · rw [← AddSubgroup.relIndex_top_right, absDef_184 o le_top, top_inf_eq, linear_recurrence_eq_lem_486]
    exact mul_ne_zero (fun a => z (AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.map_mono le_sup_left)
      (AddSubgroup.relIndex_eq_zero_of_le_right le_top a))) fun a => det_eq_lem f k
        (AddSubgroup.relIndex_eq_zero_of_le_left (le_inf le_sup_right witt_subspace_le_lem_920) a)
  · have le := (inf_le_inf_left (U Sᶜ) (witt_subspace_le_lem_920 (R := S) (k := k))).trans linear_recurrence_eq_lem_500.le
    have := (artin_galois_finite_of_inj_lem_4 le).1
    refine (finrank_eq_lem_90 le fun a => det_eq_lem f k (AddSubgroup.relIndex_eq_zero_of_le_right (linear_recurrence_eq_lem_500.ge.trans inf_le_right) ?_)).2
    rw [← AddSubgroup.inf_relIndex_right]
    exact AddSubgroup.relIndex_eq_zero_of_le_left (le_inf (inf_le_right.trans (linear_recurrence_eq_lem_500.ge.trans inf_le_left)) inf_le_left) a
theorem ideal_norm_ideal_iff_lem (v : CoreArithmeticNs226 F) : ∃ g ∈ U {v}, (∀ x ∈ U {v}, ∃ m : ℕ, x - m • g ∈ V {v} 0) ∧
    ∀ m : ℕ, m • g ∈ V {v} 0 ↔ v.asIdeal.absNorm - 1 ∣ m := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨γ, h⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.asIdeal)ˣ)
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective γ.1
  have n : a ∉ v.asIdeal := fun m => γ.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have z : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have g : polynomial_rings_eq_lem_96 a z ∈ U {v} := fun _ q => q ▸ MatrixLinearStruct286.2 ((valuation_eq_one_iff_notMem v).2 n)
  have p : ∀ m : ℕ, u (m • polynomial_rings_eq_lem_96 a z) = ideal_zmod_eventually_lem (a ^ m) := fun m => (witt_subspace_eq_lem_1010 _ _).trans (map_pow ideal_zmod_eventually_lem a m).symm
  refine ⟨_, g, fun x q => ?_, fun m => ?_⟩
  · have q := MatrixLinearStruct286.1 (q v rfl)
    obtain ⟨b, r⟩ := exists_valuation_sub_lt_of_integer v q.le 1
    obtain ⟨m, s⟩ := h (Units.mk0 (Ideal.Quotient.mk _ b) fun c => (valuation_eq_one_iff_notMem v).1
      (((polynomial_rings_eq_lem_1228 v).map_eq_of_sub_lt (r.trans_eq q.symm)).trans q) (Ideal.Quotient.eq_zero_iff_mem.1 c))
    refine ⟨m, tensorLiouvilleDef_40.2 fun _ t => ?_⟩
    rw [t, MatrixLinearStruct286.1 (nsmul_mem g m v rfl), mul_one, p, ← sub_sub_sub_cancel_left _ _ (ideal_zmod_eventually_lem b)]
    exact Valuation.map_sub_lt _ (polynomialRingsDef_1212.2 (by rw [map_pow, e, ← Units.val_pow_eq_pow_val]; exact (congrArg Units.val s).symm)) r
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_powers h,
      orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, ← e, ← map_pow]
    exact forall_eq.trans ((iff_of_eq (by rw [p, map_one]; rfl)).trans (polynomialRingsDef_1212 (b := 1)))
theorem abs_exists_lem_488 (h : ∀ v ∈ R, polynomial_rings_eq_lem_1228 v l = 1) (a : x ∈ V R 0) (k : ℕ) : ∃ c, x - l • c ∈ V R k := by
  induction k with
  | zero => exact ⟨0, by rwa [smul_zero, sub_zero]⟩
  | succ k ih =>
    obtain ⟨c, b⟩ := ih
    have e : ∀ v ∈ R, polynomial_rings_eq_lem_1228 v (1 + (u (x - l • c) - 1) / l - 1) < exp (-(k : ℤ)) := fun v m => by
      rw [add_sub_cancel_left, map_div₀, h v m, div_one]; exact b v m
    have o := fun v m => matrix_linear_ne_zero_lem_16 _ ((e v m).trans_le (tot_deg_le_lem_164 k))
    by_cases z : 1 + (u (x - l • c) - 1) / l = 0
    · exact ⟨0, fun v m => absurd (o v m) (by rw [z, map_zero]; exact zero_ne_one)⟩
    refine ⟨c + mk _ z, ?_⟩
    rw [smul_add, ← sub_sub]
    refine tensorLiouvilleDef_40.2 fun v m => ?_
    have convexMeasureDef_642 := (Valuation.ne_zero_iff _).1 ((h v m).trans_ne one_ne_zero)
    rw [witt_subspace_eq_lem_1010, show u (mk _ z) = 1 + (u (x - l • c) - 1) / l from rfl, map_pow, o v m, one_pow, mul_one, Valuation.map_sub_swap]
    generalize hy : 1 + (u (x - l • c) - 1) / l = y at e o
    rw [show y ^ l - u (x - l • c) = (∑ j ∈ Finset.range l, y ^ j - l) * (y - 1) by
      rw [sub_mul, geom_sum_mul, ← hy]; field_simp; ring, map_mul, Nat.cast_succ, neg_add, exp_add]
    exact (mul_le_mul' (subsetLogPrice _ (o v m).le l) ((lt_mul_exp_iff_le (y := exp (-1)) exp_ne_zero).1
      ((e v m).trans_le ((tot_deg_le_lem_164 k).trans_eq (by rw [← exp_add]; rfl))))).trans_lt
      (mul_lt_mul_of_pos_right (e v m) exp_pos)

end PureShimura.ConvexMeasureNs108
