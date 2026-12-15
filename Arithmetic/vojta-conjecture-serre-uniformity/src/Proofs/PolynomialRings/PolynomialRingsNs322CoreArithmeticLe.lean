import Proofs.WittSubspace.AllDegreesFormDataMvpolyPolyIdeal

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs322
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev core_arithmetic_le_lem_3196 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def IsCoreArithmeticIffPred2 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (core_arithmetic_le_lem_3196 j) 1

def IsCardLtPred8 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_lem_374 (J : Finset (Fin (r * k))) (i : Fin r) :
    IsCoreArithmeticIffPred2 J i = (J.filter fun j => core_arithmetic_le_lem_3196 j = i).card := by
  simp [IsCoreArithmeticIffPred2, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_deg_prod_mem_lem (J : Finset (Fin (r * k))) : (IsCoreArithmeticIffPred2 J).degree = J.card := by
  simp [IsCoreArithmeticIffPred2, map_sum]

theorem prod_mem_lem_184 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (IsCoreArithmeticIffPred2 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (core_arithmetic_le_lem_3196 j) := by
  rw [IsCoreArithmeticIffPred2, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem polynomial_rings_prop_lem_1084 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    IsCoreArithmeticIffPred2 (IsCardLtPred8 (k := k) μ) = μ := by
  ext i
  rw [card_eq_lem_374]
  have : ((IsCardLtPred8 (k := k) μ).filter fun j => core_arithmetic_le_lem_3196 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [IsCardLtPred8, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem deg_iff_lem {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ mvpolyPolyIdealDef_196 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem mvpoly_poly_mem_lem_154 {m : ℕ} (I : CardStruct74 m (r * k)) : IsCoreArithmeticIffPred2 I.1 ∈ mvpolyPolyIdealDef_196 r m := by
  rw [deg_iff_lem, card_deg_prod_mem_lem]
  exact I.2

def PolynomialRingsNs1344 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem PolynomialRingsNs1344.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : PolynomialRingsNs1344 a p) (hq : PolynomialRingsNs1344 b q) : PolynomialRingsNs1344 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem mvpoly_poly_eq_zero_lem_286 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : PolynomialRingsNs1344 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_754 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : PolynomialRingsNs1344 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_82 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : PolynomialRingsNs1344 1 p) (n : ℕ) : PolynomialRingsNs1344 n (p ^ n) := by
  induction n with
  | zero => exact mvpoly_poly_eq_zero_lem_286 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def mvpolyPolyDef_1418 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem deg_prop_of_mvpoly_poly_lem {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    PolynomialRingsNs1344 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact mvpoly_poly_eq_zero_lem_286 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_82 (polynomial_rings_prop_of_mvpoly_poly_lem_754 (hΦ i)) _).mul ih

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    mvpolyPolyDef_1418 Φ μ ν = 0 :=
  deg_prop_of_mvpoly_poly_lem hΦ ν μ h

theorem polynomial_rings_eq_lem_1858 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_eq_of_mvpoly_poly_lem_328 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * mvpolyPolyDef_1418 Φ μ ν := by
  rw [polynomial_rings_eq_lem_1858, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, mvpolyPolyDef_1418]

theorem coeff_sum_mem_of_mvpoly_poly_lem_70 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ mvpolyPolyIdealDef_196 r m, T.coeff ν * mvpolyPolyDef_1418 Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_eq_of_mvpoly_poly_lem_328]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [deg_iff_lem, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 hΦ (by omega), mul_zero]

section ConvexMeasureNs280
variable {F : Type} [Field F]

def polynomialRingsDef_338 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def MatrixLinearNs508 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (IsCoreArithmeticIffPred2 J) (c J)

theorem sum_prod_mem_lem_30 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) a) =
      ∑ I ∈ J.powerset, monomial (IsCoreArithmeticIffPred2 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (core_arithmetic_le_lem_3196 j)) := by
  rw [mvpolyPolyMvpolyDef_258, aeval_monomial, prod_mem_lem_184]
  have matrix_linear_le_lem_250 : ∀ j : Fin (r * k),
      (C (s (core_arithmetic_le_lem_3196 j)) + X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (core_arithmetic_le_lem_3196 j) + C (s (core_arithmetic_le_lem_3196 j)) := fun _ => add_comm _ _
  simp only [matrix_linear_le_lem_250]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (IsCoreArithmeticIffPred2 I) 1 := by
    rw [IsCoreArithmeticIffPred2, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_lem_1174 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ I, monomial (IsCoreArithmeticIffPred2 I) (polynomialRingsDef_338 s c I) := by
  have h1 : mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ J, mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_lem_30, polynomialRingsDef_338, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have deriv_coeff_nat_deg_le_lem_6 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [deriv_coeff_nat_deg_le_lem_6, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold absProdMatrixDef
  split_ifs
  · rfl
  · simp

theorem polynomial_rings_eq_lem_2568 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (MatrixLinearNs508 c) := by
  rw [value_2, MatrixLinearNs508, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_mem_lem_184, absProdMatrixDef, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_128 {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c))).coeff μ =
      ∑ I : CardStruct74 m (r * k), mvpolyPolyDef_1418 Φ μ (IsCoreArithmeticIffPred2 I.1) * polynomialRingsDef_338 s c I.1 := by
  rw [sum_eq_lem_1174, map_sum, coeff_sum]
  simp_rw [coeff_eq_of_mvpoly_poly_lem_328, mul_comm (polynomialRingsDef_338 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : polynomialRingsDef_338 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 hΦ (by rw [card_deg_prod_mem_lem]; omega), zero_mul]

end ConvexMeasureNs280

end Arithmetic2.AllDegreesForm.PolynomialRingsNs322
