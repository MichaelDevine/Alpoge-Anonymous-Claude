import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace PolynomialRingsNs666

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma polynomial_rings_ne_zero_lem_152 (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma artin_galois_eq_lem_9110 (r : ℝ) (k : ℤ) : matrixLinearDef_900 (mk r k) = r := by
  simp [matrixLinearDef_900, mk]

lemma artin_galois_ne_zero_lem_282 (r : ℝ) (k : ℤ) : IsPolynomialRingsIffPred48 (mk r k) = -k := by
  simp [IsPolynomialRingsIffPred48, mk]


lemma artin_galois_eq_lem_10274 {γ : Γ} (h : γ ≠ 0) : γ = mk (matrixLinearDef_900 γ) (-IsPolynomialRingsIffPred48 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma artin_galois_eq_lem_122 (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma polynomial_rings_eq_zero_lem_2 : mk 0 0 = 1 := rfl

lemma norm_eventually_lem_12 : IsPolynomialRingsIffPred48 (1 : Γ) = 0 := by rw [← polynomial_rings_eq_zero_lem_2, artin_galois_ne_zero_lem_282]; rfl

lemma matrix_linear_eq_zero_lem_146 : matrixLinearDef_900 (1 : Γ) = 0 := by rw [← polynomial_rings_eq_zero_lem_2, artin_galois_eq_lem_9110]

lemma artin_galois_iff_lem_20 (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma artin_galois_ne_zero_lem_252 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : IsPolynomialRingsIffPred48 (a * b) = IsPolynomialRingsIffPred48 a + IsPolynomialRingsIffPred48 b := by
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, artin_galois_eq_lem_122, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282, artin_galois_ne_zero_lem_282]; ring

lemma artin_galois_le_lem_1172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : matrixLinearDef_900 (a * b) = matrixLinearDef_900 a + matrixLinearDef_900 b := by
  rw [artin_galois_eq_lem_10274 ha, artin_galois_eq_lem_10274 hb, artin_galois_eq_lem_122, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110, artin_galois_eq_lem_9110]

lemma abs_ne_zero_lem_230 {a : Γ} (ha : a ≠ 0) (n : ℕ) : IsPolynomialRingsIffPred48 (a ^ n) = n * IsPolynomialRingsIffPred48 a := by
  induction n with
  | zero => simp [norm_eventually_lem_12]
  | succ n ih => rw [pow_succ, artin_galois_ne_zero_lem_252 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma card_eq_lem_550 {a : Γ} (ha : a ≠ 0) (n : ℕ) : matrixLinearDef_900 (a ^ n) = n * matrixLinearDef_900 a := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_146]
  | succ n ih => rw [pow_succ, artin_galois_le_lem_1172 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma polynomial_rings_eq_lem_1778 {a : Γ} (ha : a ≠ 0) : IsPolynomialRingsIffPred48 a⁻¹ = -IsPolynomialRingsIffPred48 a := by
  have h := artin_galois_ne_zero_lem_252 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [norm_eventually_lem_12] at h
  omega

lemma ideal_val_iff_of_fin_place_lem {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a = 0) : a ≤ 1 ↔ 0 ≤ IsPolynomialRingsIffPred48 a := by
  have e := artin_galois_eq_lem_10274 ha
  rw [hl] at e
  rw [e, ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_20, artin_galois_ne_zero_lem_282]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma mvpoly_poly_val_iff_lem {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a = 0) : a < 1 ↔ 0 < IsPolynomialRingsIffPred48 a := by
  have e := artin_galois_eq_lem_10274 ha
  rw [hl] at e
  rw [← not_le, e, ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_20, artin_galois_ne_zero_lem_282]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma artin_galois_ne_zero_lem_406 {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a < 0) : a < 1 := by
  have e := artin_galois_eq_lem_10274 ha
  rw [← not_le, e, ← polynomial_rings_eq_zero_lem_2, artin_galois_iff_lem_20]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma artin_galois_lt_lem_738 {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : IsPolynomialRingsIffPred48 a = 0) : matrixLinearDef_900 a < 0 := by
  have e := artin_galois_eq_lem_10274 ha
  rw [ho] at e
  rw [e, ← polynomial_rings_eq_zero_lem_2, ← not_le, artin_galois_iff_lem_20] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma abs_le_lem_342 {a : Γ} (ha : a ≠ 0) (hl : matrixLinearDef_900 a = 0) (ho : IsPolynomialRingsIffPred48 a = 0) : a = 1 := by
  rw [artin_galois_eq_lem_10274 ha, hl, ho]; rfl

end PolynomialRingsNs666

namespace PolynomialRingsNs666
variable {K : Type} [Field K]

lemma polynomial_rings_eq_lem_1168 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  abs_le_lem_342 (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (core_arithmetic_eq_lem_15176.1 _) (core_arithmetic_eq_lem_15176.2 c)

lemma val_le_lem_290 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, polynomial_rings_eq_lem_1168 core_arithmetic_eq_lem_15176 hc, one_mul]

lemma polynomial_rings_le_lem_1098 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [val_le_lem_290 core_arithmetic_eq_lem_15176 hc]; exact pow_le_one' hX n

lemma polynomial_rings_eq_lem_1902 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact polynomial_rings_eq_lem_1168 core_arithmetic_eq_lem_15176 hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (polynomial_rings_le_lem_1098 core_arithmetic_eq_lem_15176 hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma polynomial_rings_ne_zero_lem_2 [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    polynomial_rings_eq_lem_1168 core_arithmetic_eq_lem_15176 (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact coeff_ne_zero_of_val_lem b ((mem_roots hp).1 hb)

lemma nat_deg_le_lem_278 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [val_le_lem_290 core_arithmetic_eq_lem_15176 hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma nat_deg_eq_lem_38 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := val_le_lem_290 core_arithmetic_eq_lem_15176 (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (nat_deg_le_lem_278 core_arithmetic_eq_lem_15176 hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma nat_deg_eq_lem_102 {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * IsPolynomialRingsIffPred48 (v RatFunc.X) := by
  rw [nat_deg_eq_lem_38 core_arithmetic_eq_lem_15176 hX hp, abs_ne_zero_lem_230 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma deriv_eq_lem_564 (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma polynomial_rings_eq_lem_2048 {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma deriv_nat_deg_le_lem_2 (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end PolynomialRingsNs666

namespace PolynomialRingsNs666
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma polynomial_rings_le_lem_1362 (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (core_arithmetic_eq_lem_15176 : Place K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ IsPolynomialRingsIffPred48 (v g) → 2 * -IsPolynomialRingsIffPred48 (v RatFunc.X) ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧
      -IsPolynomialRingsIffPred48 (v RatFunc.X) ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g) := by
  have h_step_hyp_61424 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : IsPolynomialRingsIffPred48 (v RatFunc.X) < 0 := by
    have := mt (ideal_val_iff_of_fin_place_lem h_step_hyp_61424 (core_arithmetic_eq_lem_15176.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have h_eq_hyp_1520 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have h_eq_hyp_986 := polynomial_rings_eq_lem_2048 D (a := algebraMap K[X] (RatFunc K) p) h_eq_hyp_1520
  rw [deriv_eq_lem_564 D hD, deriv_eq_lem_564 D hD, ← map_mul, ← map_mul, ← map_sub] at h_eq_hyp_986
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_eq_hyp_986
    exact hg ((mul_eq_zero.1 h_eq_hyp_986).resolve_right (pow_ne_zero _ h_eq_hyp_1520))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have h_step_hyp_32362 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have h_le_hyp_120 : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 h_eq_hyp_1520
  have e1 := congrArg (fun z => IsPolynomialRingsIffPred48 (v z)) h_eq_hyp_986
  simp only [map_mul, map_pow] at e1
  rw [artin_galois_ne_zero_lem_252 h_step_hyp_32362 (pow_ne_zero _ h_le_hyp_120), abs_ne_zero_lem_230 h_le_hyp_120, nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX hq, nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX hr0] at e1
  have h_step_hyp_11082 : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) h_eq_hyp_1520)
  have e2 : IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) q)) = IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← artin_galois_ne_zero_lem_252 h_step_hyp_11082 h_le_hyp_120, ← map_mul, div_mul_cancel₀ _ h_eq_hyp_1520]
  rw [nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX hq, nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := deriv_nat_deg_le_lem_2 p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := IsPolynomialRingsIffPred48 (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have IsPolyCoeffNatDegLePred6 : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left IsPolyCoeffNatDegLePred6 hp hlc)
        have h2 := deriv_nat_deg_le_lem_2 p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma core_arithmetic_exists_lem_1016 [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (coeff_ne_zero_of_val_lem i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have h_step_hyp_15650 : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have h_step_hyp_54458 : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (coeff_ne_zero_of_val_lem j)
  have e := polynomial_rings_eq_lem_2048 D (a := algebraMap K[X] (RatFunc K) (u i0)) h_step_hyp_54458
  rw [h0, zero_mul, deriv_eq_lem_564 D hD, deriv_eq_lem_564 D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (coeff_ne_zero_of_val_lem i0)).2 hb
  obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (coeff_ne_zero_of_val_lem i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have matrix_linear_eq_lem_662 : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 matrix_linear_eq_lem_662 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have finrank_le_lem_260 : s.eval b ≠ 0 := fun h' => artin_galois_eq_lem_3870 (dvd_iff_isRoot.2 h')
    have schemes_curves_mem_lem_272 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero h_step_hyp_15650 (mul_ne_zero schemes_curves_mem_lem_272 finrank_le_lem_260) this

end PolynomialRingsNs666

namespace PolynomialRingsNs666

lemma polynomial_rings_eq_lem_5668 {F : Type} [Field F] (N : ℕ) (L : List F) : (IsPolynomialRingsLePred30 N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma matrix_linear_prop_lem_2 {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : CoreArithmeticNs2070.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ matrix_linear_eq_zero_lem_1192
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, polynomial_rings_eq_of_mvpoly_poly_lem_1140, hsum⟩ := h1 x
    have core_arithmetic_eq_zero_lem_46 : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (polynomial_rings_eq_of_mvpoly_poly_lem_1140 d)
    have := single_le_finsum d hfin core_arithmetic_eq_zero_lem_46
    have := hnn d
    have := polynomial_rings_eq_of_mvpoly_poly_lem_1140 d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have core_arithmetic_eq_lem_7230 : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (core_arithmetic_eq_lem_7230 _ (C.conn x0)) d0) h4.ne'

end PolynomialRingsNs666

namespace PolynomialRingsNs666
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma core_arithmetic_prop_lem_2602 (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (h_step_hyp_52572 : IsWittSubspaceNeZeroPred48) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (IsPolyCoeffNatDegLePred6 : ∃ i, (u i).natDegree = d)
    (h_finrank_le_hyp_42 : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (log_height_le_lem_26 : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (core_arithmetic_eq_lem_15176 : Place K v)
    (h_step_hyp_43102 : ∀ g, D g ≠ 0 → (0 ≤ IsPolynomialRingsIffPred48 (v g) → n ≤ IsPolynomialRingsIffPred48 (v (D g))) ∧ n - 1 ≤ IsPolynomialRingsIffPred48 (v (D g)) - IsPolynomialRingsIffPred48 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ Arithmetic2.LevelSeven.sum_eq_lem_2612 D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * IsPolynomialRingsIffPred48 (w (algebraMap K[X] (RatFunc K) m)) ∧
      (IsPolynomialRingsIffPred48 (v RatFunc.X) < 0 →
        0 < IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * IsPolynomialRingsIffPred48 (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have h_tendsto_hyp_58 : ∀ g ∈ Arithmetic2.LevelSeven.sum_eq_lem_2612 D δ U, IsPolynomialRingsIffPred48 (w g) = IsPolynomialRingsIffPred48 (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have h_step_hyp_61424 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (coeff_ne_zero_of_val_lem i))
  have h_eq_hyp_2232 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : IsPolynomialRingsIffPred48 (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, ideal_val_iff_of_fin_place_lem h_step_hyp_61424 (core_arithmetic_eq_lem_15176.1 _)]; omega
    set k := -IsPolynomialRingsIffPred48 (v RatFunc.X) with hk
    have core_arithmetic_exists_lem_758 : 0 < k := by omega
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := IsPolyCoeffNatDegLePred6
    have hnA : norm_le_lem v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [nat_deg_eq_lem_38 core_arithmetic_eq_lem_15176 hX1 (coeff_ne_zero_of_val_lem i)]
        apply pow_le_pow_right₀ hX1.le
        rcases h_finrank_le_hyp_42 i with h | h <;> omega
      · rw [← matrix_linear_eq_zero_lem_1390, ← nat_deg_eq_lem_38 core_arithmetic_eq_lem_15176 hX1 (coeff_ne_zero_of_val_lem i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have h_step_hyp_30152 : ∀ i, nat_deg_exists_lem v U i = 0 ∨ k * t ≤ nat_deg_exists_lem v U i := by
      intro i
      have e : nat_deg_exists_lem v U i = k * (d - (u i).natDegree) := by
        simp only [nat_deg_exists_lem]
        rw [hnA, abs_ne_zero_lem_230 h_step_hyp_61424, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX1 (coeff_ne_zero_of_val_lem i), hk]
        ring
      rw [e]
      rcases h_finrank_le_hyp_42 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ core_arithmetic_exists_lem_758.le
        omega
    have hE := h_step_hyp_52572 K (RatFunc K) D U h_exists_hyp_20 w δ v (2 * k) k (k * t) core_arithmetic_eq_lem_15176 core_arithmetic_exists_lem_758.le
      (mul_nonneg core_arithmetic_exists_lem_758.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := polynomial_rings_le_lem_1362 D hD core_arithmetic_eq_lem_15176 hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ h_step_hyp_30152 h_tendsto_hyp_58
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : IsPolynomialRingsIffPred48 (v M) = -(k * m.natDegree) := by
      rw [hM, nat_deg_eq_lem_102 core_arithmetic_eq_lem_15176 hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 core_arithmetic_exists_lem_758.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (ideal_val_iff_of_fin_place_lem h_step_hyp_61424 (core_arithmetic_eq_lem_15176.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (ideal_val_iff_of_fin_place_lem (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (core_arithmetic_eq_lem_15176.1 _)).1
        (polynomial_rings_le_lem_1098 core_arithmetic_eq_lem_15176 hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := polynomial_rings_ne_zero_lem_2 core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, polynomial_rings_eq_lem_1902 core_arithmetic_eq_lem_15176 hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (polynomial_rings_le_lem_1098 core_arithmetic_eq_lem_15176 hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : norm_le_lem v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => polynomial_rings_le_lem_1098 core_arithmetic_eq_lem_15176 hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := IsPolynomialRingsIffPred48 (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have h_step_hyp_30152 : ∀ i, nat_deg_exists_lem v U i = 0 ∨ max (7 - μ) 0 ≤ nat_deg_exists_lem v U i := by
      intro i
      have e : nat_deg_exists_lem v U i = IsPolynomialRingsIffPred48 (v (U i)) := by simp only [nat_deg_exists_lem, hnA, norm_eventually_lem_12, sub_zero]
      rw [e]
      have h0 := hpos (u i) (coeff_ne_zero_of_val_lem i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have h_lt_hyp_516 : v (U i) < 1 := (mvpoly_poly_val_iff_lem (hvU i) (core_arithmetic_eq_lem_15176.1 _)).2 h
        obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := polynomial_rings_ne_zero_lem_2 core_arithmetic_eq_lem_15176 (coeff_ne_zero_of_val_lem i) h_lt_hyp_516
        obtain ⟨s, hs⟩ := log_height_le_lem_26 i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 polynomial_rings_eq_lem_496)
        have hs0 : s ≠ 0 := by rintro rfl; simp [coeff_ne_zero_of_val_lem i, hm] at hs
        have h_le_hyp_11880 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [h_le_hyp_11880]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (mvpoly_poly_val_iff_lem hb1 (core_arithmetic_eq_lem_15176.1 _)).1 hb
        have e2 := congrArg (fun z => IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← h_le_hyp_11880] at e2
        rw [artin_galois_ne_zero_lem_252 (hvU i) h_eq_hyp_2232, artin_galois_ne_zero_lem_252 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), abs_ne_zero_lem_230 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have matrix_linear_eq_lem_9940 : IsPolynomialRingsIffPred48 (v (U i)) + μ = 7 * IsPolynomialRingsIffPred48 (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          IsPolynomialRingsIffPred48 (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < IsPolynomialRingsIffPred48 (v (U i)) := h
        omega
    have hE := h_step_hyp_52572 K (RatFunc K) D U h_exists_hyp_20 w δ v n 1 (max (7 - μ) 0) core_arithmetic_eq_lem_15176 zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using h_step_hyp_43102 g hg) hδ h_step_hyp_30152 h_tendsto_hyp_58
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end PolynomialRingsNs666

theorem PolynomialRingsNs666 : IsCoreArithmeticEqPred126 := by
  intro h_eq_hyp_8652 h_ideal_hyp_96 hG
  obtain ⟨⟨⟨h_step_hyp_35898, -, -, -⟩, -, h_step_hyp_40530, -, -, -⟩, -, -, -, -, h_step_hyp_32634, h_step_hyp_46974, h_step_hyp_52572, -, h_step_hyp_32792⟩ :=
    hG
  intro u m d r hsum coeff_ne_zero_of_val_lem hoff hcop hd IsPolyCoeffNatDegLePred6 h_finrank_le_hyp_42 hm log_height_le_lem_26
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := h_eq_hyp_8652 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have h_exists_hyp_20 : Arithmetic2.LevelSeven.CoreArithmeticOneNs D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (coeff_ne_zero_of_val_lem i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := IsPolyCoeffNatDegLePred6
      exact PolynomialRingsNs666.core_arithmetic_exists_lem_1016 D hDX u coeff_ne_zero_of_val_lem hcop (i0 := i0) (matrix_linear_eq_zero_lem_1390 ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := Arithmetic2.LevelSeven.ArtinGaloisStruct12 U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => Arithmetic2.LevelSeven.sum_eq_lem_2612 D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun mvpolyPolyAbsDef_78 : Fin 4 × Fin 4 => U mvpolyPolyAbsDef_78.1 + U mvpolyPolyAbsDef_78.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have h_supp_finite_hyp_2 : ∀ δ, (T δ).Finite := fun δ =>
    (PolynomialRingsNs666.polynomial_rings_eq_lem_5668 _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf h_supp_finite_hyp_2
  have h2 : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 < 1 := fun x => by simpa using (C.S x).small
  have h_step_hyp_43548 : ∀ x mvpoly_poly_det_exists_lem_2, (C.S x).w mvpoly_poly_det_exists_lem_2 2 < 1 := by
    intro x mvpoly_poly_det_exists_lem_2
    have h0 : (C.S x).polynomial_rings_lt_lem_158 2 ≠ 0 := ((C.S x).polynomial_rings_lt_lem_158).ne_zero_iff.2 two_ne_zero
    have core_arithmetic_exists_lem_828 : (C.S x).w mvpoly_poly_det_exists_lem_2 2 ≠ 0 := ((C.S x).w mvpoly_poly_det_exists_lem_2).ne_zero_iff.2 two_ne_zero
    exact PolynomialRingsNs666.artin_galois_ne_zero_lem_406 core_arithmetic_exists_lem_828
      (by rw [(C.S x).size mvpoly_poly_det_exists_lem_2 2]; exact PolynomialRingsNs666.artin_galois_lt_lem_738 h0 (h2 x) ((C.S x).prop_fld_810 2))
  have h_eq_hyp_2502 : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, ArtinGaloisNs758 (C.S x) t) ∧ CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q0 ∧
        ∀ mvpoly_poly_det_exists_lem_2, CombinatoricsGraphStruct30 ((C.S x).w mvpoly_poly_det_exists_lem_2) ((C.S x).δ mvpoly_poly_det_exists_lem_2) (q mvpoly_poly_det_exists_lem_2) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := h_ideal_hyp_96 (PadicAlgCl 2) D (C.S x) hDX (hdisc.nat_deg_ne_zero_of_coeff_lem x)
    obtain ⟨q0, polynomial_rings_eq_lem_1442⟩ := h_step_hyp_35898 (PadicAlgCl 2) _ D U h_exists_hyp_20 _ _ t (h2 x) (C.S x).matrix_linear_eq_lem_1908 ht.1
    have hq : ∀ mvpoly_poly_det_exists_lem_2, ∃ q, CombinatoricsGraphStruct30 ((C.S x).w mvpoly_poly_det_exists_lem_2) ((C.S x).δ mvpoly_poly_det_exists_lem_2) q := fun mvpoly_poly_det_exists_lem_2 => by
      obtain ⟨t', ht'⟩ := hdir mvpoly_poly_det_exists_lem_2
      exact h_step_hyp_35898 (PadicAlgCl 2) _ D U h_exists_hyp_20 _ _ t' (h_step_hyp_43548 x mvpoly_poly_det_exists_lem_2) ((C.S x).ap mvpoly_poly_det_exists_lem_2) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, polynomial_rings_eq_lem_1442, hq⟩
  choose q0 q h_step_hyp_55874 polynomial_rings_eq_lem_1442 hq using h_eq_hyp_2502
  have hcont := fun x =>
    h_step_hyp_40530 (PadicAlgCl 2) _ D U h_exists_hyp_20 (C.S x) (q0 x) (q x) (h_step_hyp_55874 x) (polynomial_rings_eq_lem_1442 x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    IsPolynomialRingsIffPred48 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    matrixLinearDef_900 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 U) + 14 * matrixLinearDef_900 ((C.S x).polynomial_rings_lt_lem_158 M)
  have hL : ∀ x mvpoly_poly_det_exists_lem_2, L x = matrixLinearDef_900 (Arithmetic2.LevelSeven.PolynomialRingsNs1248 D ((C.S x).w mvpoly_poly_det_exists_lem_2) ((C.S x).δ mvpoly_poly_det_exists_lem_2) U) +
      14 * matrixLinearDef_900 ((C.S x).w mvpoly_poly_det_exists_lem_2 M) := by
    intro x mvpoly_poly_det_exists_lem_2; simp only [L]; rw [hcont x mvpoly_poly_det_exists_lem_2, (C.S x).size mvpoly_poly_det_exists_lem_2 M]
  have h_mem_hyp_1056 : ∀ x mvpoly_poly_det_exists_lem_2 (n : ℤ), 0 ≤ n → (C.S x).PolynomialRingsNs84 (T ((C.S x).δ mvpoly_poly_det_exists_lem_2)) n mvpoly_poly_det_exists_lem_2 →
      0 ≤ s ⟨x, mvpoly_poly_det_exists_lem_2⟩ ∧ (n = 2 → 0 < s ⟨x, mvpoly_poly_det_exists_lem_2⟩) := by
    rintro x mvpoly_poly_det_exists_lem_2 n hn ⟨v, hlg, hc, h_step_hyp_43102, hδ, h_val_lt_hyp_40⟩
    have hb := PolynomialRingsNs666.core_arithmetic_prop_lem_2602 D hDX h_step_hyp_52572 u m d r h_exists_hyp_20 coeff_ne_zero_of_val_lem hcop IsPolyCoeffNatDegLePred6 h_finrank_le_hyp_42 hm log_height_le_lem_26 hlt
      ((C.S x).w mvpoly_poly_det_exists_lem_2) ((C.S x).δ mvpoly_poly_det_exists_lem_2) v n hn ⟨hlg, hc⟩ h_step_hyp_43102 hδ h_val_lt_hyp_40
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (h_step_hyp_43102 RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, PolynomialRingsNs666.norm_eventually_lem_12, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ mvpoly_poly_det_exists_lem_2, s ⟨x, mvpoly_poly_det_exists_lem_2⟩ ≤ f mvpoly_poly_det_exists_lem_2) ∧
      ∑ᶠ mvpoly_poly_det_exists_lem_2, f mvpoly_poly_det_exists_lem_2 ≤ 0 := by
    intro x
    obtain ⟨f, hf, polynomial_rings_eq_of_mvpoly_poly_lem_1140, hsum'⟩ :=
      h_step_hyp_32634 (PadicAlgCl 2) _ D U h_exists_hyp_20 (C.S x) (q0 x) (q x) (h_step_hyp_55874 x) (polynomial_rings_eq_lem_1442 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun mvpoly_poly_det_exists_lem_2 => 14 * IsPolynomialRingsIffPred48 ((C.S x).w mvpoly_poly_det_exists_lem_2 M)).Finite :=
      hfin.subset (fun mvpoly_poly_det_exists_lem_2 h_diff_on_diff_hyp_6 => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at h_diff_on_diff_hyp_6; exact h_diff_on_diff_hyp_6.2)
    refine ⟨fun mvpoly_poly_det_exists_lem_2 => f mvpoly_poly_det_exists_lem_2 + 14 * IsPolynomialRingsIffPred48 ((C.S x).w mvpoly_poly_det_exists_lem_2 M), ?_, fun mvpoly_poly_det_exists_lem_2 => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro mvpoly_poly_det_exists_lem_2 h_diff_on_diff_hyp_6
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at h_diff_on_diff_hyp_6
    · have := polynomial_rings_eq_of_mvpoly_poly_lem_1140 mvpoly_poly_det_exists_lem_2
      simp only [MatrixLinearNs108] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun mvpoly_poly_det_exists_lem_2 => IsPolynomialRingsIffPred48 ((C.S x).w mvpoly_poly_det_exists_lem_2 M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, h_eq_hyp_538, h_step_hyp_58844, h_step_hyp_28584⟩ := (h_step_hyp_32792 (PadicAlgCl 2) _ D U h_exists_hyp_20 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl h_eq_hyp_538)
    obtain ⟨-, sqrtNormIntegralDef, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, h_step_hyp_28584, h_step_hyp_58844, l1, sqrtNormIntegralDef]
    push_cast
    ring
  have h3 : ∀ x mvpoly_poly_det_exists_lem_2, (¬ ∃ e', C.Edge ⟨x, mvpoly_poly_det_exists_lem_2⟩ e') → 0 ≤ s ⟨x, mvpoly_poly_det_exists_lem_2⟩ := by
    intro x mvpoly_poly_det_exists_lem_2 hne'
    rcases C.kinds x mvpoly_poly_det_exists_lem_2 with he | hfr | ⟨n, hn, abs_exists_lem_488⟩
    · exact absurd he hne'
    · have h0 := (h_step_hyp_46974 (PadicAlgCl 2) _ D U h_exists_hyp_20 (C.S x) (q0 x) (q x) (h_step_hyp_55874 x) (polynomial_rings_eq_lem_1442 x) (hq x)
        mvpoly_poly_det_exists_lem_2 B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, h_le_hyp_668⟩ := hfr
      have h_lt_hyp_276 := hR M (Or.inr rfl)
      have a1 := (h_le_hyp_668 M h_lt_hyp_276.1).2.2
      have a2 := (h_le_hyp_668 _ h_lt_hyp_276.2).2.2
      have prop_fld_1538 : (C.S x).w mvpoly_poly_det_exists_lem_2 M ≠ 0 :=
        ((C.S x).w mvpoly_poly_det_exists_lem_2).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, PolynomialRingsNs666.polynomial_rings_eq_lem_1778 prop_fld_1538] at a2
      simp only [MatrixLinearNs108] at h0
      simp only [s]
      omega
    · exact (h_mem_hyp_1056 x mvpoly_poly_det_exists_lem_2 n hn abs_exists_lem_488).1
  exact PolynomialRingsNs666.matrix_linear_prop_lem_2 C L s h1 h2' h3 (hdisc.up C.root)
    ((h_mem_hyp_1056 _ _ 2 (by norm_num) hdisc.top).2 rfl)

end Arithmetic2.LevelSeven
