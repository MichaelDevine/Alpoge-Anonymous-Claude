import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs2083

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma aux_ne_zero_lem_324 (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma aux_eq_lem_14351 (r : ℝ) (k : ℤ) : aux_sym_6360 (mk r k) = r := by
  simp [aux_sym_6360, mk]

lemma aux_lem_11150 (r : ℝ) (k : ℤ) : aux_sym_9748 (mk r k) = -k := by
  simp [aux_sym_9748, mk]


lemma aux_sym_10709 {γ : Γ} (h : γ ≠ 0) : γ = mk (aux_sym_6360 γ) (-aux_sym_9748 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [aux_sym_6360, aux_sym_9748, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma aux_lem_581 (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma aux_eq_lem_18 : mk 0 0 = 1 := rfl

lemma aux_lem_10182 : aux_sym_9748 (1 : Γ) = 0 := by rw [← aux_eq_lem_18, aux_lem_11150]; rfl

lemma aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by rw [← aux_eq_lem_18, aux_eq_lem_14351]

lemma aux_iff_lem_43 (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma aux_lem_10337 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_9748 (a * b) = aux_sym_9748 a + aux_sym_9748 b := by
  rw [aux_sym_10709 ha, aux_sym_10709 hb, aux_lem_581, aux_lem_11150, aux_lem_11150, aux_lem_11150]; ring

lemma aux_lem_10854 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_6360 (a * b) = aux_sym_6360 a + aux_sym_6360 b := by
  rw [aux_sym_10709 ha, aux_sym_10709 hb, aux_lem_581, aux_eq_lem_14351, aux_eq_lem_14351, aux_eq_lem_14351]

lemma aux_eq_lem_11043 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_9748 (a ^ n) = n * aux_sym_9748 a := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma aux_lem_27474 {a : Γ} (ha : a ≠ 0) (n : ℕ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  induction n with
  | zero => simp [aux_sym_1385]
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma aux_eq_lem_4225 {a : Γ} (ha : a ≠ 0) : aux_sym_9748 a⁻¹ = -aux_sym_9748 a := by
  have h := aux_lem_10337 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [aux_lem_10182] at h
  omega

lemma aux_iff_lem_58 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a = 0) : a ≤ 1 ↔ 0 ≤ aux_sym_9748 a := by
  have e := aux_sym_10709 ha
  rw [hl] at e
  rw [e, ← aux_eq_lem_18, aux_iff_lem_43, aux_lem_11150]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma aux_sym_59 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a = 0) : a < 1 ↔ 0 < aux_sym_9748 a := by
  have e := aux_sym_10709 ha
  rw [hl] at e
  rw [← not_le, e, ← aux_eq_lem_18, aux_iff_lem_43, aux_lem_11150]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma aux_lt_lem_629 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a < 0) : a < 1 := by
  have e := aux_sym_10709 ha
  rw [← not_le, e, ← aux_eq_lem_18, aux_iff_lem_43]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma aux_lt_lem_1086 {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : aux_sym_9748 a = 0) : aux_sym_6360 a < 0 := by
  have e := aux_sym_10709 ha
  rw [ho] at e
  rw [e, ← aux_eq_lem_18, ← not_le, aux_iff_lem_43] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma aux_eq_lem_2529 {a : Γ} (ha : a ≠ 0) (hl : aux_sym_6360 a = 0) (ho : aux_sym_9748 a = 0) : a = 1 := by
  rw [aux_sym_10709 ha, hl, ho]; rfl

end AuxNs2083

namespace AuxNs2083
variable {K : Type} [Field K]

lemma eq_of_valuation_lem_60 {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  aux_eq_lem_2529 (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (aux_sym_6589.1 _) (aux_sym_6589.2 c)

lemma aux_lem_32103 {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, eq_of_valuation_lem_60 aux_sym_6589 hc, one_mul]

lemma poly_alg_hom_le_of_valuation_lem {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [aux_lem_32103 aux_sym_6589 hc]; exact pow_le_one' hX n

lemma poly_alg_hom_eq_of_valuation_lem_2 {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact eq_of_valuation_lem_60 aux_sym_6589 hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (poly_alg_hom_le_of_valuation_lem aux_sym_6589 hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma aux_lem_159 [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    eq_of_valuation_lem_60 aux_sym_6589 (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact aux_sym_8036 b ((mem_roots hp).1 hb)

lemma poly_alg_hom_le_of_valuation_lem_3 {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [aux_lem_32103 aux_sym_6589 hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma poly_alg_hom_eq_of_valuation_lem {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := aux_lem_32103 aux_sym_6589 (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (poly_alg_hom_le_of_valuation_lem_3 aux_sym_6589 hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma poly_alg_hom_eq_of_valuation_lem_3 {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : aux_sym_9748 (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * aux_sym_9748 (v RatFunc.X) := by
  rw [poly_alg_hom_eq_of_valuation_lem aux_sym_6589 hX hp, aux_eq_lem_11043 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma aux_eq_lem_10204 (hD : D RatFunc.X = 1) (p : K[X]) :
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

lemma aux_eq_lem_4752 {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma poly_le_lem_122 (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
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

end AuxNs2083

namespace AuxNs2083
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma le_of_valuation_lem_326 (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (aux_sym_6589 : aux_sym_9762 K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ aux_sym_9748 (v g) → 2 * -aux_sym_9748 (v RatFunc.X) ≤ aux_sym_9748 (v (D g))) ∧
      -aux_sym_9748 (v RatFunc.X) ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g) := by
  have h_step_54353 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : aux_sym_9748 (v RatFunc.X) < 0 := by
    have := mt (aux_iff_lem_58 h_step_54353 (aux_sym_6589.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have h_step_8840 : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have h_step_5815 := aux_eq_lem_4752 D (a := algebraMap K[X] (RatFunc K) p) h_step_8840
  rw [aux_eq_lem_10204 D hD, aux_eq_lem_10204 D hD, ← map_mul, ← map_mul, ← map_sub] at h_step_5815
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_step_5815
    exact hg ((mul_eq_zero.1 h_step_5815).resolve_right (pow_ne_zero _ h_step_8840))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have h_step_28524 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have h_step_508 : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 h_step_8840
  have e1 := congrArg (fun z => aux_sym_9748 (v z)) h_step_5815
  simp only [map_mul, map_pow] at e1
  rw [aux_lem_10337 h_step_28524 (pow_ne_zero _ h_step_508), aux_eq_lem_11043 h_step_508, poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX hq, poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX hr0] at e1
  have h_step_9735 : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) h_step_8840)
  have e2 : aux_sym_9748 (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      aux_sym_9748 (v (algebraMap K[X] (RatFunc K) q)) = aux_sym_9748 (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← aux_lem_10337 h_step_9735 h_step_508, ← map_mul, div_mul_cancel₀ _ h_step_8840]
  rw [poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX hq, poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := poly_le_lem_122 p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := aux_sym_9748 (v RatFunc.X)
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
        have aux_sym_8921 : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left aux_sym_8921 hp hlc)
        have h2 := poly_le_lem_122 p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma aux_sym_8187 [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (aux_sym_8036 i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have h_step_13812 : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have h_step_48230 : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (aux_sym_8036 j)
  have e := aux_eq_lem_4752 D (a := algebraMap K[X] (RatFunc K) (u i0)) h_step_48230
  rw [h0, zero_mul, aux_eq_lem_10204 D hD, aux_eq_lem_10204 D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (aux_sym_8036 i0)).2 hb
  obtain ⟨s, hs, aux_sym_4289⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (aux_sym_8036 i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have aux_sym_755 : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 aux_sym_755 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have aux_sym_8090 : s.eval b ≠ 0 := fun h' => aux_sym_4289 (dvd_iff_isRoot.2 h')
    have aux_sym_6640 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero h_step_13812 (mul_ne_zero aux_sym_6640 aux_sym_8090) this

end AuxNs2083

namespace AuxNs2083

lemma of_list_lem_46 {F : Type} [Field F] (N : ℕ) (L : List F) : (auxDef_1897 N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma aux_sym_38 {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : AuxNs3564.Complex p K F D base T) (L : C.V → ℝ)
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
      · obtain ⟨e', aux_sym_7719⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ aux_sym_7719
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, aux_sym_9274, hsum⟩ := h1 x
    have aux_sym_706 : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (aux_sym_9274 d)
    have := single_le_finsum d hfin aux_sym_706
    have := hnn d
    have := aux_sym_9274 d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have aux_sym_3246 : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (aux_sym_3246 _ (C.conn x0)) d0) h4.ne'

end AuxNs2083

namespace AuxNs2083
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma aux_le_lem_7119 (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (h_step_46538 : auxDef_12683) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (aux_sym_8036 : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (aux_sym_8921 : ∃ i, (u i).natDegree = d)
    (h_step_13311 : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (aux_sym_2075 : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (aux_sym_6589 : aux_sym_9762 K v)
    (h_step_38058 : ∀ g, D g ≠ 0 → (0 ≤ aux_sym_9748 (v g) → n ≤ aux_sym_9748 (v (D g))) ∧ n - 1 ≤ aux_sym_9748 (v (D g)) - aux_sym_9748 (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ aux_sym_5167.aux_sym_6426.aux_sym_10853 D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * aux_sym_9748 (w (algebraMap K[X] (RatFunc K) m)) ∧
      (aux_sym_9748 (v RatFunc.X) < 0 →
        0 < aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * aux_sym_9748 (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have h_step_23726 : ∀ g ∈ aux_sym_5167.aux_sym_6426.aux_sym_10853 D δ U, aux_sym_9748 (w g) = aux_sym_9748 (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have h_step_54353 : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (aux_sym_8036 i))
  have h_step_12914 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : aux_sym_9748 (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, aux_iff_lem_58 h_step_54353 (aux_sym_6589.1 _)]; omega
    set k := -aux_sym_9748 (v RatFunc.X) with hk
    have aux_sym_6142 : 0 < k := by omega
    obtain ⟨i0, aux_sym_8999⟩ := aux_sym_8921
    have hnA : aux_sym_4 v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [poly_alg_hom_eq_of_valuation_lem aux_sym_6589 hX1 (aux_sym_8036 i)]
        apply pow_le_pow_right₀ hX1.le
        rcases h_step_13311 i with h | h <;> omega
      · rw [← aux_sym_8999, ← poly_alg_hom_eq_of_valuation_lem aux_sym_6589 hX1 (aux_sym_8036 i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have h_step_26621 : ∀ i, aux_sym_61 v U i = 0 ∨ k * t ≤ aux_sym_61 v U i := by
      intro i
      have e : aux_sym_61 v U i = k * (d - (u i).natDegree) := by
        simp only [aux_sym_61]
        rw [hnA, aux_eq_lem_11043 h_step_54353, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX1 (aux_sym_8036 i), hk]
        ring
      rw [e]
      rcases h_step_13311 i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ aux_sym_6142.le
        omega
    have hE := h_step_46538 K (RatFunc K) D U h_step_2799 w δ v (2 * k) k (k * t) aux_sym_6589 aux_sym_6142.le
      (mul_nonneg aux_sym_6142.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := le_of_valuation_lem_326 D hD aux_sym_6589 hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ h_step_26621 h_step_23726
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : aux_sym_9748 (v M) = -(k * m.natDegree) := by
      rw [hM, poly_alg_hom_eq_of_valuation_lem_3 aux_sym_6589 hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 aux_sym_6142.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (aux_iff_lem_58 h_step_54353 (aux_sym_6589.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ aux_sym_9748 (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (aux_iff_lem_58 (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (aux_sym_6589.1 _)).1
        (poly_alg_hom_le_of_valuation_lem aux_sym_6589 hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := aux_lem_159 aux_sym_6589 (aux_sym_8036 i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, poly_alg_hom_eq_of_valuation_lem_2 aux_sym_6589 hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (poly_alg_hom_le_of_valuation_lem aux_sym_6589 hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : aux_sym_4 v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => poly_alg_hom_le_of_valuation_lem aux_sym_6589 hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := aux_sym_9748 (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have h_step_26621 : ∀ i, aux_sym_61 v U i = 0 ∨ max (7 - μ) 0 ≤ aux_sym_61 v U i := by
      intro i
      have e : aux_sym_61 v U i = aux_sym_9748 (v (U i)) := by simp only [aux_sym_61, hnA, aux_lem_10182, sub_zero]
      rw [e]
      have h0 := hpos (u i) (aux_sym_8036 i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have h_step_13577 : v (U i) < 1 := (aux_sym_59 (hvU i) (aux_sym_6589.1 _)).2 h
        obtain ⟨b, aux_sym_989, hb⟩ := aux_lem_159 aux_sym_6589 (aux_sym_8036 i) h_step_13577
        obtain ⟨s, hs⟩ := aux_sym_2075 i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 aux_sym_989)
        have hs0 : s ≠ 0 := by rintro rfl; simp [aux_sym_8036 i, hm] at hs
        have h_step_42629 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [h_step_42629]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (aux_sym_59 hb1 (aux_sym_6589.1 _)).1 hb
        have e2 := congrArg (fun z => aux_sym_9748 (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← h_step_42629] at e2
        rw [aux_lem_10337 (hvU i) h_step_12914, aux_lem_10337 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), aux_eq_lem_11043 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have aux_sym_7858 : aux_sym_9748 (v (U i)) + μ = 7 * aux_sym_9748 (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          aux_sym_9748 (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < aux_sym_9748 (v (U i)) := h
        omega
    have hE := h_step_46538 K (RatFunc K) D U h_step_2799 w δ v n 1 (max (7 - μ) 0) aux_sym_6589 zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using h_step_38058 g hg) hδ h_step_26621 h_step_23726
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end AuxNs2083

theorem AuxNs2083 : auxDef_789 := by
  intro h_step_49374 h_step_36126 hG
  obtain ⟨⟨⟨h_step_31670, -, -, -⟩, -, h_step_35790, -, -, -⟩, -, -, -, -, h_step_28762, h_step_41498, h_step_46538, -, h_step_28899⟩ :=
    hG
  intro u m d r hsum aux_sym_8036 hoff hcop hd aux_sym_8921 h_step_13311 hm aux_sym_2075
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := h_step_49374 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have h_step_2799 : aux_sym_5167.aux_sym_6426.aux_sym_9970 D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (aux_sym_8036 i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, aux_sym_8999⟩ := aux_sym_8921
      exact AuxNs2083.aux_sym_8187 D hDX u aux_sym_8036 hcop (i0 := i0) (aux_sym_8999 ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := aux_sym_5167.aux_sym_6426.aux_sym_363 U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => aux_sym_5167.aux_sym_6426.aux_sym_10853 D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun aux_sym_9412 : Fin 4 × Fin 4 => U aux_sym_9412.1 + U aux_sym_9412.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have h_step_16102 : ∀ δ, (T δ).Finite := fun δ =>
    (AuxNs2083.of_list_lem_46 _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf h_step_16102
  have h2 : ∀ x, (C.S x).aux_sym_6643 2 < 1 := fun x => by simpa using (C.S x).small
  have h_step_38452 : ∀ x aux_sym_4684, (C.S x).w aux_sym_4684 2 < 1 := by
    intro x aux_sym_4684
    have h0 : (C.S x).aux_sym_6643 2 ≠ 0 := ((C.S x).aux_sym_6643).ne_zero_iff.2 two_ne_zero
    have aux_sym_6653 : (C.S x).w aux_sym_4684 2 ≠ 0 := ((C.S x).w aux_sym_4684).ne_zero_iff.2 two_ne_zero
    exact AuxNs2083.aux_lt_lem_629 aux_sym_6653
      (by rw [(C.S x).size aux_sym_4684 2]; exact AuxNs2083.aux_lt_lem_1086 h0 (h2 x) ((C.S x).aux_sym_4058 2))
  have h_step_14244 : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, AuxNs1828 (C.S x) t) ∧ AuxStruct248 (C.S x).aux_sym_6643 (C.S x).δ0 q0 ∧
        ∀ aux_sym_4684, AuxStruct248 ((C.S x).w aux_sym_4684) ((C.S x).δ aux_sym_4684) (q aux_sym_4684) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := h_step_36126 (PadicAlgCl 2) D (C.S x) hDX (hdisc.aux_sym_1762 x)
    obtain ⟨q0, aux_sym_2439⟩ := h_step_31670 (PadicAlgCl 2) _ D U h_step_2799 _ _ t (h2 x) (C.S x).aux_sym_1668 ht.1
    have hq : ∀ aux_sym_4684, ∃ q, AuxStruct248 ((C.S x).w aux_sym_4684) ((C.S x).δ aux_sym_4684) q := fun aux_sym_4684 => by
      obtain ⟨t', ht'⟩ := hdir aux_sym_4684
      exact h_step_31670 (PadicAlgCl 2) _ D U h_step_2799 _ _ t' (h_step_38452 x aux_sym_4684) ((C.S x).ap aux_sym_4684) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, aux_sym_2439, hq⟩
  choose q0 q h_step_49492 aux_sym_2439 hq using h_step_14244
  have hcont := fun x =>
    h_step_35790 (PadicAlgCl 2) _ D U h_step_2799 (C.S x) (q0 x) (q x) (h_step_49492 x) (aux_sym_2439 x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    aux_sym_9748 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * aux_sym_9748 ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    aux_sym_6360 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D (C.S x).aux_sym_6643 (C.S x).δ0 U) + 14 * aux_sym_6360 ((C.S x).aux_sym_6643 M)
  have hL : ∀ x aux_sym_4684, L x = aux_sym_6360 (aux_sym_5167.aux_sym_6426.aux_sym_5734 D ((C.S x).w aux_sym_4684) ((C.S x).δ aux_sym_4684) U) +
      14 * aux_sym_6360 ((C.S x).w aux_sym_4684 M) := by
    intro x aux_sym_4684; simp only [L]; rw [hcont x aux_sym_4684, (C.S x).size aux_sym_4684 M]
  have h_step_13132 : ∀ x aux_sym_4684 (n : ℤ), 0 ≤ n → (C.S x).AuxNs329 (T ((C.S x).δ aux_sym_4684)) n aux_sym_4684 →
      0 ≤ s ⟨x, aux_sym_4684⟩ ∧ (n = 2 → 0 < s ⟨x, aux_sym_4684⟩) := by
    rintro x aux_sym_4684 n hn ⟨v, hlg, hc, h_step_38058, hδ, h_step_52567⟩
    have hb := AuxNs2083.aux_le_lem_7119 D hDX h_step_46538 u m d r h_step_2799 aux_sym_8036 hcop aux_sym_8921 h_step_13311 hm aux_sym_2075 hlt
      ((C.S x).w aux_sym_4684) ((C.S x).δ aux_sym_4684) v n hn ⟨hlg, hc⟩ h_step_38058 hδ h_step_52567
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (h_step_38058 RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, AuxNs2083.aux_lem_10182, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ aux_sym_4684, s ⟨x, aux_sym_4684⟩ ≤ f aux_sym_4684) ∧
      ∑ᶠ aux_sym_4684, f aux_sym_4684 ≤ 0 := by
    intro x
    obtain ⟨f, hf, aux_sym_9274, hsum'⟩ :=
      h_step_28762 (PadicAlgCl 2) _ D U h_step_2799 (C.S x) (q0 x) (q x) (h_step_49492 x) (aux_sym_2439 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun aux_sym_4684 => 14 * aux_sym_9748 ((C.S x).w aux_sym_4684 M)).Finite :=
      hfin.subset (fun aux_sym_4684 h_step_12493 => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at h_step_12493; exact h_step_12493.2)
    refine ⟨fun aux_sym_4684 => f aux_sym_4684 + 14 * aux_sym_9748 ((C.S x).w aux_sym_4684 M), ?_, fun aux_sym_4684 => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro aux_sym_4684 h_step_12493
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at h_step_12493
    · have := aux_sym_9274 aux_sym_4684
      simp only [AuxNs336] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun aux_sym_4684 => aux_sym_9748 ((C.S x).w aux_sym_4684 M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, h_step_3337, h_step_52087, h_step_25265⟩ := (h_step_28899 (PadicAlgCl 2) _ D U h_step_2799 ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl h_step_3337)
    obtain ⟨-, aux_sym_1247, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, h_step_25265, h_step_52087, l1, aux_sym_1247]
    push_cast
    ring
  have h3 : ∀ x aux_sym_4684, (¬ ∃ e', C.Edge ⟨x, aux_sym_4684⟩ e') → 0 ≤ s ⟨x, aux_sym_4684⟩ := by
    intro x aux_sym_4684 hne'
    rcases C.kinds x aux_sym_4684 with he | hfr | ⟨n, hn, aux_sym_9403⟩
    · exact absurd he hne'
    · have h0 := (h_step_41498 (PadicAlgCl 2) _ D U h_step_2799 (C.S x) (q0 x) (q x) (h_step_49492 x) (aux_sym_2439 x) (hq x)
        aux_sym_4684 B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, h_step_2433⟩ := hfr
      have h_step_7053 := hR M (Or.inr rfl)
      have a1 := (h_step_2433 M h_step_7053.1).2.2
      have a2 := (h_step_2433 _ h_step_7053.2).2.2
      have aux_sym_7333 : (C.S x).w aux_sym_4684 M ≠ 0 :=
        ((C.S x).w aux_sym_4684).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, AuxNs2083.aux_eq_lem_4225 aux_sym_7333] at a2
      simp only [AuxNs336] at h0
      simp only [s]
      omega
    · exact (h_step_13132 x aux_sym_4684 n hn aux_sym_9403).1
  exact AuxNs2083.aux_sym_38 C L s h1 h2' h3 (hdisc.up C.root)
    ((h_step_13132 _ _ 2 (by norm_num) hdisc.top).2 rfl)

end aux_sym_5167.aux_sym_6426
