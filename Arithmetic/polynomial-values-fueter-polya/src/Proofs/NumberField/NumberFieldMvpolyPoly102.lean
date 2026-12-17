module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly83
public import Proofs.NumberField.NumberFieldMvpolyPoly104

public section

noncomputable section
namespace AuxNs3019.AuxNs3895.aux_sym_309
open NumberField Height Real Module Polynomial aux_sym_5167.V.aux_sym_7037 AuxNs3019.AuxNs3895.NumberFieldMvpolyNs14

namespace AuxNs641

variable {d n : ℕ}

def auxDef_6538 (n : ℕ) (q : ℚ) (i : ℕ) : ℤ := q.num ^ i * (q.den : ℤ) ^ (n - i)

def mvpolySumDef_19 (c : Fin d × Fin (n + 1) → auxDef_13443 d n) (z : ℚ × ℚ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (auxDef_6538 n z.2 p.1 * auxDef_6538 n z.1 p.2) * MvPolynomial.X (c p)

def mvpolySumDef_25 (z : ℚ × ℚ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  ∑ q : Fin (n + 1), MvPolynomial.C ((z.2.den : ℤ) ^ n * auxDef_6538 n z.1 q) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl q)))

def auxDef_12636 (a : Fin 3) : MvPolynomial (auxDef_13443 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def mvpolyDef_320 (z : ℚ × ℚ) : MvPolynomial (auxDef_13443 d n) ℤ :=
  mvpolySumDef_19 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * mvpolySumDef_25 z -
    ∏ a : Fin 3, (mvpolySumDef_19 Sum.inl z - auxDef_12636 a * mvpolySumDef_25 z)

def mvpolyFinsetDef_20 (T : Finset (ℚ × ℚ)) (E : Finset ℚ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (auxDef_13443 d n) ℤ) :=
  {f | (∃ z ∈ T, z.1 ∉ E ∧ f = mvpolyDef_320 z) ∨ f = inverse i j l}

theorem aux_eq_lem_13048 {k : Type} [Field k] [CharZero k] (q : ℚ) {i : ℕ} (hi : i ≤ n) :
    (auxDef_6538 n q i : k) = (q : k) ^ i * (q.den : k) ^ n := by
  have hden : (q.den : k) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hnum : (q.num : k) = (q : k) * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [auxDef_6538]
  push_cast
  rw [hnum, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

theorem aux_ne_zero_lem_695 {k : Type} [Field k] [CharZero k] (z : ℚ × ℚ) : (z.2.den : k) ^ n * (z.1.den : k) ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 z.2.den_ne_zero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 z.1.den_ne_zero))

theorem mvpoly_aeval_lem_11 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : auxDef_13443 d n → k)
    (c : Fin d × Fin (n + 1) → auxDef_13443 d n) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolySumDef_19 c z) =
      (z.2.den : k) ^ n * (z.1.den : k) ^ n * (aux_decl_447 fun p => u (c p)).evalEval (z.1 : k) (z.2 : k) := by
  rw [sum_eq_lem_819, Finset.mul_sum]
  simp only [mvpolySumDef_19, map_sum, map_mul, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [aux_eq_lem_13048 _ (by have := p.1.2; omega), aux_eq_lem_13048 _ (by have := p.2.2; omega)]
  ring

theorem mvpoly_aeval_eq_lem_4 {k : Type} [Field k] [CharZero k] (u : auxDef_13443 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolySumDef_25 (d := d) z) = (z.2.den : k) ^ n * (z.1.den : k) ^ n *
      (polySumDef_32 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) := by
  rw [eval_sum_eq_lem_8, Finset.mul_sum]
  simp only [mvpolySumDef_25, map_sum, map_mul, map_pow, map_natCast, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [aux_eq_lem_13048 _ (by have := q.2; omega)]
  ring

theorem mvpoly_aeval_eq_lem_123 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : auxDef_13443 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolyDef_320 z) = ((z.2.den : k) ^ n * (z.1.den : k) ^ n) ^ 3 *
      ((aux_decl_447 fun p => u (Sum.inr (Sum.inl p))).evalEval (z.1 : k) (z.2 : k) ^ 2 *
          (polySumDef_32 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) -
        ∏ a : Fin 3, ((aux_decl_447 fun p => u (Sum.inl p)).evalEval (z.1 : k) (z.2 : k) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            (polySumDef_32 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k))) := by
  simp only [mvpolyDef_320, map_sub, map_mul, map_pow, map_prod, mvpoly_aeval_lem_11 hdn, mvpoly_aeval_eq_lem_4, auxDef_12636,
    MvPolynomial.aeval_X]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem prod_eq_lem_90 {k : Type} [Field k] {x y y' : k} (hx : x ≠ 0) (e : Fin 3 → k) :
    y' ^ 2 * x - ∏ a : Fin 3, (y - e a * x) = x ^ 3 * ((y' / x) ^ 2 - ∏ a : Fin 3, (y / x - e a)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp

theorem of_finset_card_lem_10 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (ℚ × ℚ)} {E : Finset ℚ}
    {i : Fin d} {j l : Fin (n + 1)} (hdn : d ≤ n) (hE : E.card ≤ n) (u : auxDef_13443 d n → k)
    (hu : AuxNs434 (mvpolyFinsetDef_20 T E i j l) u) (h_step_11691 : S 0) (hS : ∀ s, S (u s)) : polyFinsetCardDef_10 S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [mvpoly_aeval_eq_zero_lem_4] at hinv
  have aux_sym_8200 : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at aux_sym_8200
  obtain ⟨⟨hbl, hm⟩, ⟨aux_sym_3145, h_step_32407⟩, h12⟩ := aux_sym_8200
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : polySumDef_32 b ≠ 0 := fun h => hbl (by rw [← coeff_eq_lem_108 b l, h, coeff_zero])
  have h_step_43002 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → AuxNs6069 S d (2 * n) (aux_decl_447 c) (polySumDef_32 b) :=
    fun c hc => ⟨poly_lt_lem_24 hd c, fun i => (poly_coeff_le_lem_21 c i).trans (by omega), hB,
      (poly_le_lem_128 b).trans (by omega),
      fun i j => (coeff_eq_zero_lem_54 c i j).elim (fun h => h ▸ h_step_11691) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_eq_zero_lem_22 b j).elim (fun h => h ▸ h_step_11691) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℚ := (T.image fun z => z.1).filter fun x => (polySumDef_32 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (polySumDef_32 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℚ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Rat.cast_injective h
      _ ≤ (polySumDef_32 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (polySumDef_32 b).natDegree := card_roots' _
      _ ≤ n := poly_le_lem_128 b
  refine ⟨aux_decl_447 a, aux_decl_447 a', polySumDef_32 b, e, E ∪ R, h_step_43002 a fun p => hS _, h_step_43002 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_eq_lem_64 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_eq_lem_108]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy aux_sym_3145
      | exact absurd hxy.symm aux_sym_3145
      | exact absurd hxy h_step_32407
      | exact absurd hxy.symm h_step_32407
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_step_18620
    simp only [Finset.mem_union, not_or] at h_step_18620
    have hB0 : (polySumDef_32 b).eval (z.1 : k) ≠ 0 := fun h =>
      h_step_18620.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_step_18620.1, rfl⟩)
    rw [mvpoly_aeval_eq_lem_123 hdn, prod_eq_lem_90 hB0] at hr
    have hr' := (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (aux_ne_zero_lem_695 z)))).resolve_left
      (pow_ne_zero _ hB0)
    exact sub_eq_zero.1 hr'

theorem aux_lem_9275 {k : Type} [Field k] [CharZero k] {S : k → Prop} {T : Finset (ℚ × ℚ)} (hdn : d ≤ n)
    (h : polyFinsetCardDef_10 S d n T) : ∃ E : Finset ℚ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : auxDef_13443 d n → k),
      AuxNs434 (mvpolyFinsetDef_20 T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, h_step_18620, rfl⟩ | rfl)
  · rw [mvpoly_aeval_eq_lem_123 hdn]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [coeff_eq_of_poly_lem_11 hA.1 hA.2.1, coeff_eq_of_poly_lem_11 hA'.1 hA'.2.1, coeff_eq_of_poly_lem_67 hA.2.2.2.1]
    obtain ⟨hB0, aux_sym_6589⟩ := hT z hz h_step_18620
    rw [prod_eq_lem_90 hB0, aux_sym_6589, sub_self, mul_zero, mul_zero]
  · rw [mvpoly_aeval_eq_zero_lem_4]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have aux_sym_8036 : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at aux_sym_8036
    rw [inv_mul_cancel₀ aux_sym_8036, sub_self]

theorem exp_le_lem_36 {q : ℚ} {J : ℝ} (h : logHeight₁ q ≤ J) : |(q.num : ℝ)| ≤ exp J ∧ (q.den : ℝ) ≤ exp J := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_right q.den_pos
  have hle := (Real.log_le_iff_le_exp hpos).1 h
  refine ⟨?_, (by exact_mod_cast le_max_right q.num.natAbs q.den : (q.den : ℝ) ≤ _).trans hle⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (by exact_mod_cast le_max_left q.num.natAbs q.den : (q.num.natAbs : ℝ) ≤ _).trans hle

theorem aux_le_lem_8160 {q : ℚ} {K : ℝ} (hnum : |(q.num : ℝ)| ≤ K) (hden : (q.den : ℝ) ≤ K) {i : ℕ}
    (hi : i ≤ n) : |((auxDef_6538 n q i : ℤ) : ℝ)| ≤ K ^ n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hnum
  rw [auxDef_6538]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |(q.num : ℝ)| ^ i * (q.den : ℝ) ^ (n - i) ≤ K ^ i * K ^ (n - i) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum i) (pow_le_pow_left₀ (by positivity) hden _)
          (by positivity) (by positivity)
    _ = K ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem aux_lem_23162 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) (c : Fin d × Fin (n + 1) → auxDef_13443 d n) :
    aux_sym_270 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (mvpolySumDef_19 c z) := by
  refine (mvpoly_card_mem_of_finset_lem_2 (M := K ^ (2 * n)) Finset.univ
    (fun p : Fin d × Fin (n + 1) => auxDef_6538 n z.2 p.1 * auxDef_6538 n z.1 p.2) c fun p _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (aux_le_lem_8160 hy.1 hy.2 (by have := p.1.2; omega))
      (aux_le_lem_8160 hx.1 hx.2 (by have := p.2.2; omega)) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  · have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ((abs_nonneg _).trans hx.1) _)

theorem aux_lem_5363 {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K) (hy : (z.2.den : ℝ) ≤ K) :
    aux_sym_270 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (mvpolySumDef_25 (d := d) (n := n) z) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx.1
  refine (mvpoly_card_mem_of_finset_lem_2 (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => (z.2.den : ℤ) ^ n * auxDef_6538 n z.1 q)
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : auxDef_13443 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) (aux_le_lem_8160 hx.1 hx.2 (by have := q.2; omega))
      (abs_nonneg _) (pow_nonneg hK _)
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK _)

theorem aux_lem_5126 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) :
    aux_sym_270 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (mvpolyDef_320 (d := d) (n := n) z) := by
  have hA := aux_lem_23162 hdn hx hy Sum.inl
  have hA' := aux_lem_23162 hdn hx hy fun p => Sum.inr (Sum.inl p)
  have hB := aux_lem_5363 (d := d) (n := n) hx hy.2
  have h2 : ∀ a : Fin 3, aux_sym_270 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (mvpolySumDef_19 Sum.inl z - auxDef_12636 a * mvpolySumDef_25 z) :=
    fun a => (hA.mono (by norm_num) le_rfl).aux_sym_60 ((aux_lem_12292 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [mvpolyDef_320, Fin.prod_univ_three, sq (mvpolySumDef_19 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).aux_sym_60 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

end AuxNs641

open AuxNs641 NumberFieldMvpolyNs14 in
theorem aux_sym_10753 : ∀ (G G' : ℕ → ℕ), aux_sym_5167.V.aux_sym_7037.Lift G G' → AuxNs3019.AuxNs3895.AuxNs5824 G →
    AuxNs3019.AuxNs3895.aux_sym_309.AuxNs641 G' := by
  intro G G' hG zero d n J T hdn aux_sym_5952 hT h_step_15124
  obtain ⟨E, hE, i, j, l, u₀, h_step_22970⟩ := aux_lem_9275 hdn h_step_15124
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_step_39017 : ∀ f ∈ mvpolyFinsetDef_20 T E i j l, AuxNs302 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((aux_lem_5126 hdn (exp_le_lem_36 (hT z hz).1) (exp_le_lem_36 (hT z hz).2)).mono (by nlinarith)
        (by nlinarith [one_le_pow₀ (n := 3) hR])).aux_decl_140 (exp_le_lem n aux_sym_5952)
    · exact ((aux_lem_18166 i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).aux_decl_140
        (exp_le_lem n aux_sym_5952)
  have hcard : Fintype.card (auxDef_13443 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, aux_sym_5389, h_step_46425, u, hF, hu, h_step_43670⟩ := zero _ _ (auxDef_13443 d n) _ hcard (by positivity) h_step_39017 ⟨u₀, h_step_22970⟩
  have h_step_49339 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.aux_le_lem_9459 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.aux_le_lem_4309 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.aux_sym_351 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.aux_sym_351 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.aux_sym_266 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.aux_sym_351 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.aux_sym_351 (g.aux_le_lem_6 hg) hc) (by norm_num)
  have h_step_48072 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_step_49339
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, aux_sym_5389, h_step_46425, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_49339), hF.2.trans h_step_48072⟩,
    of_finset_card_lem_10 _ hdn hE u hu ?_ fun s => (h_step_43670 s).trans h_step_48072⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end AuxNs3019.AuxNs3895.aux_sym_309
