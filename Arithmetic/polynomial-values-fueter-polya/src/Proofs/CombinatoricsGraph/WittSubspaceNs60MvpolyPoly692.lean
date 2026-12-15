module
public import Proofs.ArtinGalois.WittSubspaceNs60MatrixLinearEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs610SmallMatrixLinearStruct354

public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open NumberField Height Real Module Polynomial Arithmetic2.V.EffectiveForm Corollaries.CombinatoricsGraphNs610.CombinatoricsGraphSmallNs

namespace CombinatoricsGraphNs74

variable {d n : ℕ}

def mvpolyPolyDef_692 (n : ℕ) (q : ℚ) (i : ℕ) : ℤ := q.num ^ i * (q.den : ℤ) ^ (n - i)

def mvpolyPolySumDef_26 (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n) (z : ℚ × ℚ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (mvpolyPolyDef_692 n z.2 p.1 * mvpolyPolyDef_692 n z.1 p.2) * MvPolynomial.X (c p)

def mvpolyPolySumDef_42 (z : ℚ × ℚ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  ∑ q : Fin (n + 1), MvPolynomial.C ((z.2.den : ℤ) ^ n * mvpolyPolyDef_692 n z.1 q) *
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl q)))

def mvpolyPolyDef_1296 (a : Fin 3) : MvPolynomial (MatrixLinearStruct354 d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def mvpolyPolyProdDef_60 (z : ℚ × ℚ) : MvPolynomial (MatrixLinearStruct354 d n) ℤ :=
  mvpolyPolySumDef_26 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * mvpolyPolySumDef_42 z -
    ∏ a : Fin 3, (mvpolyPolySumDef_26 Sum.inl z - mvpolyPolyDef_1296 a * mvpolyPolySumDef_42 z)

def mvpolyPolyDef_1392 (T : Finset (ℚ × ℚ)) (E : Finset ℚ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (MatrixLinearStruct354 d n) ℤ) :=
  {f | (∃ z ∈ T, z.1 ∉ E ∧ f = mvpolyPolyProdDef_60 z) ∨ f = inverse i j l}

theorem combinatorics_graph_eq_lem_4934 {k : Type} [Field k] [CharZero k] (q : ℚ) {i : ℕ} (hi : i ≤ n) :
    (mvpolyPolyDef_692 n q i : k) = (q : k) ^ i * (q.den : k) ^ n := by
  have hden : (q.den : k) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hnum : (q.num : k) = (q : k) * q.den := by
    rw [Rat.cast_def]
    field_simp
  rw [mvpolyPolyDef_692]
  push_cast
  rw [hnum, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]

theorem exp_prime_abs_ne_zero_lem {k : Type} [Field k] [CharZero k] (z : ℚ × ℚ) : (z.2.den : k) ^ n * (z.1.den : k) ^ n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 z.2.den_ne_zero)) (pow_ne_zero _ (Nat.cast_ne_zero.2 z.1.den_ne_zero))

theorem mvpoly_poly_eq_lem_378 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : MatrixLinearStruct354 d n → k)
    (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolyPolySumDef_26 c z) =
      (z.2.den : k) ^ n * (z.1.den : k) ^ n * (artin_galois_exists_lem_20 fun p => u (c p)).evalEval (z.1 : k) (z.2 : k) := by
  rw [combinatorics_graph_prop_of_sum_lem_64, Finset.mul_sum]
  simp only [mvpolyPolySumDef_26, map_sum, map_mul, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [combinatorics_graph_eq_lem_4934 _ (by have := p.1.2; omega), combinatorics_graph_eq_lem_4934 _ (by have := p.2.2; omega)]
  ring

theorem mvpoly_poly_prop_lem_12 {k : Type} [Field k] [CharZero k] (u : MatrixLinearStruct354 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolyPolySumDef_42 (d := d) z) = (z.2.den : k) ^ n * (z.1.den : k) ^ n *
      (coeffSumDef_18 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) := by
  rw [combinatorics_graph_prop_of_sum_lem_32, Finset.mul_sum]
  simp only [mvpolyPolySumDef_42, map_sum, map_mul, map_pow, map_natCast, map_intCast, MvPolynomial.aeval_X, eq_intCast]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [combinatorics_graph_eq_lem_4934 _ (by have := q.2; omega)]
  ring

theorem mvpoly_poly_prod_eq_lem_30 {k : Type} [Field k] [CharZero k] (hdn : d ≤ n) (u : MatrixLinearStruct354 d n → k) (z : ℚ × ℚ) :
    MvPolynomial.aeval u (mvpolyPolyProdDef_60 z) = ((z.2.den : k) ^ n * (z.1.den : k) ^ n) ^ 3 *
      ((artin_galois_exists_lem_20 fun p => u (Sum.inr (Sum.inl p))).evalEval (z.1 : k) (z.2 : k) ^ 2 *
          (coeffSumDef_18 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k) -
        ∏ a : Fin 3, ((artin_galois_exists_lem_20 fun p => u (Sum.inl p)).evalEval (z.1 : k) (z.2 : k) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            (coeffSumDef_18 fun q => u (Sum.inr (Sum.inr (Sum.inl q)))).eval (z.1 : k))) := by
  simp only [mvpolyPolyProdDef_60, map_sub, map_mul, map_pow, map_prod, mvpoly_poly_eq_lem_378 hdn, mvpoly_poly_prop_lem_12, mvpolyPolyDef_1296,
    MvPolynomial.aeval_X]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  ring

theorem prod_eq_lem_296 {k : Type} [Field k] {x y y' : k} (hx : x ≠ 0) (e : Fin 3 → k) :
    y' ^ 2 * x - ∏ a : Fin 3, (y - e a * x) = x ^ 3 * ((y' / x) ^ 2 - ∏ a : Fin 3, (y / x - e a)) := by
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  field_simp

theorem combinatorics_graph_prop_of_card_lem_18 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (ℚ × ℚ)} {E : Finset ℚ}
    {i : Fin d} {j l : Fin (n + 1)} (hdn : d ≤ n) (hE : E.card ≤ n) (u : MatrixLinearStruct354 d n → k)
    (hu : MatrixLinearNs134 (mvpolyPolyDef_1392 T E i j l) u) (h_eq_hyp_2056 : S 0) (hS : ∀ s, S (u s)) : IsInjCardProdExistsPred S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [mvpoly_poly_eq_zero_lem_100] at hinv
  have mvpoly_poly_tot_deg_le_lem_206 : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨⟨hbl, hm⟩, ⟨matrix_linear_le_lem_662, h_ne_hyp_266⟩, h12⟩ := mvpoly_poly_tot_deg_le_lem_206
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : coeffSumDef_18 b ≠ 0 := fun h => hbl (by rw [← coeff_exists_lem_48 b l, h, coeff_zero])
  have h_eq_hyp_7502 : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → ArtinGaloisSpreadNs8 S d (2 * n) (artin_galois_exists_lem_20 c) (coeffSumDef_18 b) :=
    fun c hc => ⟨nat_deg_le_lem_190 hd c, fun i => (coeff_nat_deg_le_lem_42 c i).trans (by omega), hB,
      (coeff_nat_deg_le_lem_94 b).trans (by omega),
      fun i j => (coeff_exists_lem_74 c i j).elim (fun h => h ▸ h_eq_hyp_2056) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeff_exists_lem_32 b j).elim (fun h => h ▸ h_eq_hyp_2056) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℚ := (T.image fun z => z.1).filter fun x => (coeffSumDef_18 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (coeffSumDef_18 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℚ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Rat.cast_injective h
      _ ≤ (coeffSumDef_18 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (coeffSumDef_18 b).natDegree := card_roots' _
      _ ≤ n := coeff_nat_deg_le_lem_94 b
  refine ⟨artin_galois_exists_lem_20 a, artin_galois_exists_lem_20 a', coeffSumDef_18 b, e, E ∪ R, h_eq_hyp_7502 a fun p => hS _, h_eq_hyp_7502 a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [coeff_eq_lem_326 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeff_exists_lem_48]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy matrix_linear_le_lem_662
      | exact absurd hxy.symm matrix_linear_le_lem_662
      | exact absurd hxy h_ne_hyp_266
      | exact absurd hxy.symm h_ne_hyp_266
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz h_abs_hyp_52
    simp only [Finset.mem_union, not_or] at h_abs_hyp_52
    have hB0 : (coeffSumDef_18 b).eval (z.1 : k) ≠ 0 := fun h =>
      h_abs_hyp_52.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, h_abs_hyp_52.1, rfl⟩)
    rw [mvpoly_poly_prod_eq_lem_30 hdn, prod_eq_lem_296 hB0] at hr
    have hr' := (mul_eq_zero.1 ((mul_eq_zero.1 hr).resolve_left (pow_ne_zero _ (exp_prime_abs_ne_zero_lem z)))).resolve_left
      (pow_ne_zero _ hB0)
    exact sub_eq_zero.1 hr'

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 {k : Type} [Field k] [CharZero k] {S : k → Prop} {T : Finset (ℚ × ℚ)} (hdn : d ≤ n)
    (h : IsInjCardProdExistsPred S d n T) : ∃ E : Finset ℚ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : MatrixLinearStruct354 d n → k),
      MatrixLinearNs134 (mvpolyPolyDef_1392 T E i j l) u := by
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
  rintro f (⟨z, hz, h_abs_hyp_52, rfl⟩ | rfl)
  · rw [mvpoly_poly_prod_eq_lem_30 hdn]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [coeff_eq_of_nat_deg_lem_14 hA.1 hA.2.1, coeff_eq_of_nat_deg_lem_14 hA'.1 hA'.2.1, coeff_eq_of_nat_deg_lem_64 hA.2.2.2.1]
    obtain ⟨hB0, core_arithmetic_eq_lem_15176⟩ := hT z hz h_abs_hyp_52
    rw [prod_eq_lem_296 hB0, core_arithmetic_eq_lem_15176, sub_self, mul_zero, mul_zero]
  · rw [mvpoly_poly_eq_zero_lem_100]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have coeff_ne_zero_of_val_lem : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at coeff_ne_zero_of_val_lem
    rw [inv_mul_cancel₀ coeff_ne_zero_of_val_lem, sub_self]

theorem log_height_abs_le_lem_2 {q : ℚ} {J : ℝ} (h : logHeight₁ q ≤ J) : |(q.num : ℝ)| ≤ exp J ∧ (q.den : ℝ) ≤ exp J := by
  rw [Rat.logHeight₁_eq_log_max] at h
  have hpos : (0 : ℝ) < ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast lt_max_of_lt_right q.den_pos
  have hle := (Real.log_le_iff_le_exp hpos).1 h
  refine ⟨?_, (by exact_mod_cast le_max_right q.num.natAbs q.den : (q.den : ℝ) ≤ _).trans hle⟩
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact (by exact_mod_cast le_max_left q.num.natAbs q.den : (q.num.natAbs : ℝ) ≤ _).trans hle

theorem abs_le_lem_1864 {q : ℚ} {K : ℝ} (hnum : |(q.num : ℝ)| ≤ K) (hden : (q.den : ℝ) ≤ K) {i : ℕ}
    (hi : i ≤ n) : |((mvpolyPolyDef_692 n q i : ℤ) : ℝ)| ≤ K ^ n := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hnum
  rw [mvpolyPolyDef_692]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Nat.abs_cast]
  calc |(q.num : ℝ)| ^ i * (q.den : ℝ) ^ (n - i) ≤ K ^ i * K ^ (n - i) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hnum i) (pow_le_pow_left₀ (by positivity) hden _)
          (by positivity) (by positivity)
    _ = K ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem combinatorics_graph_prop_of_abs_lem_34 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) (c : Fin d × Fin (n + 1) → MatrixLinearStruct354 d n) :
    ConvexMeasurePermNs 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (mvpolyPolySumDef_26 c z) := by
  refine (mvpoly_poly_mem_of_abs_lem (M := K ^ (2 * n)) Finset.univ
    (fun p : Fin d × Fin (n + 1) => mvpolyPolyDef_692 n z.2 p.1 * mvpolyPolyDef_692 n z.1 p.2) c fun p _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, two_mul, pow_add]
    exact mul_le_mul (abs_le_lem_1864 hy.1 hy.2 (by have := p.1.2; omega))
      (abs_le_lem_1864 hx.1 hx.2 (by have := p.2.2; omega)) (abs_nonneg _)
      (pow_nonneg ((abs_nonneg _).trans hx.1) _)
  · have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      have : (d : ℝ) ≤ n := by exact_mod_cast hdn
      nlinarith
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg ((abs_nonneg _).trans hx.1) _)

theorem combinatorics_graph_prop_of_abs_lem_6 {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K) (hy : (z.2.den : ℝ) ≤ K) :
    ConvexMeasurePermNs 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (mvpolyPolySumDef_42 (d := d) (n := n) z) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx.1
  refine (mvpoly_poly_mem_of_abs_lem (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => (z.2.den : ℤ) ^ n * mvpolyPolyDef_692 n z.1 q)
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : MatrixLinearStruct354 d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_mul, abs_pow, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hy n) (abs_le_lem_1864 hx.1 hx.2 (by have := q.2; omega))
      (abs_nonneg _) (pow_nonneg hK _)
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK _)

theorem combinatorics_graph_prop_of_abs_lem_4 (hdn : d ≤ n) {K : ℝ} {z : ℚ × ℚ} (hx : |(z.1.num : ℝ)| ≤ K ∧ (z.1.den : ℝ) ≤ K)
    (hy : |(z.2.num : ℝ)| ≤ K ∧ (z.2.den : ℝ) ≤ K) :
    ConvexMeasurePermNs 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (mvpolyPolyProdDef_60 (d := d) (n := n) z) := by
  have hA := combinatorics_graph_prop_of_abs_lem_34 hdn hx hy Sum.inl
  have hA' := combinatorics_graph_prop_of_abs_lem_34 hdn hx hy fun p => Sum.inr (Sum.inl p)
  have hB := combinatorics_graph_prop_of_abs_lem_6 (d := d) (n := n) hx hy.2
  have h2 : ∀ a : Fin 3, ConvexMeasurePermNs 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (mvpolyPolySumDef_26 Sum.inl z - mvpolyPolyDef_1296 a * mvpolyPolySumDef_42 z) :=
    fun a => (hA.mono (by norm_num) le_rfl).core_arithmetic_prop_lem_12 ((mvpoly_poly_prop_lem_158 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [mvpolyPolyProdDef_60, Fin.prod_univ_three, sq (mvpolyPolySumDef_26 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).core_arithmetic_prop_lem_12 (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

end CombinatoricsGraphNs74

open CombinatoricsGraphNs74 CombinatoricsGraphSmallNs in
theorem convex_measure_prop_lem_1778 : ∀ (G G' : ℕ → ℕ), Arithmetic2.V.EffectiveForm.Lift G G' → Corollaries.CombinatoricsGraphNs610.CombinatoricsGraphNs908 G →
    Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60.CombinatoricsGraphNs74 G' := by
  intro G G' hG zero d n J T hdn matrix_eq_zero_lem_168 hT h_step_hyp_17138
  obtain ⟨E, hE, i, j, l, u₀, h_ne_zero_hyp_810⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_26 hdn h_step_hyp_17138
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have h_eq_hyp_6796 : ∀ f ∈ mvpolyPolyDef_1392 T E i j l, Sized2 (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((combinatorics_graph_prop_of_abs_lem_4 hdn (log_height_abs_le_lem_2 (hT z hz).1) (log_height_abs_le_lem_2 (hT z hz).2)).mono (by nlinarith)
        (by nlinarith [one_le_pow₀ (n := 3) hR])).expDef (log_exp_le_lem n matrix_eq_zero_lem_168)
    · exact ((mvpoly_poly_eq_lem_1452 i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).expDef
        (log_exp_le_lem n matrix_eq_zero_lem_168)
  have hcard : Fintype.card (MatrixLinearStruct354 d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, IsArtinGaloisExistsPred252, h_step_hyp_52440, u, hF, hu, h_eq_hyp_7622⟩ := zero _ _ (MatrixLinearStruct354 d n) _ hcard (by positivity) h_eq_hyp_6796 ⟨u₀, h_ne_zero_hyp_810⟩
  have h_step_hyp_55716 : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.artin_galois_le_lem_3310 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.core_arithmetic_le_lem_2840 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.tensor_liouville_le_lem_8 h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.tensor_liouville_le_lem_8 (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.log_le_lem_14 h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.tensor_liouville_le_lem_8 (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.tensor_liouville_le_lem_8 (g.abelian_heights_le_lem_2 hg) hc) (by norm_num)
  have h_step_hyp_54284 : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast h_step_hyp_55716
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, IsArtinGaloisExistsPred252, h_step_hyp_52440, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_step_hyp_55716), hF.2.trans h_step_hyp_54284⟩,
    combinatorics_graph_prop_of_card_lem_18 _ hdn hE u hu ?_ fun s => (h_eq_hyp_7622 s).trans h_step_hyp_54284⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
