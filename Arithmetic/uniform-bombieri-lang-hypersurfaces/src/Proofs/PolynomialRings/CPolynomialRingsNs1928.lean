import Proofs.ArtinGalois.CArtinGaloisNe
import Proofs.ArtinGalois.CArtinGaloisEq
set_option autoImplicit false

namespace ArtinGaloisNs2890.C
open PolynomialRingsNs MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : Place k Φ} {a b x y : Φ} {c d : k}

def PolynomialRingsNs1928 (v : Place k Φ) (a : Φ) (c : k) : Prop := v.ArtinGaloisNs3068 (a - algebraMap k Φ c) 1
theorem PolynomialRingsNs1928.suppSumProdDef (h : PolynomialRingsNs1928 v a c) : v.ArtinGaloisNs3068 a 0 := by simpa using (h.mono zero_le_one).add (v.artin_galois_eq_lem_1500 c)
theorem polynomial_rings_iff_lem_382 (v : Place k Φ) (c : k) : PolynomialRingsNs1928 v (algebraMap k Φ c) c := by simp [PolynomialRingsNs1928]
theorem polynomial_rings_iff_lem_318 : PolynomialRingsNs1928 v a 0 ↔ v.ArtinGaloisNs3068 a 1 := by simp [PolynomialRingsNs1928]
theorem PolynomialRingsNs1928.add (h : PolynomialRingsNs1928 v a c) (h' : PolynomialRingsNs1928 v b d) : PolynomialRingsNs1928 v (a + b) (c + d) := by
  simpa only [PolynomialRingsNs1928, map_add, add_sub_add_comm] using Place.ArtinGaloisNs3068.add h h'
theorem PolynomialRingsNs1928.core_arithmetic_prop_lem_12 (h : PolynomialRingsNs1928 v a c) (h' : PolynomialRingsNs1928 v b d) : PolynomialRingsNs1928 v (a - b) (c - d) := by
  simpa only [PolynomialRingsNs1928, map_sub, sub_sub_sub_comm a b] using Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_12 h h'
theorem PolynomialRingsNs1928.mul (h : PolynomialRingsNs1928 v a c) (h' : PolynomialRingsNs1928 v b d) : PolynomialRingsNs1928 v (a * b) (c * d) := by
  have h1 := Place.ArtinGaloisNs3068.add (Place.ArtinGaloisNs3068.mul h h'.suppSumProdDef) ((v.artin_galois_eq_lem_1500 c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem PolynomialRingsNs1928.pow (h : PolynomialRingsNs1928 v a c) (n : ℕ) : PolynomialRingsNs1928 v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [PolynomialRingsNs1928]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem PolynomialRingsNs1928.eq (h : PolynomialRingsNs1928 v a c) (h' : PolynomialRingsNs1928 v a d) : c = d := by
  have h1 := Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_12 h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.artin_galois_iff_lem_154, sub_eq_zero] at h1
theorem PolynomialRingsNs1928.tensor_liouville_prop_lem_2 (h : PolynomialRingsNs1928 v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.nat_deg_exists_lem a = 0 := by
  have h1 : ¬ v.ArtinGaloisNs3068 a 1 := fun e => c0 (h.eq (polynomial_rings_iff_lem_318.2 e))
  have h2 := (artin_galois_iff_lem_36 v le_rfl).1 h.suppSumProdDef
  rw [v.artin_galois_iff_lem_442, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem polynomial_rings_ne_zero_lem_344 (a0 : a ≠ 0) (h : v.ArtinGaloisNs3068 b (v.nat_deg_exists_lem a + 1)) : a + b ≠ 0 ∧ v.nat_deg_exists_lem (a + b) = v.nat_deg_exists_lem a := by
  have h1 : ¬ v.ArtinGaloisNs3068 (a + b) (v.nat_deg_exists_lem a + 1) := fun e => by simpa [v.artin_galois_iff_lem_16 a0] using e.core_arithmetic_prop_lem_12 h
  have h2 := (v.artin_galois_iff_lem_220 a).add (h.mono (by omega))
  rw [v.artin_galois_iff_lem_442, not_or] at h1
  rw [v.artin_galois_iff_lem_16 h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem polynomial_rings_prop_of_mvpoly_poly_lem_702 {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.ArtinGaloisNs3068 (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.ArtinGaloisNs3068 (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.artin_galois_eq_lem_1500 (p i)))
    have h2 := (v.artin_galois_eq_lem_1500 (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem deriv_sum_eq_of_mvpoly_poly_lem_106 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [MatrixLinearNs232 k Φ]
theorem polynomial_rings_exists_lem_64 (S : Finset (Place k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : Place k Φ) (core_arithmetic_eq_lem_15176 : v.ArtinGaloisNs3068 t 0) => v.abelian_heights_prop_of_mvpoly_poly_lem_34 core_arithmetic_eq_lem_15176
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := sum_iff_lem_92 (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, core_arithmetic_eq_lem_15176, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [PolynomialRingsNs1680.tot_deg_le_of_mvpoly_poly_lem_258]; exact_mod_cast (matrix_linear_lt_lem_2 ht).ne'))
  have e : PolynomialRingsNs1928 v t c := v.artin_galois_iff_lem_442.2 (.inr ((t1 v).1 core_arithmetic_eq_lem_15176))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, PolynomialRingsNs1928.eq (hr v e.suppSumProdDef) e⟩)⟩

theorem polynomial_rings_le_lem_1738 (P : ArtinGaloisNs1088 k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ polynomial_rings_prop_of_mvpoly_poly_lem_412 k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.polynomial_rings_exists_lem_450
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using prop_fld_68.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := PolynomialRingsNs1680.polynomial_rings_ne_zero_lem_522 hi
  have H0 := (P.polynomial_rings_iff_lem_186 P.prime_eq_lem_116.2).2 dvd_rfl
  have hg := fun l => P.prime_eq_lem_116.2.pderiv (i := l)
  have r1 := deriv_sum_eq_of_mvpoly_poly_lem_106 D P.y P.H
  have r2 := congrArg (aeval P.y) P.prime_eq_lem_116.2.sum_X_mul_pderiv
  rw [H0, map_zero, prop_fld_68, Finset.sum_insert mvpolyPolyDef_950, Finset.sum_pair core_arithmetic_eq_lem_9840, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have matrixLinearDef_936 : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := deriv_exists_of_mvpoly_poly_lem P.prime_eq_lem_242 P.prime_eq_lem_242.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [prop_fld_68, Finset.sum_insert mvpolyPolyDef_950, Finset.sum_pair core_arithmetic_eq_lem_9840] at r2
    refine hl ((P.polynomial_rings_iff_lem_186 (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ : ∃ μ : Place k P.Φ → ℤ, (∀ v : Place k P.Φ, v.PolynomialRingsNs2168 P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : Place k P.Φ, v.ArtinGaloisNs3068 (D (P.y j)) (-μ v) :=
    ⟨fun v => v.nat_deg_exists_lem (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.artinGaloisDef_1198 P.y,
      fun v => (Place.polynomial_rings_iff_lem_258 (hg j)).2 ((v.artin_galois_iff_lem_220 _).mono (by linarith)),
      fun v => by linarith [(v.artin_galois_iff_lem_16 matrixLinearDef_936).1 ((Place.polynomial_rings_iff_lem_258 (hg j)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 _ _))],
      fun v => ((Place.polynomial_rings_iff_lem_130 matrixLinearDef_936).1 (r1 ▸ ((Place.polynomial_rings_iff_lem_258 (hg i)).1 (v.polynomial_rings_le_of_mvpoly_poly_lem_182 _ _)).mvpoly_poly_eq_lem_14)).mono (by linarith)⟩
  have mvpoly_poly_det_exists_lem_2 : ∀ (v : Place k P.Φ) l (c : k), v.ArtinGaloisNs3068 (D (P.y l)) (-μ v) → v.nat_deg_exists_lem (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.nat_deg_exists_lem (P.y l - algebraMap k _ c) - μ v ≤ v.artin_galois_ne_zero_lem_402 D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.polynomial_rings_ne_zero_lem_440 d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.artin_galois_iff_lem_16 s] at a
    omega
  have val_fld_1812 : ∀ v : Place k P.Φ, v.ArtinGaloisNs3068 (D (P.y i)) (-μ v) := fun v => d1 ▸ v.matrix_linear_eq_lem_7612.mono (neg_nonpos.2 (log_sum_prod_exists_lem v))
  have nu : ∀ v : Place k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.artin_galois_ne_zero_lem_402 D ∧
      ∀ (A : MatrixLinearNs2040 k 2) r, A.IsHomogeneous r → v.PolynomialRingsNs2168 P.y A 1 → v.PolynomialRingsNs2168 P.y A n := fun v => by
    by_cases e : ∀ l, v.ArtinGaloisNs3068 (P.y l) 0
    · choose p hp using fun l => v.abelian_heights_prop_of_mvpoly_poly_lem_34 (e l)
      have z : v.artinGaloisDef_1198 P.y = 0 := Place.polynomial_rings_eq_lem_3142 (i := P.b) e (by simp [P.one, Place.artin_galois_iff_lem_442])
      have sumDef_200 : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        matrix_linear_ne_lem_2.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, convexMeasureDef_642, l1⟩ := v.artin_galois_exists_lem_832 sumDef_200
      have sqrtNormIntegralDef := (v.artin_galois_iff_lem_16 convexMeasureDef_642).1 (hp l)
      refine ⟨_, mvpoly_poly_det_exists_lem_2 v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.matrix_linear_eq_lem_12404 _, val_fld_1812 v, abelian_heights_eq_lem_2914 v]
      rw [Place.polynomial_rings_iff_lem_258 hA, z, mul_zero, zero_add] at s ⊢
      have := polynomial_rings_prop_of_mvpoly_poly_lem_702 (by omega) (fun s => l1 ▸ v.artin_galois_eq_lem_4280 (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [PolynomialRingsNs1928.eq (polynomial_rings_prop_of_mvpoly_poly_lem_702 zero_le_one hp A) (polynomial_rings_iff_lem_318.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := mvpoly_poly_det_exists_lem_2 v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.matrix_linear_eq_lem_12404 _, val_fld_1812 v, abelian_heights_eq_lem_2914 v])
      rw [artin_galois_iff_lem_36 v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 polynomial_rings_not_lem_24 using nu
  rw [polynomial_rings_eq_of_sum_lem_6 d0, finsum_eq_sum_of_support_subset _ (s := (abs_ne_zero_lem_58 D).toFinset) fun v core_arithmetic_eq_lem_15176 => by simpa using core_arithmetic_eq_lem_15176]
  generalize (abs_ne_zero_lem_58 D).toFinset = S
  obtain ⟨O, hO⟩ := polynomial_rings_exists_lem_64 S
  have e0 := P.polynomial_rings_lt_lem_40
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v core_arithmetic_eq_lem_15176 => ne_of_mem_of_not_mem core_arithmetic_eq_lem_15176 hO
  obtain ⟨A, a1, a2, a3⟩ := matrix_det_eq_lem_252 P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => if_neg (ne v core_arithmetic_eq_lem_15176), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := sum_le_lem_1552 a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v core_arithmetic_eq_lem_15176 => by
    have := a3 v core_arithmetic_eq_lem_15176
    split_ifs at this ⊢
    exacts [this, polynomial_rings_not_lem_24 v A _ a1 this]
  have h2 := sum_le_lem_1552 (hg j) matrixLinearDef_936 S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => if_neg (ne v core_arithmetic_eq_lem_15176), ← P.polynomial_rings_iff_lem_178] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.polynomial_rings_iff_lem_178] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem ArtinGaloisNs1444 (hx : ArtinGaloisNs144 O x) (h2 : O.nat_deg_exists_lem x = -2) (hy : MatrixLinearNs2330 O y) (h3 : O.nat_deg_exists_lem y = -3) : ∃ (y : Φ) (p q r : k), MatrixLinearNs2330 O y ∧
    O.nat_deg_exists_lem y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have sumDef_200 : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨polynomial_rings_prop_lem_1164, core_arithmetic_eq_lem_18972⟩ := zmodZmodDef (O := O) (a := x ^ 3) (pow_ne_zero 2 sumDef_200) ((O.artin_galois_iff_lem_220 _).mono (by simp [h2, h3]))
  have c0 : polynomial_rings_prop_lem_1164 ≠ 0 := fun e => by simp [e, O.artin_galois_iff_lem_16 (pow_ne_zero 3 x0), h2, h3] at core_arithmetic_eq_lem_18972
  obtain ⟨combinatoricsGraphDef_290, matrix_linear_eq_lem_8308⟩ := zmodZmodDef (mul_ne_zero x0 sumDef_200) (core_arithmetic_eq_lem_18972.mono (by simp [O.artin_galois_ne_zero_lem_4 x0 sumDef_200, h2, h3]))
  obtain ⟨combinatoricsGraphDef_634, matrix_linear_eq_lem_662⟩ := zmodZmodDef (pow_ne_zero 2 x0) (matrix_linear_eq_lem_8308.mono (by simp [O.artin_galois_ne_zero_lem_4 x0 sumDef_200, h2, h3]))
  obtain ⟨matrix_linear_eq_lem_12938, matrix_linear_eq_lem_9940⟩ := zmodZmodDef sumDef_200 (matrix_linear_eq_lem_662.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.matrix_linear_prop_of_mvpoly_poly_lem_16 (fun v core_arithmetic_eq_lem_15176 => ((((hx.reg.pow 3 v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 ((hy.pow 2 v core_arithmetic_eq_lem_15176).smul polynomial_rings_prop_lem_1164)).core_arithmetic_prop_lem_12
    ((hx.reg.mul hy v core_arithmetic_eq_lem_15176).smul combinatoricsGraphDef_290)).core_arithmetic_prop_lem_12 ((hx.reg.pow 2 v core_arithmetic_eq_lem_15176).smul combinatoricsGraphDef_634)).core_arithmetic_prop_lem_12 ((hy v core_arithmetic_eq_lem_15176).smul matrix_linear_eq_lem_12938))
    ((artin_galois_iff_lem_36 O hx.neg.le).1 (matrix_linear_eq_lem_9940.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq polynomial_rings_prop_lem_1164 two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨combinatoricsGraphDef_290, rfl⟩ : ∃ t, combinatoricsGraphDef_290 = 2 * s * t := ⟨combinatoricsGraphDef_290 / (2 * s), by field_simp⟩
  obtain ⟨matrix_linear_eq_lem_12938, rfl⟩ : ∃ t, matrix_linear_eq_lem_12938 = 2 * s * t := ⟨matrix_linear_eq_lem_12938 / (2 * s), by field_simp⟩
  have s1 : O.nat_deg_exists_lem (s • y) = -3 := by rw [Algebra.smul_def, O.artin_galois_ne_zero_lem_4 ((map_ne_zero _).2 s0) sumDef_200, O.artin_galois_ne_zero_lem_566, h3, zero_add]
  refine ⟨s • y + (combinatoricsGraphDef_290 • x + algebraMap k Φ matrix_linear_eq_lem_12938), combinatoricsGraphDef_290 ^ 2 - combinatoricsGraphDef_634, 2 * combinatoricsGraphDef_290 * matrix_linear_eq_lem_12938 - α, matrix_linear_eq_lem_12938 ^ 2 - β,
    fun v core_arithmetic_eq_lem_15176 => ((hy v core_arithmetic_eq_lem_15176).smul s).add (hx.reg.mvpolyPolyIdealDef_66 _ _ v core_arithmetic_eq_lem_15176), (polynomial_rings_ne_zero_lem_344 (smul_ne_zero s0 sumDef_200)
      ((((O.artin_galois_iff_lem_220 x).mono (by omega)).smul combinatoricsGraphDef_290).add ((O.artin_galois_eq_lem_1500 matrix_linear_eq_lem_12938).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [MatrixLinearNs232 k E]
theorem polynomial_rings_eq_lem_6230 (φ : E →ₐ[k] Φ) {P Q : Place k Φ} {h : Φ} {z : E} (hh : ArtinGaloisNs144 P h) (hz : ArtinGaloisNs144 (tensor_liouville_le_lem_2 φ P) z)
    (le : (tensor_liouville_le_lem_2 φ P).nat_deg_exists_lem z ≤ P.nat_deg_exists_lem h) (e : tensor_liouville_le_lem_2 φ O = tensor_liouville_le_lem_2 φ P) (h1 : O.ArtinGaloisNs3068 h 1) (h2 : Q.ArtinGaloisNs3068 h 1) : tensor_liouville_le_lem_2 φ Q = tensor_liouville_le_lem_2 φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, core_arithmetic_eq_of_prime_lem_4⟩ := (matrix_linear_eq_lem_192 φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : Place k Φ) (γ : ℕ → k), v.ArtinGaloisNs3068 h 1 →
      PolynomialRingsNs1928 v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [PolynomialRingsNs1928, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun i _ => ((v.artin_galois_eq_lem_1500 _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := fun (v : Place k Φ) (s : v.ArtinGaloisNs3068 h 1) =>
    r ▸ (polynomial_rings_iff_lem_318.2 (v.matrix_linear_eq_lem_12404 1)).core_arithmetic_prop_lem_12 (((polynomial_rings_iff_lem_318.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (m := 0) (n := 0) (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 O h1).suppSumProdDef fun t => n ((ev O α h1).eq (polynomial_rings_iff_lem_318.2 t))
    rw [artin_galois_iff_lem_436, e, artin_galois_iff_lem_36 _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 Q h2).eq (polynomial_rings_iff_lem_318.2 ((polynomial_rings_iff_lem_318.1 (a0 ▸ ev Q α h2)).mul ((artin_galois_iff_lem_436 φ Q z).2 (hz.reg _ n))))
  exact core_arithmetic_eq_of_prime_lem_4 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem convex_measure_eventually_lem_2 (norm_sum_eq_lem_28 : ∀ (O : Place k Φ) a, MatrixLinearNs2330 O a → O.nat_deg_exists_lem a ≠ -1) (hx : ArtinGaloisNs144 O x) (h2 : O.nat_deg_exists_lem x = -2) (hy : MatrixLinearNs2330 O y)
    (h3 : O.nat_deg_exists_lem y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : Place k Φ}
    (ha : PolynomialRingsNs1928 P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : Place k Φ) (a' : k), ArtinGaloisNs144 P h ∧
      P.nat_deg_exists_lem h = -2 ∧ O.ArtinGaloisNs3068 h 1 ∧ Q.ArtinGaloisNs3068 h 1 ∧ PolynomialRingsNs1928 Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have sumDef_200 : y ≠ 0 := fun e => by simp [e] at h3
  have h_ne_hyp_174 : P ≠ O := fun s => ((artin_galois_iff_lem_36 O le_rfl).1 (s ▸ ha.suppSumProdDef)).not_gt hx.neg
  obtain ⟨b, hb : PolynomialRingsNs1928 P y b⟩ := P.abelian_heights_prop_of_mvpoly_poly_lem_34 (hy P h_ne_hyp_174)
  have mvpoly_poly_eq_lem_1986 := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((polynomial_rings_iff_lem_382 P p).mul (ha.pow 2))).add ((polynomial_rings_iff_lem_382 P q).mul ha)).add (polynomial_rings_iff_lem_382 P r))
  have matrix_linear_eq_lem_4104 : b ≠ 0 := fun s => c0 (by rw [← mvpoly_poly_eq_lem_1986, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero matrix_linear_eq_lem_4104)⟩
  have WittSubspaceNs1172 := congrArg (algebraMap k Φ) mvpoly_poly_eq_lem_1986
  have SchemesCurvesNs650 := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at WittSubspaceNs1172 SchemesCurvesNs650
  obtain ⟨PolynomialRingsNs1846, PolynomialRingsNs1210, MatrixLinearNs766⟩ := hx.core_arithmetic_prop_lem_12 a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : MatrixLinearNs2330 O t := fun v core_arithmetic_eq_lem_15176 => ht ▸ (v.artin_galois_eq_lem_1500 b).add ((v.artin_galois_eq_lem_1500 l).mul (PolynomialRingsNs1846.reg v core_arithmetic_eq_lem_15176))
  have t2 : O.ArtinGaloisNs3068 t (O.nat_deg_exists_lem y + 1) :=
    ht ▸ ((O.artin_galois_eq_lem_1500 b).mono (by omega)).add (((O.artin_galois_eq_lem_1500 l).mul (O.artin_galois_iff_lem_220 _)).mono (by omega))
  have matrix_linear_le_lem_2088 : ∀ v, PolynomialRingsNs1928 v x a → PolynomialRingsNs1928 v t b := fun v s => by
    simpa [ht] using (polynomial_rings_iff_lem_382 v b).add ((polynomial_rings_iff_lem_382 v l).mul (s.core_arithmetic_prop_lem_12 (polynomial_rings_iff_lem_382 v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 MatrixLinearNs766), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - WittSubspaceNs1172 - (x - algebraMap k Φ a) * SchemesCurvesNs650
  obtain ⟨u0, u1⟩ := polynomial_rings_ne_zero_lem_344 sumDef_200 t2
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260⟩ := polynomial_rings_ne_zero_lem_344 sumDef_200 t2.mvpoly_poly_eq_lem_14
  rw [← sub_eq_add_neg] at polynomial_rings_lt_lem_158 abelianHeightsDef_260
  have h_step_hyp_15438 := fun v : Place k Φ => v.sum_prod_ne_zero_lem_10 u0 (pow_ne_zero 2 MatrixLinearNs766)
  simp only [Place.artin_galois_eq_lem_18, Nat.cast_ofNat] at h_step_hyp_15438
  have h0 := div_ne_zero u0 (pow_ne_zero 2 MatrixLinearNs766)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id h_step_hyp_15438 h0
  have sum_mem_lem_736 : ∀ v, v ≠ O → 0 ≤ v.nat_deg_exists_lem (y - t) + v.nat_deg_exists_lem h := fun v core_arithmetic_eq_lem_15176 => by
    rw [← v.artin_galois_ne_zero_lem_4 polynomial_rings_lt_lem_158 h0, id]
    exact (artin_galois_iff_lem_36 v le_rfl).1 ((hx.core_arithmetic_prop_lem_12 _).1.reg v core_arithmetic_eq_lem_15176)
  have matrix_linear_le_lem_2040 := fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).1 ((hy v core_arithmetic_eq_lem_15176).core_arithmetic_prop_lem_12 (t1 v core_arithmetic_eq_lem_15176))
  have polynomial_rings_le_lem_1078 := fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).1 ((hy v core_arithmetic_eq_lem_15176).add (t1 v core_arithmetic_eq_lem_15176))
  have h_step_hyp_18344 := ((hb.add (matrix_linear_le_lem_2088 P ha)).tensor_liouville_prop_lem_2 (add_self_eq_zero.not.2 matrix_linear_eq_lem_4104)).2
  obtain ⟨R, IsAbsSumExistsPred4, hR⟩ : ∃ R, R ≠ O ∧ R.nat_deg_exists_lem (y - t) < R.nat_deg_exists_lem (x - algebraMap k Φ a) := by_contra fun n =>
    norm_sum_eq_lem_28 O ((y - t) / (x - algebraMap k Φ a)) (fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).2 (by
      rw [v.sum_prod_ne_zero_lem_10 polynomial_rings_lt_lem_158 MatrixLinearNs766, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, core_arithmetic_eq_lem_15176, s⟩)) (by rw [O.sum_prod_ne_zero_lem_10 polynomial_rings_lt_lem_158 MatrixLinearNs766]; omega)
  have ArtinGaloisNs1956 := matrix_linear_le_lem_2040 R IsAbsSumExistsPred4
  have PolynomialRingsNs244 := (P.artin_galois_iff_lem_16 MatrixLinearNs766).1 ha
  have IsMatrixLinearExistsPred598 : P ≠ R := fun s => by
    have := sum_mem_lem_736 P h_ne_hyp_174
    rw [h_step_hyp_15438, h_step_hyp_18344, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := sum_iff_lem_92 (k := k) (x - algebraMap k Φ a)
  rw [PolynomialRingsNs1846.reg.convex_measure_eq_lem_3452, PolynomialRingsNs1210, h2] at s2
  have witt_subspace_eq_lem_2272 : ∀ U ⊆ T, ∑ v ∈ U, v.nat_deg_exists_lem (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v core_arithmetic_eq_lem_15176 _ => ((s1 v).1 core_arithmetic_eq_lem_15176).le).trans s2.le
  have witt_subspace_eq_lem_3180 : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 PolynomialRingsNs244) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have witt_subspace_le_lem_560 := witt_subspace_eq_lem_2272 _ witt_subspace_eq_lem_3180
  rw [Finset.sum_pair IsMatrixLinearExistsPred598] at witt_subspace_le_lem_560
  have hP : P.nat_deg_exists_lem h = -2 := by rw [h_step_hyp_15438]; omega
  have hO : O.nat_deg_exists_lem h = 1 := by rw [h_step_hyp_15438]; omega
  have polynomial_rings_eq_lem_3886 : MatrixLinearNs2330 P h := fun v core_arithmetic_eq_lem_15176 => (artin_galois_iff_lem_36 v le_rfl).2 (by
    by_cases wittSubspaceDef_448 : v = O
    · rw [wittSubspaceDef_448]; omega
    by_cases coreArithmeticDef_2690 : v = R
    · have := sum_mem_lem_736 R IsAbsSumExistsPred4
      rw [coreArithmeticDef_2690]; omega
    have a1 := polynomial_rings_le_lem_1078 v wittSubspaceDef_448
    by_cases h_mem_hyp_2272 : v ∈ T
    · have a2 := witt_subspace_eq_lem_2272 _ (Finset.insert_subset h_mem_hyp_2272 witt_subspace_eq_lem_3180)
      rw [Finset.sum_insert (by simp [core_arithmetic_eq_lem_15176, coreArithmeticDef_2690]), Finset.sum_pair IsMatrixLinearExistsPred598] at a2
      rw [s1] at h_mem_hyp_2272
      omega
    · rw [s1] at h_mem_hyp_2272
      rw [h_step_hyp_15438]; omega)
  obtain ⟨U, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := sum_iff_lem_92 (k := k) h
  rw [polynomial_rings_eq_lem_3886.convex_measure_eq_lem_3452, hP, ← Finset.add_sum_erase _ _ ((core_arithmetic_eq_lem_20322 O).2 (by omega)), hO] at wittMvpolyPolyDef_84
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.nat_deg_exists_lem h) (by omega)
  obtain ⟨h_le_hyp_14432, hQ⟩ := Finset.mem_erase.1 hQ
  have witt_subspace_eq_lem_336 : Q.ArtinGaloisNs3068 h 1 := (Q.artin_galois_iff_lem_16 h0).2 ((core_arithmetic_eq_lem_20322 Q).1 hQ)
  exact ⟨h, Q, _, ⟨polynomial_rings_eq_lem_3886, by omega, fun a s s' => by have := norm_sum_eq_lem_28 P a s; omega⟩, hP, (O.artin_galois_iff_lem_16 h0).2 hO.ge, witt_subspace_eq_lem_336,
    show Q.ArtinGaloisNs3068 _ 1 from id ▸ ((hy Q h_le_hyp_14432).core_arithmetic_prop_lem_12 (t1 Q h_le_hyp_14432)).mul witt_subspace_eq_lem_336, by rw [← mvpoly_poly_eq_lem_1986, ← hl]; ring⟩

end
end ArtinGaloisNs2890.C
