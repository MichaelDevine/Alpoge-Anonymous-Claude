import Proofs.WittSubspace.FixedDegreeDefsIndexPart2

noncomputable section

namespace Arithmetic2.FixedDegree

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def mvpolyPolyIdealDef_86 (n : ℕ) : Ideal (MvPolynomial ι A) where
  carrier := {p | ∀ a ∈ p.support, n ≤ a.degree}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq a ha
    classical
    rcases Finset.mem_union.1 (support_add ha) with h | h
    exacts [hp a h, hq a h]
  smul_mem' := by
    intro r p hp a ha
    classical
    obtain ⟨b, -, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul r p ha)
    rw [map_add]
    exact (hp d hd).trans (Nat.le_add_left _ _)

private theorem mvpoly_poly_ideal_le_lem_12 (p : MvPolynomial ι A) : p ∈ mvpolyPolyIdealDef_86 0 :=
  fun _ _ => Nat.zero_le _

private theorem mvpoly_poly_ideal_le_lem_16 {m n : ℕ} (h : m ≤ n) :
    (mvpolyPolyIdealDef_86 n : Ideal (MvPolynomial ι A)) ≤ mvpolyPolyIdealDef_86 m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_202 {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ mvpolyPolyIdealDef_86 m)
    (hq : q ∈ mvpolyPolyIdealDef_86 n) : p * q ∈ mvpolyPolyIdealDef_86 (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem mvpoly_poly_supp_eq_zero_lem_2 (j : ι) : (X j : MvPolynomial ι A) ∈ mvpolyPolyIdealDef_86 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeff_eq_zero_of_mvpoly_poly_lem_56 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ mvpolyPolyIdealDef_86 n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_2 {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ mvpolyPolyIdealDef_86 β) (hx' : x' ∈ mvpolyPolyIdealDef_86 α) (hx : x - x' ∈ mvpolyPolyIdealDef_86 (n + α - 1))
    (hy' : y - y' ∈ mvpolyPolyIdealDef_86 (n + β - 1)) : x * y - x' * y' ∈ mvpolyPolyIdealDef_86 (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (mvpoly_poly_ideal_le_lem_16 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_202 hx hy))
    (mvpoly_poly_ideal_le_lem_16 ?_ (polynomial_rings_mem_of_mvpoly_poly_lem_202 hx' hy')) <;> omega

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_184 {x : MvPolynomial ι A} (hx : x ∈ mvpolyPolyIdealDef_86 1) (e : ℕ) :
    x ^ e ∈ mvpolyPolyIdealDef_86 e := by
  induction e with
  | zero => exact mvpoly_poly_ideal_le_lem_12 _
  | succ e ih => rw [pow_succ]; exact polynomial_rings_mem_of_mvpoly_poly_lem_202 ih hx

private theorem matrix_linear_mem_of_mvpoly_poly_lem_128 {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ mvpolyPolyIdealDef_86 1)
    (hy : y ∈ mvpolyPolyIdealDef_86 1) (hxy : x - y ∈ mvpolyPolyIdealDef_86 n) (e : ℕ) :
    x ^ e - y ^ e ∈ mvpolyPolyIdealDef_86 (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact polynomial_rings_mem_of_mvpoly_poly_lem_2 (α := e) (β := 1) hx (polynomial_rings_mem_of_mvpoly_poly_lem_184 hy e) ih (by simpa using hxy)

private theorem sum_prod_mem_of_mvpoly_poly_lem_2 {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ mvpolyPolyIdealDef_86 1)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ mvpolyPolyIdealDef_86 1) (huv : ∀ i, u i - v i ∈ mvpolyPolyIdealDef_86 n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ mvpolyPolyIdealDef_86 (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ mvpolyPolyIdealDef_86 (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using mvpoly_poly_ideal_le_lem_12 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨polynomial_rings_mem_of_mvpoly_poly_lem_202 (polynomial_rings_mem_of_mvpoly_poly_lem_184 (hu i) _) ih.1,
      polynomial_rings_mem_of_mvpoly_poly_lem_2 ih.1 (polynomial_rings_mem_of_mvpoly_poly_lem_184 (core_arithmetic_eq_lem_15176 i) _) (matrix_linear_mem_of_mvpoly_poly_lem_128 (hu i) (core_arithmetic_eq_lem_15176 i) (huv i) _)
        ih.2⟩

private theorem supp_coeff_mem_of_mvpoly_poly_lem_96 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_76 {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ mvpolyPolyIdealDef_86 1)
    {p : MvPolynomial ι A} (hp : p ∈ mvpolyPolyIdealDef_86 k) : aeval u p ∈ mvpolyPolyIdealDef_86 k := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_96]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (sum_prod_mem_of_mvpoly_poly_lem_2 (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact mvpoly_poly_ideal_le_lem_16 (hp a ha) this

private theorem matrix_linear_mem_of_ideal_lem_70 {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ mvpolyPolyIdealDef_86 1) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ mvpolyPolyIdealDef_86 1) (huv : ∀ i, u i - v i ∈ mvpolyPolyIdealDef_86 n)
    {p : MvPolynomial ι A} (hp : p ∈ mvpolyPolyIdealDef_86 k) :
    aeval u p - aeval v p ∈ mvpolyPolyIdealDef_86 (n + k - 1) := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_96, supp_coeff_mem_of_mvpoly_poly_lem_96, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (mvpoly_poly_ideal_le_lem_16 ?_ (sum_prod_mem_of_mvpoly_poly_lem_2 hu core_arithmetic_eq_lem_15176 huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1288 (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def mvpolyPolyMvpolyDef_290 (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_222 (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    mvpolyPolyMvpolyDef_290 M (mvpolyPolyMvpolyDef_290 N y) i = mvpolyPolyMvpolyDef_290 (M * N) y i := by
  simp only [mvpolyPolyMvpolyDef_290, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1340 [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    mvpolyPolyMvpolyDef_290 1 y i = y i := by
  simp [mvpolyPolyMvpolyDef_290, Matrix.one_apply]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1178 (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    mvpolyPolyMvpolyDef_290 M y i - mvpolyPolyMvpolyDef_290 M z i = mvpolyPolyMvpolyDef_290 M (fun j => y j - z j) i := by
  simp [mvpolyPolyMvpolyDef_290, mul_sub, Finset.sum_sub_distrib]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_44 {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : mvpolyPolyMvpolyDef_290 M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_56 (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (mvpolyPolyMvpolyDef_290 M X i) = mvpolyPolyMvpolyDef_290 M g i := by
  simp [mvpolyPolyMvpolyDef_290, algebraMap_eq]

private theorem coeff_eq_of_matrix_lem_4 (M : Matrix ι ι A) (i j : ι) :
    (mvpolyPolyMvpolyDef_290 M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [mvpolyPolyMvpolyDef_290, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem coeff_eq_zero_of_matrix_deg_lem (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (mvpolyPolyMvpolyDef_290 M X i).coeff a = 0 := by
  classical
  simp only [mvpolyPolyMvpolyDef_290, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def mvpolyPolyMatrixDef_14 (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def mvpolyPolyMvpolyDef_336 (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - mvpolyPolyMvpolyDef_290 (mvpolyPolyMatrixDef_14 h) X i

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1154 (h : ι → MvPolynomial ι A) (i : ι) :
    h i = mvpolyPolyMvpolyDef_290 (mvpolyPolyMatrixDef_14 h) X i + mvpolyPolyMvpolyDef_336 h i := by
  simp [mvpolyPolyMvpolyDef_336]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_160 {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    mvpolyPolyMvpolyDef_336 h i ∈ mvpolyPolyIdealDef_86 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [mvpolyPolyMvpolyDef_336, coeff_sub, h0, coeff_eq_zero_of_matrix_deg_lem _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [mvpolyPolyMvpolyDef_336, coeff_sub, coeff_eq_of_matrix_lem_4, mvpolyPolyMatrixDef_14, Matrix.of_apply, sub_self]

end Matrix

private def PolynomialRingsMatrixNs (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ mvpolyPolyIdealDef_86 k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem polynomial_rings_le_lem_634 {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have matrix_linear_eq_lem_9940 : 3 * c * d = 3 * (c * d) := by ring
  have matrix_linear_eq_lem_662 : 2 * c * k = 2 * (c * k) := by ring
  have matrix_linear_eq_lem_8308 : 3 * c * e = 3 * (c * e) := by ring
  have core_arithmetic_eq_lem_18972 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972]
  omega

private theorem polynomial_rings_le_lem_648 {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem convex_measure_eq_lem_6170 {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem PolynomialRingsMatrixNs.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : PolynomialRingsMatrixNs Φ c k f)
    (hg : PolynomialRingsMatrixNs Φ c l g) : PolynomialRingsMatrixNs Φ c (k + l) (f * g) := by
  refine ⟨polynomial_rings_mem_of_mvpoly_poly_lem_202 hf.1 hg.1, fun a => ?_⟩
  classical
  rw [coeff_mul]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ∈ f.support
  swap
  · rw [notMem_support_iff.1 hx1, zero_mul]; exact zero_mem _
  by_cases hx2 : x.2 ∈ g.support
  swap
  · rw [notMem_support_iff.1 hx2, mul_zero]; exact zero_mem _
  have hd : x.1.degree + x.2.degree = a.degree := by rw [← hx, map_add]
  have := hmul _ _ _ _ (hf.2 x.1) (hg.2 x.2)
  rwa [← polynomial_rings_le_lem_634 (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem PolynomialRingsMatrixNs.submodule_card_abs_ne_zero_lem {u : ι → MvPolynomial ι A}
    (hu : ∀ i, PolynomialRingsMatrixNs Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    PolynomialRingsMatrixNs Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have matrix_linear_le_lem_796 : PolynomialRingsMatrixNs Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨mvpoly_poly_ideal_le_lem_12 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i n, PolynomialRingsMatrixNs Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using matrix_linear_le_lem_796
    | succ n ih => rw [pow_succ]; exact PolynomialRingsMatrixNs.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_le_lem_796
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact PolynomialRingsMatrixNs.mul hmul (deriv_coeff_nat_deg_le_lem_6 i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem supp_coeff_mem_lem_2 (j : ι) (b : ι →₀ ℕ) : (mvpolyPolyMvpolyDef_336 h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (mvpolyPolyMvpolyDef_336 h j).support
  · have := polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 j b hb
    rw [mvpolyPolyMvpolyDef_336, coeff_sub, coeff_eq_zero_of_matrix_deg_lem _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem coeff_deg_mem_of_mvpoly_poly_lem {g : ι → MvPolynomial ι A}
    (hg : ∀ i, PolynomialRingsMatrixNs Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (mvpolyPolyMvpolyDef_336 h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [supp_coeff_mem_of_mvpoly_poly_lem_96, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 j b hb
    have hP := PolynomialRingsMatrixNs.submodule_card_abs_ne_zero_lem h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (polynomial_rings_le_lem_648 hb2 (hP.1 a ha))
        (hmul _ _ _ _ (supp_coeff_mem_lem_2 h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def mvpolyPolyMvpolyDef_422 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  mvpolyPolyMvpolyDef_290 B (fun j => X j - aeval g (mvpolyPolyMvpolyDef_336 h j)) i

include hmono h1 h0 hc in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_486 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, PolynomialRingsMatrixNs Φ c 1 (g i)) (i : ι) :
    PolynomialRingsMatrixNs Φ c 1 (mvpolyPolyMvpolyDef_422 h B g i) := by
  have h_step_hyp_30152 : mvpolyPolyMvpolyDef_422 h B g i ∈ mvpolyPolyIdealDef_86 1 :=
    polynomial_rings_mem_of_mvpoly_poly_lem_44 B (fun j => sub_mem (mvpoly_poly_supp_eq_zero_lem_2 j) (mvpoly_poly_ideal_le_lem_16 (by norm_num)
      (polynomial_rings_mem_of_mvpoly_poly_lem_76 (fun l => (hg l).1) (polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 j)))) i
  refine ⟨h_step_hyp_30152, fun a => ?_⟩
  by_cases ha : a ∈ (mvpolyPolyMvpolyDef_422 h B g i).support
  · have hd := h_step_hyp_30152 a ha
    rw [mvpolyPolyMvpolyDef_422, mvpolyPolyMvpolyDef_290, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (convex_measure_eq_lem_6170 hd)
      (hmul _ _ _ _ (hB i j) (coeff_deg_mem_of_mvpoly_poly_lem hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem polynomial_rings_mem_of_matrix_lem {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, PolynomialRingsMatrixNs Φ c 1 ((mvpolyPolyMvpolyDef_422 h B)^[n] 0 i)) ∧
      ∀ i, (mvpolyPolyMvpolyDef_422 h B)^[n + 1] 0 i - (mvpolyPolyMvpolyDef_422 h B)^[n] 0 i ∈ mvpolyPolyIdealDef_86 (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, PolynomialRingsMatrixNs Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (polynomial_rings_prop_of_mvpoly_poly_lem_486 hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (mvpolyPolyMvpolyDef_422 h B)^[n + 1] 0 = mvpolyPolyMvpolyDef_422 h B ((mvpolyPolyMvpolyDef_422 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (mvpolyPolyMvpolyDef_422 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := polynomial_rings_prop_of_mvpoly_poly_lem_486 hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [mvpolyPolyMvpolyDef_422, mvpolyPolyMvpolyDef_422, polynomial_rings_eq_of_mvpoly_poly_lem_1178]
    refine polynomial_rings_mem_of_mvpoly_poly_lem_44 B (fun j => ?_) i
    have := matrix_linear_mem_of_ideal_lem_70 (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 j)
    have e : X j - aeval (mvpolyPolyMvpolyDef_422 h B s) (mvpolyPolyMvpolyDef_336 h j) - (X j - aeval s (mvpolyPolyMvpolyDef_336 h j)) =
        -(aeval (mvpolyPolyMvpolyDef_422 h B s) (mvpolyPolyMvpolyDef_336 h j) - aeval s (mvpolyPolyMvpolyDef_336 h j)) := by ring
    rw [e]
    exact neg_mem (mvpoly_poly_ideal_le_lem_16 (by omega) this)

end Bounds

private theorem mvpoly_poly_mem_lem_306 [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (h_step_hyp_30772 : B * mvpolyPolyMatrixDef_14 h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, PolynomialRingsMatrixNs Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ mvpolyPolyIdealDef_86 (t + 1)) ∧
      ∀ i, g i - mvpolyPolyMvpolyDef_290 B X i ∈ mvpolyPolyIdealDef_86 2 := by
  have h_log_hyp_276 : mvpolyPolyMatrixDef_14 h * B = 1 := mul_eq_one_comm.1 h_step_hyp_30772
  obtain ⟨hbs, hdiff⟩ := polynomial_rings_mem_of_matrix_lem hmono h1 hmul h0 hc hB t
  refine ⟨(mvpolyPolyMvpolyDef_422 h B)^[t + 1] 0, (polynomial_rings_mem_of_matrix_lem hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (mvpolyPolyMvpolyDef_422 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := polynomial_rings_prop_of_mvpoly_poly_lem_486 hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have matrixLinearDef_1242 : mvpolyPolyMvpolyDef_290 (mvpolyPolyMatrixDef_14 h) (mvpolyPolyMvpolyDef_422 h B s) i = X i - aeval s (mvpolyPolyMvpolyDef_336 h i) := by
      rw [show mvpolyPolyMvpolyDef_422 h B s = mvpolyPolyMvpolyDef_290 B (fun j => X j - aeval s (mvpolyPolyMvpolyDef_336 h j)) from rfl,
        polynomial_rings_eq_of_mvpoly_poly_lem_222, h_log_hyp_276, polynomial_rings_eq_of_mvpoly_poly_lem_1340]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1154 h i, map_add, polynomial_rings_eq_of_mvpoly_poly_lem_56, matrixLinearDef_1242]
    have := matrix_linear_mem_of_ideal_lem_70 (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 i)
    have e : X i - aeval s (mvpolyPolyMvpolyDef_336 h i) + aeval (mvpolyPolyMvpolyDef_422 h B s) (mvpolyPolyMvpolyDef_336 h i) - X i =
        aeval (mvpolyPolyMvpolyDef_422 h B s) (mvpolyPolyMvpolyDef_336 h i) - aeval s (mvpolyPolyMvpolyDef_336 h i) := by ring
    rw [e]
    exact mvpoly_poly_ideal_le_lem_16 (by omega) this
  · rw [mvpolyPolyMvpolyDef_422, polynomial_rings_eq_of_mvpoly_poly_lem_1178]
    refine polynomial_rings_mem_of_mvpoly_poly_lem_44 B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (polynomial_rings_mem_of_mvpoly_poly_lem_76 (fun l => (hbs l).1) (polynomial_rings_mem_of_mvpoly_poly_lem_160 h0 j))

theorem coeff_eq_zero_lem_308 : MvpolyPolyMatrixStruct54 := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB h_step_hyp_30772
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have h_step_hyp_6978 : B * mvpolyPolyMatrixDef_14 h = 1 := h_step_hyp_30772
  obtain ⟨g, hgb, h_eq_hyp_9086, h_step_hyp_4618⟩ := mvpoly_poly_mem_lem_306 Φ c t h B hmono h1 hmul h0 hc hB h_step_hyp_6978
  have h_step_hyp_13390 : mvpolyPolyMatrixDef_14 g = B := by
    ext i j
    have := coeff_eq_zero_of_mvpoly_poly_lem_56 (h_step_hyp_4618 i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, coeff_eq_of_matrix_lem_4, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeff_eq_zero_of_mvpoly_poly_lem_56 (hgb i).1 (by simp)
  obtain ⟨k, abs_eq_lem_1206, hgk, -⟩ := mvpoly_poly_mem_lem_306 (fun _ => (⊤ : AddSubgroup A)) 0 t g (mvpolyPolyMatrixDef_14 h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [h_step_hyp_13390]; exact mul_eq_one_comm.1 h_step_hyp_6978)
  have hg1 : ∀ i, g i ∈ mvpolyPolyIdealDef_86 1 := fun i => (hgb i).1
  have schemes_curves_mem_lem_272 : ∀ i, k i ∈ mvpolyPolyIdealDef_86 1 := fun i => (abs_eq_lem_1206 i).1
  have h_step_hyp_26740 : ∀ i, h i ∈ mvpolyPolyIdealDef_86 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ mvpolyPolyIdealDef_86 (t + 1) := by
    intro i
    have h_step_hyp_34052 : ∀ j, aeval k (g j) ∈ mvpolyPolyIdealDef_86 1 := fun j => polynomial_rings_mem_of_mvpoly_poly_lem_76 schemes_curves_mem_lem_272 (hg1 j)
    have e1 := matrix_linear_mem_of_ideal_lem_70 h_step_hyp_34052 mvpoly_poly_supp_eq_zero_lem_2 hgk (h_step_hyp_26740 i)
    rw [aeval_X_left_apply, ← polynomial_rings_eq_of_mvpoly_poly_lem_1288] at e1
    have e2 := polynomial_rings_mem_of_mvpoly_poly_lem_76 schemes_curves_mem_lem_272 (h_eq_hyp_9086 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => h_eq_hyp_9086 i a ha, fun a ha => ?_⟩⟩
  have matrix_linear_eq_lem_9940 := matrix_linear_mem_of_ideal_lem_70 h_step_hyp_26740 schemes_curves_mem_lem_272 hhk (hg1 i)
  have := add_mem matrix_linear_eq_lem_9940 (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ mvpolyPolyIdealDef_86 (t + 1)) a ha

end Arithmetic2.FixedDegree
