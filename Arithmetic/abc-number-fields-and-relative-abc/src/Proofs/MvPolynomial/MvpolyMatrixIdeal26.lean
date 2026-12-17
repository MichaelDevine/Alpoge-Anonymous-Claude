import Proofs.WittVector.WittNumberFieldPlace27

noncomputable section

namespace aux_sym_5167.AuxNs1036

open MvPolynomial
open scoped Pointwise

variable {A ι : Type} [CommRing A]

private def mvpolyIdealFinsetDef_6 (n : ℕ) : Ideal (MvPolynomial ι A) where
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

private theorem mem_of_mvpoly_lem_43 (p : MvPolynomial ι A) : p ∈ mvpolyIdealFinsetDef_6 0 :=
  fun _ _ => Nat.zero_le _

private theorem mvpoly_ideal_le_lem_8 {m n : ℕ} (h : m ≤ n) :
    (mvpolyIdealFinsetDef_6 n : Ideal (MvPolynomial ι A)) ≤ mvpolyIdealFinsetDef_6 m :=
  fun _ hp a ha => h.trans (hp a ha)

private theorem mem_of_mvpoly_lem_91 {m n : ℕ} {p q : MvPolynomial ι A} (hp : p ∈ mvpolyIdealFinsetDef_6 m)
    (hq : q ∈ mvpolyIdealFinsetDef_6 n) : p * q ∈ mvpolyIdealFinsetDef_6 (m + n) := by
  intro a ha
  classical
  obtain ⟨b, hb, d, hd, rfl⟩ := Finset.mem_add.1 (support_mul p q ha)
  rw [map_add]
  exact Nat.add_le_add (hp b hb) (hq d hd)

private theorem mvpoly_mem_lem_7 (j : ι) : (X j : MvPolynomial ι A) ∈ mvpolyIdealFinsetDef_6 1 := by
  intro a ha
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · rw [← h, Finsupp.degree_single]
  · exact absurd rfl ha

private theorem coeff_eq_zero_of_mvpoly_lem_16 {n : ℕ} {p : MvPolynomial ι A}
    (hp : p ∈ mvpolyIdealFinsetDef_6 n) {a : ι →₀ ℕ} (ha : a.degree < n) : p.coeff a = 0 :=
  notMem_support_iff.1 fun h => absurd (hp a h) (by omega)

private theorem mem_of_mvpoly_lem {n α β : ℕ} {x x' y y' : MvPolynomial ι A}
    (hy : y ∈ mvpolyIdealFinsetDef_6 β) (hx' : x' ∈ mvpolyIdealFinsetDef_6 α) (hx : x - x' ∈ mvpolyIdealFinsetDef_6 (n + α - 1))
    (hy' : y - y' ∈ mvpolyIdealFinsetDef_6 (n + β - 1)) : x * y - x' * y' ∈ mvpolyIdealFinsetDef_6 (n + (α + β) - 1) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine add_mem (mvpoly_ideal_le_lem_8 ?_ (mem_of_mvpoly_lem_91 hx hy))
    (mvpoly_ideal_le_lem_8 ?_ (mem_of_mvpoly_lem_91 hx' hy')) <;> omega

private theorem mem_of_mvpoly_lem_79 {x : MvPolynomial ι A} (hx : x ∈ mvpolyIdealFinsetDef_6 1) (e : ℕ) :
    x ^ e ∈ mvpolyIdealFinsetDef_6 e := by
  induction e with
  | zero => exact mem_of_mvpoly_lem_43 _
  | succ e ih => rw [pow_succ]; exact mem_of_mvpoly_lem_91 ih hx

private theorem aux_mem_lem_1730 {n : ℕ} {x y : MvPolynomial ι A} (hx : x ∈ mvpolyIdealFinsetDef_6 1)
    (hy : y ∈ mvpolyIdealFinsetDef_6 1) (hxy : x - y ∈ mvpolyIdealFinsetDef_6 n) (e : ℕ) :
    x ^ e - y ^ e ∈ mvpolyIdealFinsetDef_6 (n + e - 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mem_of_mvpoly_lem (α := e) (β := 1) hx (mem_of_mvpoly_lem_79 hy e) ih (by simpa using hxy)

private theorem sum_prod_mem_lem {n : ℕ} {u v : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ mvpolyIdealFinsetDef_6 1)
    (aux_sym_6589 : ∀ i, v i ∈ mvpolyIdealFinsetDef_6 1) (huv : ∀ i, u i - v i ∈ mvpolyIdealFinsetDef_6 n) (e : ι → ℕ)
    (s : Finset ι) : (∏ i ∈ s, u i ^ e i) ∈ mvpolyIdealFinsetDef_6 (∑ i ∈ s, e i) ∧
      (∏ i ∈ s, u i ^ e i) - ∏ i ∈ s, v i ^ e i ∈ mvpolyIdealFinsetDef_6 (n + ∑ i ∈ s, e i - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using mem_of_mvpoly_lem_43 1, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨mem_of_mvpoly_lem_91 (mem_of_mvpoly_lem_79 (hu i) _) ih.1,
      mem_of_mvpoly_lem ih.1 (mem_of_mvpoly_lem_79 (aux_sym_6589 i) _) (aux_mem_lem_1730 (hu i) (aux_sym_6589 i) (huv i) _)
        ih.2⟩

private theorem coeff_aeval_eq_of_mvpoly_lem_16 (u : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u p = ∑ a ∈ p.support, C (p.coeff a) * ∏ i ∈ a.support, u i ^ a i := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]

private theorem aeval_mem_of_mvpoly_lem_21 {k : ℕ} {u : ι → MvPolynomial ι A} (hu : ∀ i, u i ∈ mvpolyIdealFinsetDef_6 1)
    {p : MvPolynomial ι A} (hp : p ∈ mvpolyIdealFinsetDef_6 k) : aeval u p ∈ mvpolyIdealFinsetDef_6 k := by
  rw [coeff_aeval_eq_of_mvpoly_lem_16]
  refine Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ ?_
  have := (sum_prod_mem_lem (n := 0) hu hu (fun i => by simp) a a.support).1
  rw [← Finsupp.degree_apply] at this
  exact mvpoly_ideal_le_lem_8 (hp a ha) this

private theorem aeval_mem_lem_20 {n k : ℕ} {u v : ι → MvPolynomial ι A}
    (hu : ∀ i, u i ∈ mvpolyIdealFinsetDef_6 1) (aux_sym_6589 : ∀ i, v i ∈ mvpolyIdealFinsetDef_6 1) (huv : ∀ i, u i - v i ∈ mvpolyIdealFinsetDef_6 n)
    {p : MvPolynomial ι A} (hp : p ∈ mvpolyIdealFinsetDef_6 k) :
    aeval u p - aeval v p ∈ mvpolyIdealFinsetDef_6 (n + k - 1) := by
  rw [coeff_aeval_eq_of_mvpoly_lem_16, coeff_aeval_eq_of_mvpoly_lem_16, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ (mvpoly_ideal_le_lem_8 ?_ (sum_prod_mem_lem hu aux_sym_6589 huv a a.support).2)
  have := hp a ha
  rw [Finsupp.degree_apply] at this
  omega

private theorem aeval_eq_of_mvpoly_lem_232 (u v : ι → MvPolynomial ι A) (p : MvPolynomial ι A) :
    aeval u (aeval v p) = aeval (fun j => aeval u (v j)) p := by
  rw [← AlgHom.comp_apply, comp_aeval]

section Matrix

variable [Fintype ι]

private def mvpolyMatrixSumDef_10 (M : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    MvPolynomial ι A :=
  ∑ j, C (M i j) * y j

private theorem eq_of_mvpoly_matrix_lem_4 (M N : Matrix ι ι A) (y : ι → MvPolynomial ι A) (i : ι) :
    mvpolyMatrixSumDef_10 M (mvpolyMatrixSumDef_10 N y) i = mvpolyMatrixSumDef_10 (M * N) y i := by
  simp only [mvpolyMatrixSumDef_10, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

private theorem eq_of_mvpoly_lem_283 [DecidableEq ι] (y : ι → MvPolynomial ι A) (i : ι) :
    mvpolyMatrixSumDef_10 1 y i = y i := by
  simp [mvpolyMatrixSumDef_10, Matrix.one_apply]

private theorem eq_of_mvpoly_matrix_lem_31 (M : Matrix ι ι A) (y z : ι → MvPolynomial ι A) (i : ι) :
    mvpolyMatrixSumDef_10 M y i - mvpolyMatrixSumDef_10 M z i = mvpolyMatrixSumDef_10 M (fun j => y j - z j) i := by
  simp [mvpolyMatrixSumDef_10, mul_sub, Finset.sum_sub_distrib]

private theorem mem_of_mvpoly_matrix_lem_3 {I : Ideal (MvPolynomial ι A)} (M : Matrix ι ι A)
    {y : ι → MvPolynomial ι A} (hy : ∀ j, y j ∈ I) (i : ι) : mvpolyMatrixSumDef_10 M y i ∈ I :=
  Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j)

private theorem aeval_eq_of_mvpoly_matrix_lem (M : Matrix ι ι A) (g : ι → MvPolynomial ι A) (i : ι) :
    aeval g (mvpolyMatrixSumDef_10 M X i) = mvpolyMatrixSumDef_10 M g i := by
  simp [mvpolyMatrixSumDef_10, algebraMap_eq]

private theorem coeff_finsupp_eq_of_matrix_lem (M : Matrix ι ι A) (i j : ι) :
    (mvpolyMatrixSumDef_10 M X i).coeff (Finsupp.single j 1) = M i j := by
  classical
  simp [mvpolyMatrixSumDef_10, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]

private theorem coeff_eq_zero_of_matrix_lem (M : Matrix ι ι A) (i : ι) {a : ι →₀ ℕ}
    (ha : a.degree ≠ 1) : (mvpolyMatrixSumDef_10 M X i).coeff a = 0 := by
  classical
  simp only [mvpolyMatrixSumDef_10, coeff_sum, coeff_C_mul, coeff_X]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hl : Finsupp.single l 1 ≠ a := fun e => ha (by rw [← e, Finsupp.degree_single])
  simp [hl]

private def mvpolyCoeffFinsuppDef (h : ι → MvPolynomial ι A) : Matrix ι ι A :=
  Matrix.of fun i j => (h i).coeff (Finsupp.single j 1)

private def mvpolyDef_268 (h : ι → MvPolynomial ι A) (i : ι) : MvPolynomial ι A :=
  h i - mvpolyMatrixSumDef_10 (mvpolyCoeffFinsuppDef h) X i

private theorem eq_of_mvpoly_lem_248 (h : ι → MvPolynomial ι A) (i : ι) :
    h i = mvpolyMatrixSumDef_10 (mvpolyCoeffFinsuppDef h) X i + mvpolyDef_268 h i := by
  simp [mvpolyDef_268]

private theorem mem_of_mvpoly_coeff_lem_2 {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0) (i : ι) :
    mvpolyDef_268 h i ∈ mvpolyIdealFinsetDef_6 2 := by
  intro a ha
  by_contra hlt
  rw [mem_support_iff] at ha
  apply ha
  rcases (by omega : a.degree = 0 ∨ a.degree = 1) with hd | hd
  · rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    rw [mvpolyDef_268, coeff_sub, h0, coeff_eq_zero_of_matrix_lem _ _ (by simp), sub_zero]
  · have hmem : a ∈ {d : ι →₀ ℕ | d.degree = 1} := hd
    rw [← Finsupp.range_single_one] at hmem
    obtain ⟨l, rfl⟩ := hmem
    rw [mvpolyDef_268, coeff_sub, coeff_finsupp_eq_of_matrix_lem, mvpolyCoeffFinsuppDef, Matrix.of_apply, sub_self]

end Matrix

private def AuxNs4216 (Φ : ℕ → AddSubgroup A) (c k : ℕ) (f : MvPolynomial ι A) : Prop :=
  f ∈ mvpolyIdealFinsetDef_6 k ∧ ∀ a, f.coeff a ∈ Φ (3 * c * a.degree - 2 * c * k)

private theorem aux_lem_10809 {c k l d e : ℕ} (hk : k ≤ d) (hl : l ≤ e) :
    3 * c * (d + e) - 2 * c * (k + l) = (3 * c * d - 2 * c * k) + (3 * c * e - 2 * c * l) := by
  have h1 : c * k ≤ c * d := Nat.mul_le_mul_left c hk
  have h2 : c * l ≤ c * e := Nat.mul_le_mul_left c hl
  have e1 : 3 * c * (d + e) = 3 * (c * d) + 3 * (c * e) := by ring
  have e2 : 2 * c * (k + l) = 2 * (c * k) + 2 * (c * l) := by ring
  have aux_sym_7858 : 3 * c * d = 3 * (c * d) := by ring
  have aux_sym_755 : 2 * c * k = 2 * (c * k) := by ring
  have aux_sym_6595 : 3 * c * e = 3 * (c * e) := by ring
  have aux_sym_8197 : 2 * c * l = 2 * (c * l) := by ring
  rw [e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595, aux_sym_8197]
  omega

private theorem aux_le_lem_3460 {c d e : ℕ} (he : 2 ≤ e) (hed : e ≤ d) :
    c + (3 * c * d - 2 * c * e) ≤ 3 * c * d - 3 * c := by
  have h1 : c * 2 ≤ c * e := Nat.mul_le_mul_left c he
  have h2 : c * e ≤ c * d := Nat.mul_le_mul_left c hed
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  have e2 : 2 * c * e = 2 * (c * e) := by ring
  rw [e1, e2]
  omega

private theorem aux_lem_27008 {c d : ℕ} (hd : 1 ≤ d) :
    c + (3 * c * d - 3 * c) ≤ 3 * c * d - 2 * c * 1 := by
  have h1 : c * 1 ≤ c * d := Nat.mul_le_mul_left c hd
  have e1 : 3 * c * d = 3 * (c * d) := by ring
  rw [e1]
  omega

section Bounds

variable {Φ : ℕ → AddSubgroup A} {c : ℕ} (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
  (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b))
include hmul

private theorem AuxNs4216.mul {k l : ℕ} {f g : MvPolynomial ι A} (hf : AuxNs4216 Φ c k f)
    (hg : AuxNs4216 Φ c l g) : AuxNs4216 Φ c (k + l) (f * g) := by
  refine ⟨mem_of_mvpoly_lem_91 hf.1 hg.1, fun a => ?_⟩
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
  rwa [← aux_lem_10809 (hf.1 _ hx1) (hg.1 _ hx2), hd] at this

include h1 in
private theorem AuxNs4216.prod_mem_of_finset_lem {u : ι → MvPolynomial ι A}
    (hu : ∀ i, AuxNs4216 Φ c 1 (u i)) (e : ι → ℕ) (s : Finset ι) :
    AuxNs4216 Φ c (∑ i ∈ s, e i) (∏ i ∈ s, u i ^ e i) := by
  classical
  have aux_sym_3753 : AuxNs4216 Φ c 0 (1 : MvPolynomial ι A) := by
    refine ⟨mem_of_mvpoly_lem_43 1, fun a => ?_⟩
    rw [coeff_one]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  have aux_sym_5406 : ∀ i n, AuxNs4216 Φ c n (u i ^ n) := by
    intro i n
    induction n with
    | zero => simpa using aux_sym_3753
    | succ n ih => rw [pow_succ]; exact AuxNs4216.mul hmul ih (hu i)
  induction s using Finset.induction_on with
  | empty => simpa using aux_sym_3753
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact AuxNs4216.mul hmul (aux_sym_5406 i _) ih

variable [Fintype ι] {h : ι → MvPolynomial ι A} (h0 : ∀ i, (h i).coeff 0 = 0)
  (hc : ∀ i a, (h i).coeff a ∈ Φ c)

omit hmul in
include h0 hc in
private theorem coeff_mem_lem_7 (j : ι) (b : ι →₀ ℕ) : (mvpolyDef_268 h j).coeff b ∈ Φ c := by
  by_cases hb : b ∈ (mvpolyDef_268 h j).support
  · have := mem_of_mvpoly_coeff_lem_2 h0 j b hb
    rw [mvpolyDef_268, coeff_sub, coeff_eq_zero_of_matrix_lem _ _ (by omega), sub_zero]
    exact hc j b
  · rw [notMem_support_iff.1 hb]; exact zero_mem _

include hmono h1 h0 hc in
private theorem coeff_aeval_mem_of_mvpoly_lem_2 {g : ι → MvPolynomial ι A}
    (hg : ∀ i, AuxNs4216 Φ c 1 (g i)) (j : ι) (a : ι →₀ ℕ) :
    (X j - aeval g (mvpolyDef_268 h j)).coeff a ∈ Φ (3 * c * a.degree - 3 * c) := by
  classical
  rw [coeff_sub]
  refine sub_mem ?_ ?_
  · rw [coeff_X]
    split_ifs with ha
    · subst ha; simpa using h1
    · exact zero_mem _
  · rw [coeff_aeval_eq_of_mvpoly_lem_16, coeff_sum]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    rw [coeff_C_mul]
    have hb2 := mem_of_mvpoly_coeff_lem_2 h0 j b hb
    have hP := AuxNs4216.prod_mem_of_finset_lem h1 hmul hg b b.support
    rw [← Finsupp.degree_apply] at hP
    by_cases ha : a ∈ (∏ i ∈ b.support, g i ^ b i).support
    · exact hmono (aux_le_lem_3460 hb2 (hP.1 a ha))
        (hmul _ _ _ _ (coeff_mem_lem_7 h0 hc j b) (hP.2 a))
    · rw [notMem_support_iff.1 ha, mul_zero]; exact zero_mem _

private def mvpolyMatrixAevalDef_6 (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (g : ι → MvPolynomial ι A)
    (i : ι) : MvPolynomial ι A :=
  mvpolyMatrixSumDef_10 B (fun j => X j - aeval g (mvpolyDef_268 h j)) i

include hmono h1 h0 hc in
private theorem of_mvpoly_matrix_lem_17 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c)
    {g : ι → MvPolynomial ι A} (hg : ∀ i, AuxNs4216 Φ c 1 (g i)) (i : ι) :
    AuxNs4216 Φ c 1 (mvpolyMatrixAevalDef_6 h B g i) := by
  have h_step_26621 : mvpolyMatrixAevalDef_6 h B g i ∈ mvpolyIdealFinsetDef_6 1 :=
    mem_of_mvpoly_matrix_lem_3 B (fun j => sub_mem (mvpoly_mem_lem_7 j) (mvpoly_ideal_le_lem_8 (by norm_num)
      (aeval_mem_of_mvpoly_lem_21 (fun l => (hg l).1) (mem_of_mvpoly_coeff_lem_2 h0 j)))) i
  refine ⟨h_step_26621, fun a => ?_⟩
  by_cases ha : a ∈ (mvpolyMatrixAevalDef_6 h B g i).support
  · have hd := h_step_26621 a ha
    rw [mvpolyMatrixAevalDef_6, mvpolyMatrixSumDef_10, coeff_sum]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [coeff_C_mul]
    exact hmono (aux_lem_27008 hd)
      (hmul _ _ _ _ (hB i j) (coeff_aeval_mem_of_mvpoly_lem_2 hmono h1 hmul h0 hc hg j a))
  · rw [notMem_support_iff.1 ha]; exact zero_mem _

include hmono h1 h0 hc in
private theorem aux_lem_18750 {B : Matrix ι ι A} (hB : ∀ i j, B i j ∈ Φ c) (n : ℕ) :
    (∀ i, AuxNs4216 Φ c 1 ((mvpolyMatrixAevalDef_6 h B)^[n] 0 i)) ∧
      ∀ i, (mvpolyMatrixAevalDef_6 h B)^[n + 1] 0 i - (mvpolyMatrixAevalDef_6 h B)^[n] 0 i ∈ mvpolyIdealFinsetDef_6 (n + 1) := by
  induction n with
  | zero =>
    have hz : ∀ i, AuxNs4216 Φ c 1 ((0 : ι → MvPolynomial ι A) i) :=
      fun i => ⟨zero_mem _, fun a => by simp⟩
    refine ⟨hz, fun i => ?_⟩
    simpa using (of_mvpoly_matrix_lem_17 hmono h1 hmul h0 hc hB hz i).1
  | succ n ih =>
    obtain ⟨ihb, hdiff⟩ := ih
    have hs : (mvpolyMatrixAevalDef_6 h B)^[n + 1] 0 = mvpolyMatrixAevalDef_6 h B ((mvpolyMatrixAevalDef_6 h B)^[n] 0) :=
      Function.iterate_succ_apply' _ _ _
    rw [Function.iterate_succ_apply' _ (n + 1), hs]
    rw [hs] at hdiff
    generalize (mvpolyMatrixAevalDef_6 h B)^[n] 0 = s at ihb hdiff ⊢
    have hb := of_mvpoly_matrix_lem_17 hmono h1 hmul h0 hc hB ihb
    refine ⟨hb, fun i => ?_⟩
    rw [mvpolyMatrixAevalDef_6, mvpolyMatrixAevalDef_6, eq_of_mvpoly_matrix_lem_31]
    refine mem_of_mvpoly_matrix_lem_3 B (fun j => ?_) i
    have := aeval_mem_lem_20 (fun l => (hb l).1) (fun l => (ihb l).1) hdiff
      (mem_of_mvpoly_coeff_lem_2 h0 j)
    have e : X j - aeval (mvpolyMatrixAevalDef_6 h B s) (mvpolyDef_268 h j) - (X j - aeval s (mvpolyDef_268 h j)) =
        -(aeval (mvpolyMatrixAevalDef_6 h B s) (mvpolyDef_268 h j) - aeval s (mvpolyDef_268 h j)) := by ring
    rw [e]
    exact neg_mem (mvpoly_ideal_le_lem_8 (by omega) this)

end Bounds

private theorem mvpoly_aeval_mem_of_matrix_lem [Fintype ι] [DecidableEq ι] (Φ : ℕ → AddSubgroup A) (c t : ℕ)
    (h : ι → MvPolynomial ι A) (B : Matrix ι ι A) (hmono : Monotone Φ) (h1 : (1 : A) ∈ Φ 0)
    (hmul : ∀ a b y z, y ∈ Φ a → z ∈ Φ b → y * z ∈ Φ (a + b)) (h0 : ∀ i, (h i).coeff 0 = 0)
    (hc : ∀ i a, (h i).coeff a ∈ Φ c) (hB : ∀ i j, B i j ∈ Φ c) (h_step_27164 : B * mvpolyCoeffFinsuppDef h = 1) :
    ∃ g : ι → MvPolynomial ι A, (∀ i, AuxNs4216 Φ c 1 (g i)) ∧
      (∀ i, aeval g (h i) - X i ∈ mvpolyIdealFinsetDef_6 (t + 1)) ∧
      ∀ i, g i - mvpolyMatrixSumDef_10 B X i ∈ mvpolyIdealFinsetDef_6 2 := by
  have h_step_27821 : mvpolyCoeffFinsuppDef h * B = 1 := mul_eq_one_comm.1 h_step_27164
  obtain ⟨hbs, hdiff⟩ := aux_lem_18750 hmono h1 hmul h0 hc hB t
  refine ⟨(mvpolyMatrixAevalDef_6 h B)^[t + 1] 0, (aux_lem_18750 hmono h1 hmul h0 hc hB (t + 1)).1, ?_⟩
  rw [Function.iterate_succ_apply'] at hdiff ⊢
  generalize (mvpolyMatrixAevalDef_6 h B)^[t] 0 = s at hbs hdiff ⊢
  have hbg := of_mvpoly_matrix_lem_17 hmono h1 hmul h0 hc hB hbs
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have aux_sym_8385 : mvpolyMatrixSumDef_10 (mvpolyCoeffFinsuppDef h) (mvpolyMatrixAevalDef_6 h B s) i = X i - aeval s (mvpolyDef_268 h i) := by
      rw [show mvpolyMatrixAevalDef_6 h B s = mvpolyMatrixSumDef_10 B (fun j => X j - aeval s (mvpolyDef_268 h j)) from rfl,
        eq_of_mvpoly_matrix_lem_4, h_step_27821, eq_of_mvpoly_lem_283]
    rw [eq_of_mvpoly_lem_248 h i, map_add, aeval_eq_of_mvpoly_matrix_lem, aux_sym_8385]
    have := aeval_mem_lem_20 (fun l => (hbg l).1) (fun l => (hbs l).1) hdiff
      (mem_of_mvpoly_coeff_lem_2 h0 i)
    have e : X i - aeval s (mvpolyDef_268 h i) + aeval (mvpolyMatrixAevalDef_6 h B s) (mvpolyDef_268 h i) - X i =
        aeval (mvpolyMatrixAevalDef_6 h B s) (mvpolyDef_268 h i) - aeval s (mvpolyDef_268 h i) := by ring
    rw [e]
    exact mvpoly_ideal_le_lem_8 (by omega) this
  · rw [mvpolyMatrixAevalDef_6, eq_of_mvpoly_matrix_lem_31]
    refine mem_of_mvpoly_matrix_lem_3 B (fun j => ?_) i
    rw [sub_sub_cancel_left]
    exact neg_mem (aeval_mem_of_mvpoly_lem_21 (fun l => (hbs l).1) (mem_of_mvpoly_coeff_lem_2 h0 j))

theorem aux_lem_27369 : mvpolyMatrixCoeffDef_3 := by
  intro A ι _ _ _ Φ c t h B hmono h1 hmul hh hB h_step_27164
  have h0 : ∀ i, (h i).coeff 0 = 0 := fun i => (hh i).1
  have hc : ∀ i a, (h i).coeff a ∈ Φ c := fun i => (hh i).2
  have h_step_6106 : B * mvpolyCoeffFinsuppDef h = 1 := h_step_27164
  obtain ⟨g, hgb, h_step_51965, h_step_4050⟩ := mvpoly_aeval_mem_of_matrix_lem Φ c t h B hmono h1 hmul h0 hc hB h_step_6106
  have h_step_11804 : mvpolyCoeffFinsuppDef g = B := by
    ext i j
    have := coeff_eq_zero_of_mvpoly_lem_16 (h_step_4050 i) (a := Finsupp.single j 1) (by simp)
    rw [coeff_sub, coeff_finsupp_eq_of_matrix_lem, sub_eq_zero] at this
    exact this
  have hg0 : ∀ i, (g i).coeff 0 = 0 := fun i => coeff_eq_zero_of_mvpoly_lem_16 (hgb i).1 (by simp)
  obtain ⟨k, aux_sym_8713, hgk, -⟩ := mvpoly_aeval_mem_of_matrix_lem (fun _ => (⊤ : AddSubgroup A)) 0 t g (mvpolyCoeffFinsuppDef h)
    (fun _ _ _ => le_rfl) (AddSubgroup.mem_top 1) (fun _ _ _ _ _ _ => AddSubgroup.mem_top _) hg0
    (fun _ _ => AddSubgroup.mem_top _) (fun _ _ => AddSubgroup.mem_top _)
    (by rw [h_step_11804]; exact mul_eq_one_comm.1 h_step_6106)
  have hg1 : ∀ i, g i ∈ mvpolyIdealFinsetDef_6 1 := fun i => (hgb i).1
  have aux_sym_6640 : ∀ i, k i ∈ mvpolyIdealFinsetDef_6 1 := fun i => (aux_sym_8713 i).1
  have h_step_23650 : ∀ i, h i ∈ mvpolyIdealFinsetDef_6 1 := by
    intro i a ha
    by_contra hlt
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by omega)
    subst ha0
    exact (mem_support_iff.1 ha) (h0 i)
  have hhk : ∀ i, h i - k i ∈ mvpolyIdealFinsetDef_6 (t + 1) := by
    intro i
    have h_step_30009 : ∀ j, aeval k (g j) ∈ mvpolyIdealFinsetDef_6 1 := fun j => aeval_mem_of_mvpoly_lem_21 aux_sym_6640 (hg1 j)
    have e1 := aeval_mem_lem_20 h_step_30009 mvpoly_mem_lem_7 hgk (h_step_23650 i)
    rw [aeval_X_left_apply, ← aeval_eq_of_mvpoly_lem_232] at e1
    have e2 := aeval_mem_of_mvpoly_lem_21 aux_sym_6640 (h_step_51965 i)
    rw [map_sub, aeval_X] at e2
    have := sub_mem e2 e1
    rw [sub_sub_sub_cancel_left] at this
    simpa using this
  refine ⟨g, fun i => ⟨hg0 i, fun a => hmono (Nat.sub_le _ _) ((hgb i).2 a),
    fun a ha => h_step_51965 i a ha, fun a ha => ?_⟩⟩
  have aux_sym_7858 := aeval_mem_lem_20 h_step_23650 aux_sym_6640 hhk (hg1 i)
  have := add_mem aux_sym_7858 (hgk i)
  rw [sub_add_sub_cancel] at this
  exact (by simpa using this : _ ∈ mvpolyIdealFinsetDef_6 (t + 1)) a ha

end aux_sym_5167.AuxNs1036
