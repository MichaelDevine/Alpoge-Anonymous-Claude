module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75
import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.AuxNs3405
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section AuxNs4317
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def AuxNs3620 (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def AuxNs6824 (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem AuxNs3620.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : AuxNs3620 n h p)
    (hn : n ≤ n') (hh : h ≤ h') : AuxNs3620 n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem poly_lem_39 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : AuxNs3620 n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem aux_lem_4519 {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    AuxNs3620 n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem of_poly_lem_169 {n : ℕ} {h : ℝ} {p : F[X]} (hp : AuxNs3620 n h p) :
    AuxNs3620 n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, aux_sym_1665]; exact hp.2 j⟩

theorem log_sum_le_of_finset_lem_5 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [aux_le_lem_992 (y a) (∑ i ∈ s, y i)]

theorem card_sum_le_of_finset_lem_21 {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have aux_sym_5417 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (log_sum_le_of_finset_lem_5 s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem card_sum_mem_of_poly_lem_4 {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, AuxNs3620 n (c * A) (p i)) :
    AuxNs3620 n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact card_sum_le_of_finset_lem_21 s _ hA fun i hi => (hp i hi).2 j

theorem of_poly_lem_29 {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : AuxNs3620 n (c * A) p) (hp' : AuxNs3620 n (c * A) p') :
    AuxNs3620 n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have aux_sym_5417 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := log_le_lem_657 (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem of_poly_lem_102 {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : AuxNs3620 n (c * A) p) (hp' : AuxNs3620 n' (c' * A) p') :
    AuxNs3620 (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have h_step_37854 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), aux_sym_2091]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (card_sum_le_of_finset_lem_21 _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (aux_sym_8418 _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem of_poly_lem_277 {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : AuxNs3620 n (c * A) p) : AuxNs3620 n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have h_step_37854 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, aux_sym_2091]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (card_sum_le_of_finset_lem_21 _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem aeval_ne_zero_lem_28 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem aeval_sum_of_poly_lem_4 (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (h_step_12015 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, h_step_12015, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem aux_iff_lem_1084 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (h_step_12015 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_32443 : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, h_step_32443, aeval_sum_of_poly_lem_4 x b v Q E h_step_12015 C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem poly_aeval_le_lem_2 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (aux_sym_6589 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_step_17208 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (h_step_12015 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_32443 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, aux_sym_9176⟩ := hf
  have hQx := aeval_ne_zero_lem_28 x b hb hM h_step_17208
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set aux_sym_4644 : Fin M → ι → F[X] := fun l i => C0 l i % Q with h_step_51115
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => aux_sym_4644 l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (aux_sym_4644 l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, h_step_51115, map_add, map_mul]
    ring
  rw [aeval_sum_of_poly_lem_4 x b v Q E h_step_12015 U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (aux_sym_4644 l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, aux_sym_6589, mul_one]
  have h_step_41440 : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, aux_sym_9176, h1]
  refine ⟨C', fun l i => ?_, h_step_41440⟩
  have h_step_4893 : ∀ l i, (aux_sym_4644 l i).natDegree ≤ n := by
    intro l i
    by_cases h_step_17269 : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree h_step_17208, h_step_17269]
        rfl
      simp only [h_step_51115, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ h_step_17269).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (h_step_4893 l i).trans (by omega)
  subst hi
  have aux_sym_8159 := (aux_iff_lem_1084 x b hb v f Q hQx E R h_step_12015 h_step_32443 C').1 h_step_41440 l
  have h_step_4308 : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := h_step_12015 i l'
      rw [aux_sym_6589, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, h_step_4308, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at aux_sym_8159
  have h_step_5702 := eq_sub_of_add_eq aux_sym_8159
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, h_step_5702.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at h_step_5702
    rcases mul_eq_zero.mp h_step_5702 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h h_step_17208
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := h_step_4893 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem coeff_lem_13 {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem coeff_sum_eq_of_poly_lem_2 {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem poly_sum_le_lem_8 {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem coeff_sum_le_lem_3 {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j, ht (w j) ≤ B) (k : ℕ) :
    ht ((∑ j : Fin N, C (w j) * X ^ (j : ℕ)).coeff k) ≤ B := by
  classical
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simpa using hw _
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · rw [Finset.sum_eq_zero]
    · simpa using hB
    · intro j _
      rw [ite_eq_right_iff]
      intro h
      have := j.2
      omega

theorem aux_lem_8945 (hS : numberFieldMatrixDef_3) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (aux_sym_6589 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_step_17208 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : AuxNs3620 n (c * A) Q) (hE : ∀ i l a, AuxNs3620 n (c * A) (E i l a))
    (hR : ∀ a, AuxNs3620 n (c * A) (R a))
    (h_step_12015 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_32443 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    AuxNs6824 F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := aeval_ne_zero_lem_28 x b hb hM h_step_17208
  obtain ⟨C', aux_sym_8921, hC'⟩ := poly_aeval_le_lem_2 x b hb hM v i₀ aux_sym_6589 f Q h_step_17208 E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) h_step_12015 h_step_32443 hf
  have aux_sym_8159 := (aux_iff_lem_1084 x b hb v f Q hQx E R h_step_12015 h_step_32443 C').1 hC'
  have h_step_51065 : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have h_step_15598 : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set aux_sym_8859 := Fintype.equivFinOfCardEq h_step_51065
  set h_step_38518 := Fintype.equivFinOfCardEq h_step_15598
  let h_step_18752 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((h_step_38518.symm s).2.2 : ℕ) *
      E (h_step_38518.symm s).2.1 (h_step_38518.symm s).1 (aux_sym_8859.symm r).1).coeff (aux_sym_8859.symm r).2
  let h_step_41353 : Fin (M * (3 * n + 1)) → F := fun r => (R (aux_sym_8859.symm r).1).coeff (aux_sym_8859.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      h_step_18752.mulVec (fun s => w (h_step_38518.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (aux_sym_8859.symm r).1).coeff (aux_sym_8859.symm r).2 := by
    intro w r
    rw [coeff_lem_13]
    simp only [Matrix.mulVec, dotProduct, h_step_18752, Matrix.of_apply]
    exact Equiv.sum_comp h_step_38518.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (aux_sym_8859.symm r).1).coeff (aux_sym_8859.symm r).2 * w s)
  have h_step_5361 : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (coeff_sum_eq_of_poly_lem_2 _ (by have := aux_sym_8921 l i; omega)).symm
  have h_step_42394 : ∃ w, h_step_18752.mulVec w = h_step_41353 := by
    refine ⟨fun s => (C' (h_step_38518.symm s).1 (h_step_38518.symm s).2.1).coeff (h_step_38518.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [h_step_5361, aux_sym_8159] at this
    exact this
  have h_step_1308 : ∀ r s, ht (h_step_18752 r s) ≤ c * A := by
    intro r s
    simp only [h_step_18752, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [aux_sym_2091]; positivity
  have h_step_41204 : ∀ r, ht (h_step_41353 r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, h_step_16362⟩ := hS F _ _ h_step_18752 h_step_41353 (c * A) (by positivity) h_step_1308 h_step_41204 h_step_42394
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (h_step_38518 s) with hz
  have hzw : (fun s => z (h_step_38518.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (poly_sum_le_lem_8 _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine coeff_sum_le_lem_3 _ (by positivity) (fun j => ?_) k
    refine (h_step_16362 _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [aux_iff_lem_1084 x b hb v f Q hQx E R h_step_12015 h_step_32443]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (aux_sym_8859 (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [h_step_41353] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end AuxNs4317

end AuxNs3019.AuxNs6255.AuxNs3405
