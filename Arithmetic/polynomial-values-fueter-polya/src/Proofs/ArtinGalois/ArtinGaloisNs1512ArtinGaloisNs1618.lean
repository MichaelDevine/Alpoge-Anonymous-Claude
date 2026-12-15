module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298
import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs1512
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section ArtinGaloisNs1996
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def ArtinGaloisNs1618 (n : ℕ) (h : ℝ) (p : F[X]) : Prop := p.natDegree ≤ n ∧ ∀ j, ht (p.coeff j) ≤ h

def ArtinGaloisNs3166 (F : Type) [Field F] [NumberField F] [Algebra F K] (x : K) {M : ℕ}
    (b : Fin M → K) (n : ℕ) (h : ℝ) {ι : Type} [Fintype ι] (v : ι → K) (f : K) : Prop :=
  ∃ c : Fin M → ι → F[X], (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, ht ((c l i).coeff j) ≤ h) ∧
    f = ∑ l, ∑ i, aeval x (c l i) * b l * v i

theorem ArtinGaloisNs1618.mono {n n' : ℕ} {h h' : ℝ} {p : F[X]} (hp : ArtinGaloisNs1618 n h p)
    (hn : n ≤ n') (hh : h ≤ h') : ArtinGaloisNs1618 n' h' p :=
  ⟨hp.1.trans hn, fun j => (hp.2 j).trans hh⟩

theorem artin_galois_le_lem_844 {n : ℕ} {h : ℝ} (hh : 0 ≤ h) : ArtinGaloisNs1618 n h (0 : F[X]) :=
  ⟨by simp, fun j => by simpa using hh⟩

theorem artin_galois_prop_lem_436 {n : ℕ} {h : ℝ} {a : F} (ha : ht a ≤ h) (hh : 0 ≤ h) :
    ArtinGaloisNs1618 n h (C a) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact ha
  · simpa using hh

theorem artin_galois_prop_lem_1772 {n : ℕ} {h : ℝ} {p : F[X]} (hp : ArtinGaloisNs1618 n h p) :
    ArtinGaloisNs1618 n h (-p) :=
  ⟨by rw [natDegree_neg]; exact hp.1, fun j => by rw [coeff_neg, log_height_le_lem_20]; exact hp.2 j⟩

theorem log_sum_le_lem_10 {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (ht (y i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [log_le_lem_156 (y a) (∑ i ∈ s, y i)]

theorem card_sum_le_lem_176 {ι : Type} (s : Finset ι) (y : ι → F) {c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hy : ∀ i ∈ s, ht (y i) ≤ c * A) :
    ht (∑ i ∈ s, y i) ≤ ((s.card * (c + 1) : ℕ) : ℝ) * A := by
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine (log_sum_le_lem_10 s y).trans ?_
  calc ∑ i ∈ s, (ht (y i) + Real.log 2) ≤ ∑ _i ∈ s, ((c : ℝ) * A + A) :=
        Finset.sum_le_sum fun i hi => by linarith [hy i hi]
    _ = ((s.card * (c + 1) : ℕ) : ℝ) * A := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring

theorem card_sum_mem_lem_42 {ι : Type} (s : Finset ι) (p : ι → F[X]) {n c : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hp : ∀ i ∈ s, ArtinGaloisNs1618 n (c * A) (p i)) :
    ArtinGaloisNs1618 n (((s.card * (c + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine ⟨natDegree_sum_le_of_forall_le s p fun i hi => (hp i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  exact card_sum_le_lem_176 s _ hA fun i hi => (hp i hi).2 j

theorem artin_galois_prop_lem_234 {p p' : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : ArtinGaloisNs1618 n (c * A) p) (hp' : ArtinGaloisNs1618 n (c * A) p') :
    ArtinGaloisNs1618 n (((2 * (c + 1) : ℕ) : ℝ) * A) (p - p') := by
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ A := (Real.log_two_lt_d9.le.trans (by norm_num)).trans hA
  refine ⟨(natDegree_sub_le p p').trans (max_le hp.1 hp'.1), fun j => ?_⟩
  rw [coeff_sub]
  have := abelian_heights_le_lem_870 (p.coeff j) (p'.coeff j)
  have h1 := hp.2 j
  have h2 := hp'.2 j
  push_cast
  nlinarith

theorem artin_galois_prop_lem_1104 {p p' : F[X]} {n n' c c' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : ArtinGaloisNs1618 n (c * A) p) (hp' : ArtinGaloisNs1618 n' (c' * A) p') :
    ArtinGaloisNs1618 (n + n') ((((n + n' + 1) * (c + c' + 1) : ℕ) : ℝ) * A) (p * p') := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1), fun j => ?_⟩
  by_cases hj : n + n' < j
  · rw [coeff_eq_zero_of_natDegree_lt
      (natDegree_mul_le.trans (Nat.add_le_add hp.1 hp'.1) |>.trans_lt hj), mvpoly_poly_sum_ne_zero_lem_2]
    positivity
  rw [not_lt] at hj
  rw [coeff_mul]
  refine (card_sum_le_lem_176 _ _ (c := c + c') hA fun x _ => ?_).trans ?_
  · refine (log_height_le_lem_132 _ _).trans ?_
    have := hp.2 x.1
    have := hp'.2 x.2
    push_cast
    linarith
  · rw [Finset.Nat.card_antidiagonal]
    gcongr

theorem deriv_prop_lem_62 {p : F[X]} {n c : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : ArtinGaloisNs1618 n (c * A) p) : ArtinGaloisNs1618 n (((n * (c + 1) : ℕ) : ℝ) * A) (derivative p) := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ A := by linarith
  refine ⟨natDegree_derivative_le p |>.trans (Nat.sub_le _ _ |>.trans hp.1), fun j => ?_⟩
  rw [coeff_derivative]
  by_cases hj : n < j + 1
  · rw [coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt hj), zero_mul, mvpoly_poly_sum_ne_zero_lem_2]
    positivity
  rw [not_lt] at hj
  have hsum : p.coeff (j + 1) * ((j : F) + 1) = ∑ _i ∈ Finset.range (j + 1), p.coeff (j + 1) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hsum]
  refine (card_sum_le_lem_176 _ _ hA fun _ _ => hp.2 (j + 1)).trans ?_
  rw [Finset.card_range]
  gcongr



omit [NumberField F] in
theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {Q : F[X]} (hQ : Q ≠ 0) : aeval x Q ≠ 0 := by
  classical
  intro h
  have := hb (fun a => if a = ⟨0, hM⟩ then Q else 0) (by simp [apply_ite (aeval x), h])
    ⟨0, hM⟩
  simp only [↓reduceIte] at this
  exact hQ this

omit [NumberField F] in
theorem sum_eq_lem_1348 (x : K) {M : ℕ} (b : Fin M → K) {ι : Type} [Fintype ι]
    (v : ι → K) (Q : F[X]) (E : ι → Fin M → Fin M → F[X])
    (h_zmod_eq_hyp_14 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (C' : Fin M → ι → F[X]) :
    aeval x Q * ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ a, aeval x (∑ l, ∑ i, C' l i * E i l a) * b a := by
  have h1 : ∀ l i, aeval x Q * (aeval x (C' l i) * b l * v i) =
      ∑ a, aeval x (C' l i * E i l a) * b a := by
    intro l i
    rw [show aeval x Q * (aeval x (C' l i) * b l * v i) =
      aeval x (C' l i) * (aeval x Q * (b l * v i)) by ring, h_zmod_eq_hyp_14, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  simp_rw [Finset.mul_sum, h1, map_sum, Finset.sum_mul]
  calc ∑ l, ∑ i, ∑ a, aeval x (C' l i * E i l a) * b a
      = ∑ l, ∑ a, ∑ i, aeval x (C' l i * E i l a) * b a :=
        Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

omit [NumberField F] in
theorem ideal_submodule_iff_lem_10 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0)
    {ι : Type} [Fintype ι] (v : ι → K) (f : K) (Q : F[X]) (hQx : aeval x Q ≠ 0)
    (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X])
    (h_zmod_eq_hyp_14 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_hyp_36754 : aeval x Q * f = ∑ a, aeval x (R a) * b a) (C' : Fin M → ι → F[X]) :
    f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i ↔ ∀ a, ∑ l, ∑ i, C' l i * E i l a = R a := by
  rw [← mul_right_inj' hQx, h_step_hyp_36754, sum_eq_lem_1348 x b v Q E h_zmod_eq_hyp_14 C']
  constructor
  · intro h a
    have h0 : ∑ a, aeval x (R a - ∑ l, ∑ i, C' l i * E i l a) * b a = 0 := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
    exact (sub_eq_zero.mp (hb _ h0 a)).symm
  · intro h
    simp only [h]

omit [NumberField F] in
theorem artin_galois_prop_of_nat_deg_sum_lem_2 (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (core_arithmetic_eq_lem_15176 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_ne_zero_hyp_604 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n : ℕ)
    (hQ : Q.natDegree ≤ n) (hE : ∀ i l a, (E i l a).natDegree ≤ n)
    (hR : ∀ a, (R a).natDegree ≤ n)
    (h_zmod_eq_hyp_14 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_hyp_36754 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ∃ C' : Fin M → ι → F[X], (∀ l i, (C' l i).natDegree ≤ 2 * n) ∧
      f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
  classical
  classical
  obtain ⟨C0, val_fld_5594⟩ := hf
  have hQx := polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 x b hb hM h_ne_zero_hyp_604
  set U : Fin M → ι → F[X] := fun l i => C0 l i / Q with hU
  set CombinatoricsGraphNs470 : Fin M → ι → F[X] := fun l i => C0 l i % Q with h_le_hyp_14146
  set W : Fin M → F[X] := fun a => ∑ l, ∑ i, U l i * E i l a with hW
  set C' : Fin M → ι → F[X] := fun l i => CombinatoricsGraphNs470 l i + if i = i₀ then W l else 0 with hC'
  have h1 : ∑ l, ∑ i, aeval x (C0 l i) * b l * v i = ∑ l, ∑ i, aeval x (CombinatoricsGraphNs470 l i) * b l * v i +
      aeval x Q * ∑ l, ∑ i, aeval x (U l i) * b l * v i := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← EuclideanDomain.div_add_mod (C0 l i) Q]
    simp only [hU, h_le_hyp_14146, map_add, map_mul]
    ring
  rw [sum_eq_lem_1348 x b v Q E h_zmod_eq_hyp_14 U] at h1
  have h2 : ∑ l, ∑ i, aeval x (C' l i) * b l * v i =
      ∑ l, ∑ i, aeval x (CombinatoricsGraphNs470 l i) * b l * v i + ∑ a, aeval x (W a) * b a := by
    simp only [hC', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval x), map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, core_arithmetic_eq_lem_15176, mul_one]
  have h_step_hyp_46910 : f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i := by
    rw [h2, val_fld_5594, h1]
  refine ⟨C', fun l i => ?_, h_step_hyp_46910⟩
  have h_step_hyp_5578 : ∀ l i, (CombinatoricsGraphNs470 l i).natDegree ≤ n := by
    intro l i
    by_cases h_step_hyp_19510 : Q.natDegree = 0
    · have hunit : IsUnit Q := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree h_ne_zero_hyp_604, h_step_hyp_19510]
        rfl
      simp only [h_le_hyp_14146, EuclideanDomain.mod_eq_zero.mpr (hunit.dvd), natDegree_zero, zero_le]
    · exact (Polynomial.natDegree_mod_lt _ h_step_hyp_19510).le.trans hQ
  by_cases hi : i = i₀
  swap
  · simp only [hC', hi, ite_false, add_zero]
    exact (h_step_hyp_5578 l i).trans (by omega)
  subst hi
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := (ideal_submodule_iff_lem_10 x b hb v f Q hQx E R h_zmod_eq_hyp_14 h_step_hyp_36754 C').1 h_step_hyp_46910 l
  have h_step_hyp_4904 : ∀ l' a, E i l' a = if a = l' then Q else 0 := by
    intro l' a
    have h0 : ∑ a, aeval x (E i l' a - if a = l' then Q else 0) * b a = 0 := by
      have := h_zmod_eq_hyp_14 i l'
      rw [core_arithmetic_eq_lem_15176, mul_one] at this
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← this, apply_ite (aeval x), ite_mul,
        zero_mul, map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
    exact sub_eq_zero.mp (hb _ h0 a)
  have hsplit : ∀ l', ∑ i', C' l' i' * E i' l' l =
      C' l' i * E i l' l + ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l := by
    intro l'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [hsplit, Finset.sum_add_distrib, h_step_hyp_4904, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at matrix_linear_eq_of_mvpoly_poly_lem_444
  have h_det_ne_zero_hyp_2 := eq_sub_of_add_eq matrix_linear_eq_of_mvpoly_poly_lem_444
  have hdvd : C' l i ∣ R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l :=
    ⟨Q, h_det_ne_zero_hyp_2.symm⟩
  by_cases hz : R l - ∑ l', ∑ i' ∈ Finset.univ.erase i, C' l' i' * E i' l' l = 0
  · rw [hz] at h_det_ne_zero_hyp_2
    rcases mul_eq_zero.mp h_det_ne_zero_hyp_2 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · exact absurd h h_ne_zero_hyp_604
  refine (Polynomial.natDegree_le_of_dvd hdvd hz).trans ?_
  refine (natDegree_sub_le _ _).trans (max_le ((hR l).trans (by omega)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun l' _ => natDegree_sum_le_of_forall_le _ _
    fun i' hi' => ?_
  have hi'' : i' ≠ i := Finset.ne_of_mem_erase hi'
  refine (natDegree_mul_le).trans ?_
  simp only [hC', hi'', ite_false, add_zero]
  have := h_step_hyp_5578 l' i'
  have := hE i' l' l
  omega

omit [NumberField F] in
theorem coeff_prop_of_sum_lem_2 {M N : ℕ} {ι : Type} [Fintype ι]
    (E : ι → Fin M → Fin M → F[X]) (z : Fin M × ι × Fin N → F) (a : Fin M) (e : ℕ) :
    (∑ l, ∑ i, (∑ j : Fin N, C (z (l, i, j)) * X ^ (j : ℕ)) * E i l a).coeff e =
      ∑ s : Fin M × ι × Fin N, (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 a).coeff e * z s := by
  simp only [Finset.sum_mul, finsetSum_coeff, Fintype.sum_prod_type, mul_assoc, coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [NumberField F] in
theorem coeff_prop_of_nat_deg_sum_lem {N : ℕ} (p : F[X]) (hp : p.natDegree < N) :
    p = ∑ j : Fin N, C (p.coeff j) * X ^ (j : ℕ) := by
  conv_lhs => rw [p.as_sum_range' N hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j) N]
  simp only [C_mul_X_pow_eq_monomial]

omit [NumberField F] in
theorem nat_deg_sum_le_lem_16 {N : ℕ} (w : Fin N → F) :
    (∑ j : Fin N, C (w j) * X ^ (j : ℕ)).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)

theorem coeff_sum_le_lem_4 {N : ℕ} (w : Fin N → F) {B : ℝ} (hB : 0 ≤ B)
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

theorem abs_mem_of_submodule_matrix_lem (hS : MatrixStruct74) (x : K) {M : ℕ} (b : Fin M → K)
    (hb : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0) (hM : 0 < M)
    {ι : Type} [Fintype ι] (v : ι → K) (i₀ : ι) (core_arithmetic_eq_lem_15176 : v i₀ = 1) (f : K)
    (Q : F[X]) (h_ne_zero_hyp_604 : Q ≠ 0) (E : ι → Fin M → Fin M → F[X]) (R : Fin M → F[X]) (n c : ℕ) (A : ℝ)
    (hA : 1 ≤ A) (hQ : ArtinGaloisNs1618 n (c * A) Q) (hE : ∀ i l a, ArtinGaloisNs1618 n (c * A) (E i l a))
    (hR : ∀ a, ArtinGaloisNs1618 n (c * A) (R a))
    (h_zmod_eq_hyp_14 : ∀ i l, aeval x Q * (b l * v i) = ∑ a, aeval x (E i l a) * b a)
    (h_step_hyp_36754 : aeval x Q * f = ∑ a, aeval x (R a) * b a)
    (hf : ∃ C' : Fin M → ι → F[X], f = ∑ l, ∑ i, aeval x (C' l i) * b l * v i) :
    ArtinGaloisNs3166 F x b (2 * n)
      ((((M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) ^
        (M * (3 * n + 1) + M * Fintype.card ι * (2 * n + 1) + 2) : ℕ) : ℝ) * (1 + c * A)) v f := by
  classical
  have hQx := polynomial_rings_ne_zero_of_mvpoly_poly_lem_110 x b hb hM h_ne_zero_hyp_604
  obtain ⟨C', IsPolyCoeffNatDegLePred6, hC'⟩ := artin_galois_prop_of_nat_deg_sum_lem_2 x b hb hM v i₀ core_arithmetic_eq_lem_15176 f Q h_ne_zero_hyp_604 E R n hQ.1
    (fun i l a => (hE i l a).1) (fun a => (hR a).1) h_zmod_eq_hyp_14 h_step_hyp_36754 hf
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := (ideal_submodule_iff_lem_10 x b hb v f Q hQx E R h_zmod_eq_hyp_14 h_step_hyp_36754 C').1 hC'
  have h_mem_hyp_3966 : Fintype.card (Fin M × Fin (3 * n + 1)) = M * (3 * n + 1) := by simp
  have h_step_hyp_17692 : Fintype.card (Fin M × ι × Fin (2 * n + 1)) = M * Fintype.card ι * (2 * n + 1) := by
    simp [mul_assoc]
  set combinatoricsGraphDef_556 := Fintype.equivFinOfCardEq h_mem_hyp_3966
  set h_step_hyp_43616 := Fintype.equivFinOfCardEq h_step_hyp_17692
  let h_eq_hyp_3282 : Matrix (Fin (M * (3 * n + 1))) (Fin (M * Fintype.card ι * (2 * n + 1))) F :=
    Matrix.of fun r s => (X ^ ((h_step_hyp_43616.symm s).2.2 : ℕ) *
      E (h_step_hyp_43616.symm s).2.1 (h_step_hyp_43616.symm s).1 (combinatoricsGraphDef_556.symm r).1).coeff (combinatoricsGraphDef_556.symm r).2
  let h_step_hyp_46806 : Fin (M * (3 * n + 1)) → F := fun r => (R (combinatoricsGraphDef_556.symm r).1).coeff (combinatoricsGraphDef_556.symm r).2
  have hmul : ∀ (w : Fin M × ι × Fin (2 * n + 1) → F) r,
      h_eq_hyp_3282.mulVec (fun s => w (h_step_hyp_43616.symm s)) r = (∑ l, ∑ i, (∑ j : Fin (2 * n + 1),
        C (w (l, i, j)) * X ^ (j : ℕ)) * E i l (combinatoricsGraphDef_556.symm r).1).coeff (combinatoricsGraphDef_556.symm r).2 := by
    intro w r
    rw [coeff_prop_of_sum_lem_2]
    simp only [Matrix.mulVec, dotProduct, h_eq_hyp_3282, Matrix.of_apply]
    exact Equiv.sum_comp h_step_hyp_43616.symm
      (fun s => (X ^ (s.2.2 : ℕ) * E s.2.1 s.1 (combinatoricsGraphDef_556.symm r).1).coeff (combinatoricsGraphDef_556.symm r).2 * w s)
  have h_sum_hyp_28 : ∀ l i, ∑ j : Fin (2 * n + 1), C ((C' l i).coeff j) * X ^ (j : ℕ) = C' l i :=
    fun l i => (coeff_prop_of_nat_deg_sum_lem _ (by have := IsPolyCoeffNatDegLePred6 l i; omega)).symm
  have h_exists_hyp_340 : ∃ w, h_eq_hyp_3282.mulVec w = h_step_hyp_46806 := by
    refine ⟨fun s => (C' (h_step_hyp_43616.symm s).1 (h_step_hyp_43616.symm s).2.1).coeff (h_step_hyp_43616.symm s).2.2, funext fun r => ?_⟩
    have := hmul (fun s => (C' s.1 s.2.1).coeff s.2.2) r
    simp only [h_sum_hyp_28, matrix_linear_eq_of_mvpoly_poly_lem_444] at this
    exact this
  have h_step_hyp_1538 : ∀ r s, ht (h_eq_hyp_3282 r s) ≤ c * A := by
    intro r s
    simp only [h_eq_hyp_3282, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact (hE _ _ _).2 _
    · rw [mvpoly_poly_sum_ne_zero_lem_2]; positivity
  have h_step_hyp_46628 : ∀ r, ht (h_step_hyp_46806 r) ≤ c * A := fun r => (hR _).2 _
  obtain ⟨w, hw, h_step_hyp_18508⟩ := hS F _ _ h_eq_hyp_3282 h_step_hyp_46806 (c * A) (by positivity) h_step_hyp_1538 h_step_hyp_46628 h_exists_hyp_340
  set z : Fin M × ι × Fin (2 * n + 1) → F := fun s => w (h_step_hyp_43616 s) with hz
  have hzw : (fun s => z (h_step_hyp_43616.symm s)) = w := funext fun s => by simp [z]
  have hPdeg : ∀ l i, (∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ)).natDegree ≤ 2 * n :=
    fun l i => (nat_deg_sum_le_lem_16 _).trans (by omega)
  refine ⟨fun l i => ∑ j : Fin (2 * n + 1), C (z (l, i, j)) * X ^ (j : ℕ),
    fun l i => ⟨hPdeg l i, fun k => ?_⟩, ?_⟩
  · refine coeff_sum_le_lem_4 _ (by positivity) (fun j => ?_) k
    refine (h_step_hyp_18508 _).trans (le_of_eq ?_)
    push_cast
    ring
  · rw [ideal_submodule_iff_lem_10 x b hb v f Q hQx E R h_zmod_eq_hyp_14 h_step_hyp_36754]
    intro a
    ext k
    by_cases hk : k < 3 * n + 1
    · have := congrFun hw (combinatoricsGraphDef_556 (a, ⟨k, hk⟩))
      rw [← hzw, hmul] at this
      simpa [h_step_hyp_46806] using this
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt]
      · have := (hR a).1
        omega
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun l _ =>
          natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
            (add_le_add (hPdeg l i) (hE i l a).1)) ?_
        omega

end ArtinGaloisNs1996

end Corollaries.Curves.ArtinGaloisNs1512
