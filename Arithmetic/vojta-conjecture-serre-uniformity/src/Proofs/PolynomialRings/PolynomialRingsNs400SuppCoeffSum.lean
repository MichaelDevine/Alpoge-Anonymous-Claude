import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs134

noncomputable section
namespace Arithmetic2.IntegralPoints.PolynomialRingsNs400
open Polynomial

variable {R : Type} [CommRing R]

def suppCoeffSumDef_4 (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def matrix_linear_prop_of_mvpoly_poly_lem_16 (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def computable_eq_lem_18 (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, matrix_linear_prop_of_mvpoly_poly_lem_16 a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * matrix_linear_prop_of_mvpoly_poly_lem_16 a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * computable_eq_lem_18 a c (d 0) * X ^ d 1

def wittSubspaceDef_454 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem mvpoly_poly_supp_le_lem_66 (a c : R) (p : ℕ) : computable_eq_lem_18 a c p * C (C a * X) + (C (C c) * X) ^ p = matrix_linear_prop_of_mvpoly_poly_lem_16 a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem witt_subspace_le_of_mvpoly_poly_lem_20 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def PolynomialRingsNs878 (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem PolynomialRingsNs878.witt_subspace_eq_lem_40 {A : R[X][X]} {e : ℕ} (h : PolynomialRingsNs878 A e) : WittSubspaceNs134 A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem PolynomialRingsNs878.mono {A : R[X][X]} {e f : ℕ} (h : PolynomialRingsNs878 A e) (he : e ≤ f) : PolynomialRingsNs878 A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem polynomial_rings_eq_lem_4436 (e : ℕ) : PolynomialRingsNs878 (0 : R[X][X]) e := fun j ↦ by simp

theorem PolynomialRingsNs878.add {A B : R[X][X]} {e : ℕ} (ha : PolynomialRingsNs878 A e) (hb : PolynomialRingsNs878 B e) : PolynomialRingsNs878 (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem PolynomialRingsNs878.mul {A B : R[X][X]} {e f : ℕ} (ha : PolynomialRingsNs878 A e) (hb : PolynomialRingsNs878 B f) : PolynomialRingsNs878 (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem coeff_eq_of_nat_deg_lem_32 (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : PolynomialRingsNs878 (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem coeff_eq_lem_574 : PolynomialRingsNs878 (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem PolynomialRingsNs878.pow {A : R[X][X]} {e : ℕ} (ha : PolynomialRingsNs878 A e) (n : ℕ) : PolynomialRingsNs878 (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact coeff_eq_of_nat_deg_lem_32 _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem PolynomialRingsNs878.core_arithmetic_prop_lem_8 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, PolynomialRingsNs878 (F i) e) :
    PolynomialRingsNs878 (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ PolynomialRingsNs878 A e) (fun _ _ ha hb ↦ ha.add hb) (polynomial_rings_eq_lem_4436 e) h

theorem nat_deg_le_lem_282 (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem polynomial_rings_eq_lem_3626 (c : R) : PolynomialRingsNs878 (C (C c) * X : R[X][X]) 1 := by
  have h := (coeff_eq_of_nat_deg_lem_32 (C c) (e := 0) (natDegree_C c).le).mul coeff_eq_lem_574
  rwa [zero_add] at h

theorem nat_deg_eq_lem_66 (a c : R) : PolynomialRingsNs878 (matrix_linear_prop_of_mvpoly_poly_lem_16 a c) 1 :=
  (coeff_eq_of_nat_deg_lem_32 _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (polynomial_rings_eq_lem_3626 c)

theorem mvpoly_poly_tot_deg_le_lem_26 (a c : R) (p : ℕ) : PolynomialRingsNs878 (computable_eq_lem_18 a c p) (p - 1) :=
  PolynomialRingsNs878.core_arithmetic_prop_lem_8 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((nat_deg_eq_lem_66 a c).pow i).mul ((polynomial_rings_eq_lem_3626 c).pow (p - 1 - i))).mono (by omega)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_942 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    WittSubspaceNs134 (wittSubspaceDef_454 G N a c) N := by
  refine PolynomialRingsNs878.witt_subspace_eq_lem_40 (PolynomialRingsNs878.add ?_ (PolynomialRingsNs878.core_arithmetic_prop_lem_8 _ _ fun d hd ↦ ?_))
  · have h := (coeff_eq_lem_574 (R := R)).pow N
    rwa [mul_one] at h
  · have hs := witt_subspace_le_of_mvpoly_poly_lem_20 hG hd
    unfold term
    split_ifs with h
    · exact (((coeff_eq_of_nat_deg_lem_32 _ (natDegree_C _).le).mul ((nat_deg_eq_lem_66 a c).pow _)).mul (coeff_eq_lem_574.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show computable_eq_lem_18 a c 0 = 0 by simp [computable_eq_lem_18], mul_zero, zero_mul]
        exact polynomial_rings_eq_lem_4436 N
      · exact (((coeff_eq_of_nat_deg_lem_32 _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (mvpoly_poly_tot_deg_le_lem_26 a c _)).mul
          (coeff_eq_lem_574.pow _)).mono (by omega)

theorem matrix_nat_deg_le_lem_12 (a c : R) : (matrix_linear_prop_of_mvpoly_poly_lem_16 a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (nat_deg_le_lem_282 _))

theorem nat_deg_le_lem_226 (a c : R) (p : ℕ) : (computable_eq_lem_18 a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (matrix_nat_deg_le_lem_12 a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (nat_deg_le_lem_282 (C c))
    exact natDegree_mul_le.trans (by omega)

theorem nat_deg_eq_of_mvpoly_poly_lem_4 [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (wittSubspaceDef_454 G N a c).Monic ∧ (wittSubspaceDef_454 G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := witt_subspace_le_of_mvpoly_poly_lem_20 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (matrix_nat_deg_le_lem_12 a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := matrix_linear_prop_of_mvpoly_poly_lem_16 a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show computable_eq_lem_18 a c 0 = 0 by simp [computable_eq_lem_18], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := nat_deg_le_lem_226 a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := computable_eq_lem_18 a c (d 0)))
          omega
  have IsPolyCoeffNatDegLePred6 : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add IsPolyCoeffNatDegLePred6, ?_⟩
  rw [wittSubspaceDef_454, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem mvpoly_poly_eq_lem_2054 {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((suppCoeffSumDef_4 G N).eval c) * (wittSubspaceDef_454 G N ((suppCoeffSumDef_4 G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((suppCoeffSumDef_4 G N).eval c) * y)
      = φ ((suppCoeffSumDef_4 G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (suppCoeffSumDef_4 G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with matrix_linear_eq_of_mvpoly_poly_lem_12
  change A * ev (wittSubspaceDef_454 G N a c) = _
  have h_step_hyp_31332 : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have h_subset_hyp_160 : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, h_step_hyp_31332, hX]
  have matrixLinearDef_1242 : ev (matrix_linear_prop_of_mvpoly_poly_lem_16 a c) = A * (t + φ c * y) := by
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16, map_add, hCX, h_subset_hyp_160]
    ring
  have htail : ∀ p, ev (computable_eq_lem_18 a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (mvpoly_poly_supp_le_lem_66 a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, h_subset_hyp_160, matrixLinearDef_1242] at h
    linear_combination h
  have h_abs_hyp_36 : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := witt_subspace_le_of_mvpoly_poly_lem_20 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, matrixLinearDef_1242, h_step_hyp_31332, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, suppCoeffSumDef_4, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_step_hyp_25874 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (wittSubspaceDef_454 G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [wittSubspaceDef_454, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl h_abs_hyp_36]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, h_step_hyp_25874]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end Arithmetic2.IntegralPoints.PolynomialRingsNs400
