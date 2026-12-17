import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly123

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs1290
open Polynomial

variable {R : Type} [CommRing R]

def mvpolyPolyCoeffDef_13 (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def aux_sym_378 (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def aux_decl_195 (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, aux_sym_378 a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * aux_sym_378 a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * aux_decl_195 a c (d 0) * X ^ d 1

def aux_sym_4519 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem aux_eq_lem_5662 (a c : R) (p : ℕ) : aux_decl_195 a c p * C (C a * X) + (C (C c) * X) ^ p = aux_sym_378 a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem aux_le_lem_2215 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def aux_sym_3977 (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem aux_sym_3977.aux_decl_350 {A : R[X][X]} {e : ℕ} (h : aux_sym_3977 A e) : aux_sym_953 A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem aux_sym_3977.mono {A : R[X][X]} {e f : ℕ} (h : aux_sym_3977 A e) (he : e ≤ f) : aux_sym_3977 A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem aux_sym_6722 (e : ℕ) : aux_sym_3977 (0 : R[X][X]) e := fun j ↦ by simp

theorem aux_sym_3977.add {A B : R[X][X]} {e : ℕ} (ha : aux_sym_3977 A e) (hb : aux_sym_3977 B e) : aux_sym_3977 (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem aux_sym_3977.mul {A B : R[X][X]} {e f : ℕ} (ha : aux_sym_3977 A e) (hb : aux_sym_3977 B f) : aux_sym_3977 (A * B) (e + f) := fun j ↦ by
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

theorem of_poly_lem_132 (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : aux_sym_3977 (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem poly_lem_95 : aux_sym_3977 (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem aux_sym_3977.pow {A : R[X][X]} {e : ℕ} (ha : aux_sym_3977 A e) (n : ℕ) : aux_sym_3977 (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact of_poly_lem_132 _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem aux_sym_3977.aux_sym_39 {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, aux_sym_3977 (F i) e) :
    aux_sym_3977 (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ aux_sym_3977 A e) (fun _ _ ha hb ↦ ha.add hb) (aux_sym_6722 e) h

theorem poly_le_lem_187 (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem poly_lem_82 (c : R) : aux_sym_3977 (C (C c) * X : R[X][X]) 1 := by
  have h := (of_poly_lem_132 (C c) (e := 0) (natDegree_C c).le).mul poly_lem_95
  rwa [zero_add] at h

theorem aux_lem_10905 (a c : R) : aux_sym_3977 (aux_sym_378 a c) 1 :=
  (of_poly_lem_132 _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (poly_lem_82 c)

theorem aux_lem_2231 (a c : R) (p : ℕ) : aux_sym_3977 (aux_decl_195 a c p) (p - 1) :=
  aux_sym_3977.aux_sym_39 _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((aux_lem_10905 a c).pow i).mul ((poly_lem_82 c).pow (p - 1 - i))).mono (by omega)

theorem of_mvpoly_lem_377 (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    aux_sym_953 (aux_sym_4519 G N a c) N := by
  refine aux_sym_3977.aux_decl_350 (aux_sym_3977.add ?_ (aux_sym_3977.aux_sym_39 _ _ fun d hd ↦ ?_))
  · have h := (poly_lem_95 (R := R)).pow N
    rwa [mul_one] at h
  · have hs := aux_le_lem_2215 hG hd
    unfold term
    split_ifs with h
    · exact (((of_poly_lem_132 _ (natDegree_C _).le).mul ((aux_lem_10905 a c).pow _)).mul (poly_lem_95.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show aux_decl_195 a c 0 = 0 by simp [aux_decl_195], mul_zero, zero_mul]
        exact aux_sym_6722 N
      · exact (((of_poly_lem_132 _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (aux_lem_2231 a c _)).mul
          (poly_lem_95.pow _)).mono (by omega)

theorem poly_le_lem_183 (a c : R) : (aux_sym_378 a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (poly_le_lem_187 _))

theorem poly_le_lem_147 (a c : R) (p : ℕ) : (aux_decl_195 a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (poly_le_lem_183 a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (poly_le_lem_187 (C c))
    exact natDegree_mul_le.trans (by omega)

theorem poly_eq_of_mvpoly_lem_5 [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (aux_sym_4519 G N a c).Monic ∧ (aux_sym_4519 G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := aux_le_lem_2215 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (poly_le_lem_183 a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := aux_sym_378 a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show aux_decl_195 a c 0 = 0 by simp [aux_decl_195], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := poly_le_lem_147 a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := aux_decl_195 a c (d 0)))
          omega
  have aux_sym_8921 : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add aux_sym_8921, ?_⟩
  rw [aux_sym_4519, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem mvpoly_ring_hom_eq_lem_17 {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((mvpolyPolyCoeffDef_13 G N).eval c) * (aux_sym_4519 G N ((mvpolyPolyCoeffDef_13 G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((mvpolyPolyCoeffDef_13 G N).eval c) * y)
      = φ ((mvpolyPolyCoeffDef_13 G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (mvpolyPolyCoeffDef_13 G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with aux_sym_398
  change A * ev (aux_sym_4519 G N a c) = _
  have h_step_27643 : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have h_step_31711 : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, h_step_27643, hX]
  have aux_sym_8385 : ev (aux_sym_378 a c) = A * (t + φ c * y) := by
    rw [aux_sym_378, map_add, hCX, h_step_31711]
    ring
  have htail : ∀ p, ev (aux_decl_195 a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (aux_eq_lem_5662 a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, h_step_31711, aux_sym_8385] at h
    linear_combination h
  have h_step_12338 : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := aux_le_lem_2215 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, aux_sym_8385, h_step_27643, hX, map_mul, map_pow]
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
    rw [hA, ha, mvpolyPolyCoeffDef_13, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_step_22868 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (aux_sym_4519 G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [aux_sym_4519, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl h_step_12338]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, h_step_22868]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end aux_sym_5167.AuxNs4750.AuxNs1290
