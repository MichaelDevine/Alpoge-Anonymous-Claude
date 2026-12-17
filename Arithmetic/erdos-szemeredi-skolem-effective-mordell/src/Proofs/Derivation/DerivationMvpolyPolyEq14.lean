import Proofs.Polynomial.PolyMatrixRingHom2
import Proofs.MvPolynomial.MvpolyPolyLocalization2
import Proofs.MvPolynomial.MvpolyPolyMatrixIff

noncomputable section
namespace aux_sym_5167.D
open Polynomial

variable {K : Type} [Field K]

theorem aux_sym_4573 (u : K[X][X]) (i : ℕ) : (aux_decl_179 u).coeff i = derivative (u.coeff i) := by
  simp only [aux_decl_179, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem eq_of_poly_lem_206 (u v : K[X][X]) : aux_decl_179 (u + v) = aux_decl_179 u + aux_decl_179 v := by
  ext1 i; simp [aux_sym_4573]

theorem eq_of_poly_lem_239 (c : K[X]) : aux_decl_179 (C c) = C (derivative c) := by
  ext1 i; rw [aux_sym_4573, coeff_C, coeff_C]; split_ifs <;> simp

theorem eq_of_poly_lem_228 (u : K[X][X]) : aux_decl_179 (u * X) = aux_decl_179 u * X := by
  ext1 i; rcases i with _ | i <;> simp [aux_sym_4573]

theorem eq_of_poly_lem_34 (u : K[X][X]) (c : K[X]) : aux_decl_179 (u * C c) = aux_decl_179 u * C c + u * C (derivative c) := by
  ext1 i; simp [aux_sym_4573, coeff_mul_C, derivative_mul]

theorem mvpoly_eq_lem_23 (F : AuxStruct153 K) : derivative (mvpolyPolyAevalDef_23 F) = mvpolyPolyAevalDef_23 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_23]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_23, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_23, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem mvpoly_eq_lem_36 (P : MvPolynomial (Fin 3) K) : derivative (mvpolyPolyAevalDef_21 P) = mvpolyPolyAevalDef_21 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_21]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_21, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_21, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem mvpoly_eq_lem_6 (P : MvPolynomial (Fin 3) K) : aux_decl_179 (mvpolyPolyAevalDef_21 P) = mvpolyPolyAevalDef_21 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_21, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, eq_of_poly_lem_239]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_21, map_add, eq_of_poly_lem_206] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_21, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_of_poly_lem_228, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, eq_of_poly_lem_34, hP]; ring

theorem mvpoly_coeff_eq_lem_25 (i : Fin 2) (G : (AuxStruct153 K)[X]) (n : ℕ) : (aux_sym_3308 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [aux_sym_3308, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem aux_eq_lem_7878 (G : (AuxStruct153 K)[X]) : derivative (aux_sym_3706 G) = aux_sym_3706 (derivative G) := by
  simp only [aux_sym_3706, derivative_map]

theorem aux_eq_lem_13355 (G : (AuxStruct153 K)[X]) : aux_sym_3706 (aux_sym_3308 1 G) = aux_decl_179 (aux_sym_3706 G) := by
  ext1 n; rw [coeff_eq_lem_86, aux_sym_4573, coeff_eq_lem_86, mvpoly_coeff_eq_lem_25, mvpoly_eq_lem_23]

theorem coeff_eq_of_poly_lem_61 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem mvpoly_lem_129 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    C (MvPolynomial.X 0) * aux_sym_3308 0 G + C (MvPolynomial.X 1) * aux_sym_3308 1 G + C (a : AuxStruct153 K) * (X * derivative G) =
      C ((a * N : ℕ) : AuxStruct153 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_25, coeff_eq_of_poly_lem_61]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : AuxStruct153 K) + (a : AuxStruct153 K) * n = ((a * N : ℕ) : AuxStruct153 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem poly_lem_160 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    aux_sym_3706 (aux_sym_3308 0 G) + C X * aux_decl_179 (aux_sym_3706 G) + C (a : K[X]) * (X * derivative (aux_sym_3706 G)) =
      C ((a * N : ℕ) : K[X]) * aux_sym_3706 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (mvpoly_lem_129 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← aux_eq_lem_13355]
  simpa [aux_sym_3706] using e

private theorem mvpoly_eq_of_ring_hom_lem_20 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_53 G) = mvpolyEvalDef_53 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyEvalDef_53, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem aux_eq_lem_13027 (G : (AuxStruct153 K)[X]) : mvpolyPolyAevalDef_21 (mvpolyEvalDef_53 G) = aux_sym_3706 G := by
  rw [mvpolyPolyAevalDef_21, mvpolyEvalDef_53, aux_sym_3706, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem aux_lem_17237 (a : ℕ) (n : ℤ) : aux_sym_7418 a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem aux_sym_7558 (a : ℕ) : aux_sym_7418 a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem aux_iff_lem_1556 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    aux_sym_7418 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem poly_lem_94 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (c : K[X]) : aux_sym_7418 a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem aux_lem_13047 (h0 : auxDef_5949) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, aux_sym_7418 a n (f i)) : aux_sym_7418 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (aux_sym_7418 a n) (fun u v hu aux_sym_6589 => ((h0 K a).2.1 n u v hu aux_sym_6589).1) (aux_lem_17237 a n) hf

theorem aux_lem_27786 (h0 : auxDef_5949) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_7418 a n u) (k : ℕ) : aux_sym_7418 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using aux_sym_7558 (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem aux_lem_2597 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : aux_sym_7418 a (a * N) (aux_sym_3706 G) := by
  intro i hi
  rw [coeff_eq_lem_86] at hi ⊢
  by_cases aux_sym_11024 : i ≤ N
  · have h1 := poly_le_lem_115 (hG.hom i aux_sym_11024)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
    have h3 : ((mvpolyPolyAevalDef_23 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [mvpolyPolyAevalDef_23])).elim

theorem coeff_sum_eq_of_mvpoly_lem_71 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyAevalDef_21 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyAevalDef_21, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem of_mvpoly_lem_283 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (aux_sym_9490 a) e) :
    aux_sym_7418 a e (mvpolyPolyAevalDef_21 P) := by
  rw [aux_iff_lem_1556]
  intro i j hij
  rw [coeff_sum_eq_of_mvpoly_lem_71, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, aux_sym_9490] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def polyFinsetCoeffDef_6 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem poly_norm_lem_2 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - polyFinsetCoeffDef_6 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_step_34840 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have aux_sym_8921 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, aux_sym_8921, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at h_step_34840
  have hb : AdjoinRoot.mk G (polyFinsetCoeffDef_6 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [polyFinsetCoeffDef_6, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_step_34840

theorem of_poly_lem_270 (h0 : auxDef_5949) (h_step_51736 : polyCoeffDef_57) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (aux_sym_8921 : G.natDegree = N)
    (hN : 1 ≤ N) (hw : aux_sym_7418 a (a * N) G) : aux_sym_7418 a (a * (N - 1) * (N - 1)) (polyFinsetCoeffDef_6 G hG) := by
  have hw' : aux_sym_7418 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : aux_sym_7418 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine aux_lem_13047 h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, aux_sym_8921] at hk
  have hc := poly_lem_94 (aux_lem_27786 h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := h_step_51736 K a N (a * (N - 1)) G (derivative G) hG aux_sym_8921 hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem aux_lem_6959 (n : ℕ) : ((n : AuxStruct153 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem coeff_lem_54 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (aux_lem_6959 (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_59 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mvpoly_coeff_eq_lem_9 (G : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K) (i : ℕ) :
    (aux_sym_9992 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : AuxStruct153 K) + 1)) := by
  simp [aux_sym_9992, mvpoly_coeff_eq_lem_25, coeff_derivative]

theorem coeff_eq_zero_lem_30 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (α β : K) (lam : AuxStruct153 K) {i : ℕ}
    (hi : N ≤ i) : (aux_sym_9992 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [mvpoly_coeff_eq_lem_9, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem coeff_lem_56 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (ha : 1 ≤ a) (α β : K)
    {lam : AuxStruct153 K} (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((aux_sym_9992 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have aux_sym_7858 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 aux_sym_7858
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have aux_sym_9222 := aux_sym_6910.mul ((hG.hom (i + 1) hi).mul (aux_lem_6959 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at aux_sym_9222
    rw [mvpoly_coeff_eq_lem_9]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at aux_sym_9222
    exact (t1.add t2).add aux_sym_9222
  · rw [coeff_eq_zero_lem_30 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_52 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (ha : 1 ≤ a) (α β : K) (lam : AuxStruct153 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (aux_sym_9992 G α β lam).coeff i = 0 := by
  refine coeff_eq_zero_lem_30 hG α β lam (not_lt.mp fun h => ?_)
  have aux_sym_7858 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at aux_sym_7858
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem aux_eq_lem_9164 (G : (AuxStruct153 K)[X]) (α β : K) (lam : AuxStruct153 K) :
    aux_sym_3706 (aux_sym_9992 G α β lam) = C (C α) * aux_sym_3706 (aux_sym_3308 0 G) + C (C β) * aux_decl_179 (aux_sym_3706 G) + C (mvpolyPolyAevalDef_23 lam) * derivative (aux_sym_3706 G) := by
  rw [← aux_eq_lem_13355, aux_eq_lem_7878]
  simp [aux_sym_9992, aux_sym_3706, mvpolyPolyAevalDef_23, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem of_coeff_lem_20 (h0 : auxDef_5949) (h_step_51736 : polyCoeffDef_57)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (AuxStruct153 K)[X]}, AuxNs781 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (aux_sym_81 G H).IsHomogeneous (N * w)) : wittMvpolyPolyDef := by
  intro p _ K _ _ _ a N aux_sym_5668 C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := poly_lem_45 hF
  have aux_sym_8921 := poly_eq_lem_105 hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (coeff_lem_54 hF) (fun i hi => coeff_eq_zero_lem_59 hF hi)
  have hΦ := hres hF (coeff_lem_56 hF ha α β hd.aux_sym_6910) (fun i hi => coeff_eq_zero_lem_52 hF ha α β lam hi)
  have hnorm : mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))
        (derivative (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) := by
    rw [aux_eq_lem_7878]; exact norm_of_poly_ring_hom_lem_2 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_step_43949 : (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))).natDegree =
      a * N * (N - 1) := by
    rw [poly_eq_of_mvpoly_eval_lem_2 hD hL.aux_sym_7647]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨polyFinsetCoeffDef_6 _ hm, ?_⟩
  refine ⟨ha, hN2, hm, aux_sym_8921, aux_lem_2597 hF, aux_lem_18249 hF hd.aux_sym_4779, hnorm, h_step_43949,
    of_poly_lem_270 h0 h_step_51736 hm aux_sym_8921 (by omega) (aux_lem_2597 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact poly_norm_lem_2 _ hm
  · have := of_mvpoly_lem_283 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : mvpolyPolyAevalDef_21 (MvPolynomial.pderiv 1 (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) =
        derivative (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) := by rw [← mvpoly_eq_lem_36, aux_eq_lem_13027]
    have h2 := aux_eq_lem_13027 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))
    have h3 : mvpolyPolyAevalDef_21 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvpolyPolyAevalDef_21]
    rw [mvpoly_eq_lem_36, hL.aux_sym_9486 1, mvpoly_eq_of_ring_hom_lem_20]
    simp only [mvpolyPolyAevalDef_21] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvpolyPolyAevalDef_21 (MvPolynomial.pderiv 2 (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) =
        aux_decl_179 (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) := by rw [← mvpoly_eq_lem_6, aux_eq_lem_13027]
    have h2 := aux_eq_lem_13027 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))
    have h3 : mvpolyPolyAevalDef_21 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [mvpolyPolyAevalDef_21]
    rw [mvpoly_eq_lem_6, hL.aux_sym_9486 2, mvpoly_eq_of_ring_hom_lem_20]
    simp only [mvpolyPolyAevalDef_21] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, aux_sym_5862]
  · refine ⟨C (mvpolyPolyAevalDef_23 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ h_step_43071 => ?_⟩
    have key : AdjoinRoot.mk (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))
        ((C (mvpolyPolyAevalDef_23 lam) - C (C ((a : K) * α)) * X) * derivative (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) +
          C (C β - C α * X) * aux_decl_179 (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) =
        AdjoinRoot.mk (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) (aux_sym_3706 (aux_sym_9992 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := poly_lem_160 hF
      rw [aux_eq_lem_9164]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (aux_sym_9992 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))
          (aux_sym_3706 (aux_sym_9992 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) α β lam))) :=
      norm_of_poly_ring_hom_lem_2 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_step_43071
    have hD0 : mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at h_step_43949; omega
    have h_step_51736 : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (aux_sym_2222 h.natDegree h) (poly_lem_17 hD hΔ) (poly_lem_17 hΦ h_step_43071)
    rwa [mvpoly_poly_eq_lem_21 h_step_51736] at this

theorem aux_lem_22017 (h0 : auxDef_5949) (h_step_51736 : polyCoeffDef_57) : wittMvpolyPolyDef :=
  of_coeff_lem_20 h0 h_step_51736 fun hG hH h_step_47210 => of_coeff_lem_3 hG hH h_step_47210

end aux_sym_5167.D
