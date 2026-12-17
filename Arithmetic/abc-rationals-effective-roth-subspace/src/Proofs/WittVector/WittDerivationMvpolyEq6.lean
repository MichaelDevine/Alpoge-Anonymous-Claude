import Proofs.MvPolynomial.MvpolyPolyLocalization9
import Proofs.MvPolynomial.MvpolyPolyMatrixIff6
import Proofs.Polynomial.PolyFinsetCoeff10
import Proofs.Polynomial.PolyMatrixDet35

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

variable {K : Type} [Field K]

theorem aux_sym_10403 (u : K[X][X]) (i : ℕ) : (polySumDef_37 u).coeff i = derivative (u.coeff i) := by
  simp only [polySumDef_37, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem eq_of_poly_lem_14 (u v : K[X][X]) : polySumDef_37 (u + v) = polySumDef_37 u + polySumDef_37 v := by
  ext1 i; simp [aux_sym_10403]

private theorem eq_of_poly_lem_74 (c : K[X]) : polySumDef_37 (C c) = C (derivative c) := by
  ext1 i; rw [aux_sym_10403, coeff_C, coeff_C]; split_ifs <;> simp

private theorem eq_of_poly_lem_301 (u : K[X][X]) : polySumDef_37 (u * X) = polySumDef_37 u * X := by
  ext1 i; rcases i with _ | i <;> simp [aux_sym_10403]

private theorem eq_of_poly_lem_221 (u : K[X][X]) (c : K[X]) :
    polySumDef_37 (u * C c) = polySumDef_37 u * C c + u * C (derivative c) := by
  ext1 i; simp [aux_sym_10403, coeff_mul_C, derivative_mul]

private theorem mvpoly_eq_lem_72 (F : aux_sym_5167.D.AuxStruct153 K) :
    derivative (mvpolyPolyAevalDef_6 F) = mvpolyPolyAevalDef_6 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef_6]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef_6, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef_6, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem mvpoly_eq_lem_58 (P : MvPolynomial (Fin 3) K) :
    derivative (mvpolyPolyAevalDef P) = mvpolyPolyAevalDef (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem mvpoly_eq_lem_54 (P : MvPolynomial (Fin 3) K) :
    polySumDef_37 (mvpolyPolyAevalDef P) = mvpolyPolyAevalDef (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyAevalDef, Polynomial.algebraMap_apply, eq_of_poly_lem_74]
  | add P Q hP hQ => simp only [mvpolyPolyAevalDef, map_add, eq_of_poly_lem_14] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyAevalDef, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, eq_of_poly_lem_301, hP]; ring
    · simp [MvPolynomial.pderiv_X, eq_of_poly_lem_221, hP]; ring

theorem mvpoly_coeff_eq_lem_12 (i : Fin 2) (G : (aux_sym_5167.D.AuxStruct153 K)[X]) (n : ℕ) : (aux_sym_5167.D.aux_sym_3308 i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [aux_sym_5167.D.aux_sym_3308, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem aux_eq_lem_11967 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) :
    derivative (aux_sym_3584 G) = aux_sym_3584 (derivative G) := by
  simp only [aux_sym_3584, derivative_map]

private theorem aux_eq_lem_500 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) :
    aux_sym_3584 (aux_sym_5167.D.aux_sym_3308 1 G) = polySumDef_37 (aux_sym_3584 G) := by
  ext1 n
  rw [coeff_lem_29, aux_sym_10403, coeff_lem_29, mvpoly_coeff_eq_lem_12,
    mvpoly_eq_lem_72]

private theorem coeff_eq_of_poly_lem_61 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem mvpoly_eq_lem_139 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]} (hG : aux_sym_5167.D.AuxNs781 a N G) :
    C (MvPolynomial.X 0) * aux_sym_5167.D.aux_sym_3308 0 G + C (MvPolynomial.X 1) * aux_sym_5167.D.aux_sym_3308 1 G +
      C (a : aux_sym_5167.D.AuxStruct153 K) * (X * derivative G) = C ((a * N : ℕ) : aux_sym_5167.D.AuxStruct153 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_12, coeff_eq_of_poly_lem_61]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : aux_sym_5167.D.AuxStruct153 K) + (a : aux_sym_5167.D.AuxStruct153 K) * n = ((a * N : ℕ) :
        aux_sym_5167.D.AuxStruct153 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem poly_lem_91 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) :
    aux_sym_3584 (aux_sym_5167.D.aux_sym_3308 0 G) + C X * polySumDef_37 (aux_sym_3584 G) +
      C (a : K[X]) * (X * derivative (aux_sym_3584 G)) =
      C ((a * N : ℕ) : K[X]) * aux_sym_3584 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (mvpoly_eq_lem_139 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← aux_eq_lem_500]
  simpa [aux_sym_3584] using e

private theorem mvpoly_eq_of_ring_hom_lem_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyEvalDef_25 G) = mvpolyEvalDef_25 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyEvalDef_25, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem aux_eq_lem_7468 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) :
    mvpolyPolyAevalDef (mvpolyEvalDef_25 G) = aux_sym_3584 G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [aux_sym_3584, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem coeff_iff_of_poly_lem_3 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    aux_sym_5568 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem poly_lem_98 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) (c : K[X]) :
    aux_sym_5568 a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using aux_sym_5568.aux_sym_256 (K := K) (a := a) _
  · exact (aux_sym_5568.aux_sym_691 hc).mpr hu

private theorem sum_mem_of_poly_finset_lem_7 {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, aux_sym_5568 a n (f i)) : aux_sym_5568 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (aux_sym_5568 a n) (fun _ _ => aux_sym_5568.add) (aux_sym_5568.aux_sym_256 n) hf

private theorem of_poly_lem_118 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : aux_sym_5568 a n u) (k : ℕ) :
    aux_sym_5568 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using aux_sym_5568.aux_sym_8920 (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem aux_lem_6429 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) : aux_sym_5568 a (a * N) (aux_sym_3584 G) := by
  intro i hi
  rw [coeff_lem_29] at hi ⊢
  by_cases aux_sym_11024 : i ≤ N
  · have h1 := poly_le_lem_124 (hG.hom i aux_sym_11024)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel aux_sym_11024]
    have h3 : ((mvpolyPolyAevalDef_6 (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [mvpolyPolyAevalDef_6])).elim

private theorem coeff_sum_eq_of_mvpoly_lem_17 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyAevalDef P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyAevalDef, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem of_mvpoly_lem_341 {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (aux_sym_9140 a) e) : aux_sym_5568 a e (mvpolyPolyAevalDef P) := by
  rw [coeff_iff_of_poly_lem_3]
  intro i j hij
  rw [coeff_sum_eq_of_mvpoly_lem_17, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, aux_sym_9140]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def polyFinsetCoeffDef_6 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem poly_norm_lem_2 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      polyFinsetCoeffDef_6 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_step_34840 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have aux_sym_8921 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, aux_sym_8921, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h_step_34840
  have hb : AdjoinRoot.mk G (polyFinsetCoeffDef_6 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [polyFinsetCoeffDef_6, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_step_34840

private theorem of_poly_lem_207 {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (aux_sym_8921 : G.natDegree = N) (hN : 1 ≤ N) (hw : aux_sym_5568 a (a * N) G) :
    aux_sym_5568 a (a * (N - 1) * (N - 1)) (polyFinsetCoeffDef_6 G hG) := by
  have hw' : aux_sym_5568 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : aux_sym_5568 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.aux_sym_3250 using 1; push_cast [Nat.cast_sub hN]; ring
  refine sum_mem_of_poly_finset_lem_7 _ _ fun k hk => ?_
  rw [Finset.mem_range, aux_sym_8921] at hk
  refine aux_sym_5568.mono ?_ (poly_lem_98 (of_poly_lem_118 hd k) _)
  have h1 := poly_coeff_le_lem_43 hG aux_sym_8921 hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem aux_lem_6959 (n : ℕ) :
    ((n : aux_sym_5167.D.AuxStruct153 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem coeff_lem_54 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (aux_lem_6959 (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_59 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]} (hG : aux_sym_5167.D.AuxNs781 a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mvpoly_coeff_eq_lem_38 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) (α β : K) (lam : aux_sym_5167.D.AuxStruct153 K) (i : ℕ) :
    (aux_sym_5167.D.aux_sym_9992 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : aux_sym_5167.D.AuxStruct153 K) + 1)) := by
  simp [aux_sym_5167.D.aux_sym_9992, mvpoly_coeff_eq_lem_12, coeff_derivative]

private theorem coeff_eq_zero_lem_42 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) (α β : K) (lam : aux_sym_5167.D.AuxStruct153 K) {i : ℕ} (hi : N ≤ i) :
    (aux_sym_5167.D.aux_sym_9992 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [mvpoly_coeff_eq_lem_38, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem coeff_lem_63 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) (ha : 1 ≤ a) (α β : K) {lam : aux_sym_5167.D.AuxStruct153 K}
    (aux_sym_6910 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((aux_sym_5167.D.aux_sym_9992 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have aux_sym_7858 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 aux_sym_7858
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have aux_sym_9222 := aux_sym_6910.mul ((hG.hom (i + 1) hi).mul
      (aux_lem_6959 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at aux_sym_9222
    rw [mvpoly_coeff_eq_lem_38]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at aux_sym_9222
    exact (t1.add t2).add aux_sym_9222
  · rw [coeff_eq_zero_lem_42 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_56 {a N : ℕ} {G : (aux_sym_5167.D.AuxStruct153 K)[X]}
    (hG : aux_sym_5167.D.AuxNs781 a N G) (ha : 1 ≤ a) (α β : K) (lam : aux_sym_5167.D.AuxStruct153 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (aux_sym_5167.D.aux_sym_9992 G α β lam).coeff i = 0 := by
  refine coeff_eq_zero_lem_42 hG α β lam (not_lt.mp fun h => ?_)
  have aux_sym_7858 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at aux_sym_7858
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem aux_eq_lem_3005 (G : (aux_sym_5167.D.AuxStruct153 K)[X]) (α β : K)
    (lam : aux_sym_5167.D.AuxStruct153 K) :
    aux_sym_3584 (aux_sym_5167.D.aux_sym_9992 G α β lam) = C (C α) * aux_sym_3584 (aux_sym_5167.D.aux_sym_3308 0 G) +
      C (C β) * polySumDef_37 (aux_sym_3584 G) +
        C (mvpolyPolyAevalDef_6 lam) * derivative (aux_sym_3584 G) := by
  rw [← aux_eq_lem_500, aux_eq_lem_11967]
  simp [aux_sym_5167.D.aux_sym_9992, aux_sym_3584, mvpolyPolyAevalDef_6, Polynomial.map_add, Polynomial.map_mul]

theorem mvpoly_poly_exists_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : AuxNs5571 p K a N aux_sym_5668 C0) :
    ∃ b : K[X][X], PolyNormStruct p a N (aux_sym_3584 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))) b
      (mvpolyPolyAevalDef C0)
      (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))
        (derivative (aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.fld_1877
  set G := aux_sym_5668.map (MvPolynomial.map wittRingHomPrimeDef) with h_step_15761
  have hF := hd.fld_2949
  have hm := poly_lem_20 hF
  have aux_sym_8921 := poly_eq_lem_200 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := of_coeff_lem_15 hF (coeff_lem_54 hF)
    fun i hi => coeff_eq_zero_lem_59 hF hi
  have hΦ := of_coeff_lem_15 hF
    (coeff_lem_63 hF ha α β hd.fld_1497)
    fun i hi => coeff_eq_zero_lem_56 hF ha α β lam hi
  have hnorm : mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (aux_sym_3584 G) (derivative (aux_sym_3584 G))) := by
    rw [aux_eq_lem_11967]
    exact norm_of_poly_ring_hom_lem_2 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_step_43949 : (mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [poly_eq_of_mvpoly_eval_lem hD hL.mvpoly_eval_fld]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨polyFinsetCoeffDef_6 _ hm, ha, hN2, hm, aux_sym_8921, aux_lem_6429 hF,
    aux_lem_18394 hF hd.irreducible, hnorm, h_step_43949,
    of_poly_lem_207 hm aux_sym_8921 (by omega) (aux_lem_6429 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact poly_norm_lem_2 _ hm
  · convert of_mvpoly_lem_341 hL.aux_sym_10902 using 1; push_cast; ring
  · have h1 : mvpolyPolyAevalDef (MvPolynomial.pderiv 1 (mvpolyEvalDef_25 G)) =
        derivative (aux_sym_3584 G) := by
      rw [← mvpoly_eq_lem_58, aux_eq_lem_7468]
    have h2 := aux_eq_lem_7468 G
    have h3 : mvpolyPolyAevalDef (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [mvpolyPolyAevalDef]
    rw [mvpoly_eq_lem_58, hL.mvpoly_fld_5 1, mvpoly_eq_of_ring_hom_lem_5, ← h_step_15761]
    simp only [mvpolyPolyAevalDef] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvpolyPolyAevalDef (MvPolynomial.pderiv 2 (mvpolyEvalDef_25 G)) =
        polySumDef_37 (aux_sym_3584 G) := by
      rw [← mvpoly_eq_lem_54, aux_eq_lem_7468]
    have h2 := aux_eq_lem_7468 G
    have h3 : mvpolyPolyAevalDef (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [mvpolyPolyAevalDef]
    rw [mvpoly_eq_lem_54, hL.mvpoly_fld_5 2, mvpoly_eq_of_ring_hom_lem_5, ← h_step_15761]
    simp only [mvpolyPolyAevalDef] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, polyDef_127]
  · refine ⟨C (mvpolyPolyAevalDef_6 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ h_step_43071 => ?_⟩
    have key : AdjoinRoot.mk (aux_sym_3584 G)
        ((C (mvpolyPolyAevalDef_6 lam) - C (C ((a : K) * α)) * X) * derivative (aux_sym_3584 G) +
          C (C β - C α * X) * polySumDef_37 (aux_sym_3584 G)) =
        AdjoinRoot.mk (aux_sym_3584 G) (aux_sym_3584 (aux_sym_5167.D.aux_sym_9992 G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := poly_lem_91 hF
      rw [aux_eq_lem_3005]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvpolyPolyAevalDef_6 (aux_sym_5167.D.aux_sym_81 G (aux_sym_5167.D.aux_sym_9992 G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (aux_sym_3584 G)
          (aux_sym_3584 (aux_sym_5167.D.aux_sym_9992 G α β lam))) :=
      norm_of_poly_ring_hom_lem_2 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_step_43071
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at h_step_43949
      omega
    have := hd.fld_2562 (mvpolyPolyFinsetDef_18 h.natDegree h) (poly_lem_66 hD hΔ)
      (poly_lem_66 hΦ h_step_43071)
    rwa [mvpoly_poly_eq_lem_42 h0] at this

end aux_sym_4781.AuxNs6255
