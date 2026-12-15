import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Module Arithmetic2.V.EffectiveForm PolynomialRingsNs966

section Algebra
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem prod_eq_lem_148 (D : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    matrixLinearDef_1496 D u = matrix_linear_eq_lem_128 D u * ∏ l, (u l)⁻¹ := by
  have h : (Matrix.of fun a i => D a (u i) / u i) =
      Matrix.transpose (Matrix.of fun i j => D j (u i)) * Matrix.diagonal fun i => (u i)⁻¹ := by
    ext a i
    simp [Matrix.mul_diagonal, div_eq_mul_inv]
  rw [matrixLinearDef_1496, matrix_linear_eq_lem_128, h, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]

private theorem deriv_eq_of_mvpoly_poly_lem_214 (D : Derivation ℚ K K) (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) :
    D (aeval u p) = ∑ j, aeval u (pderiv j p) * D (u j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Finset.mul_sum, Pi.single_apply,
      mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval u), map_zero, add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc]

private theorem artin_galois_mem_of_mvpoly_poly_lem_112 (u : Fin n → K) (p : MvPolynomial (Fin n) ℤ) : aeval u p ∈ gen u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [intCast_mem]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, aeval_X]
    exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

private theorem deriv_ne_zero_of_mvpoly_poly_lem (hF : MatrixLinearNs2156) (D : Fin n → Derivation ℚ K K) (u : Fin n → K) (i : Fin n)
    (r : MvPolynomial (Fin n) ℤ) (hu : matrixLinearDef_1496 D u ≠ 0) (hq : aeval u (pderiv i r) ≠ 0) :
    u i ≠ 0 ∧ aeval u r ≠ 0 ∧
      matrixLinearDef_1496 D u = aeval u r / (u i * aeval u (pderiv i r)) * matrixLinearDef_1496 D (Function.update u i (aeval u r)) ∧
      matrixLinearDef_1496 D (Function.update u i (aeval u r)) ≠ 0 := by
  classical
  set y := aeval u r with hy
  set q := aeval u (pderiv i r) with h_step_hyp_4582
  have matrix_eq_zero_lem_168 := prod_eq_lem_148 D u
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, (u l)⁻¹ ≠ 0 := by rw [matrix_eq_zero_lem_168] at hu; exact right_ne_zero_of_mul hu
  have h_step_hyp_5298 : matrix_linear_eq_lem_128 D u ≠ 0 := by rw [matrix_eq_zero_lem_168] at hu; exact left_ne_zero_of_mul hu
  have hui : u i ≠ 0 := fun h => mvpoly_poly_tot_deg_le_lem_206 (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h]))
  obtain ⟨-, D', hD', hmul⟩ := (hF K n D u).2 h_step_hyp_5298
  have h_step_hyp_13630 : D' i y = q := by
    rw [hy, deriv_eq_of_mvpoly_poly_lem_214, Finset.sum_eq_single i]
    · rw [hD' i i]
      simp [h_step_hyp_4582]
    · intro j _ hj
      rw [hD' i j]
      simp [Ne.symm hj]
    · simp
  have hy0 : y ≠ 0 := by
    intro h
    apply hq
    rw [← h_step_hyp_13630, h, map_zero]
  have h_det_eq_hyp_6 : matrix_linear_eq_lem_128 D (Function.update u i y) = q * matrix_linear_eq_lem_128 D u := by
    rw [hmul, (hF K n D' u).1 hD' i y, h_step_hyp_13630]
  have h_step_hyp_43992 : ∏ l, (Function.update u i y l)⁻¹ = (∏ l, (u l)⁻¹) * u i * y⁻¹ := by
    have h1 : (fun l => (Function.update u i y l)⁻¹) = Function.update (fun l => (u l)⁻¹) i y⁻¹ := by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [Function.update_of_ne h]
    rw [h1, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i) (fun l => (u l)⁻¹)]
    field_simp
  have hV : matrixLinearDef_1496 D (Function.update u i y) = q * matrix_linear_eq_lem_128 D u * ((∏ l, (u l)⁻¹) * u i * y⁻¹) := by
    rw [prod_eq_lem_148, h_det_eq_hyp_6, h_step_hyp_43992]
  refine ⟨hui, hy0, ?_, ?_⟩
  · rw [hV, matrix_eq_zero_lem_168]
    field_simp
  · rw [hV]
    exact mul_ne_zero (mul_ne_zero hq h_step_hyp_5298) (mul_ne_zero (mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 hui) (inv_ne_zero hy0))

end Algebra

section Place
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

private theorem core_arithmetic_le_lem_4066 (m : ℤ) : v (m : E) ≤ 1 := by
  have log_height_abs_le_lem : ∀ k : ℕ, v (k : E) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (FinitePlace.add_le v _ _).trans (max_le ih (by simp))
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact log_height_abs_le_lem _
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact log_height_abs_le_lem _

private theorem mvpoly_poly_le_lem_14 {ι : Type} (w : ι → E) (hw : ∀ j, v (w j) ≤ 1) (p : MvPolynomial ι ℤ) :
    v (aeval w p) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [aeval_C] using core_arithmetic_le_lem_4066 v a
  | add p q hp hq => rw [map_add]; exact (FinitePlace.add_le v _ _).trans (max_le hp hq)
  | mul_X p j hp => rw [map_mul, aeval_X, map_mul]; exact (mul_le_mul hp (hw j) (apply_nonneg v _) zero_le_one).trans (le_of_eq (one_mul 1))

private theorem artin_galois_eq_lem_6364 {N : ℕ} (hN : v (N.factorial : E) = 1) (m : ℤ) (hm : m ≠ 0) (hle : m.natAbs ≤ N) :
    v (m : E) = 1 := by
  have log_height_abs_le_lem : ∀ k : ℕ, v (k : E) ≤ 1 := fun k => by exact_mod_cast core_arithmetic_le_lem_4066 v k
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Int.natAbs_pos.mpr hm) hle
  have mvpoly_poly_tot_deg_le_lem_206 : v (m.natAbs : E) * v (t : E) = 1 := by
    rw [← map_mul, ← Nat.cast_mul, ← ht]; exact hN
  have h1 : v (m.natAbs : E) = 1 := by
    have ha := log_height_abs_le_lem m.natAbs
    have hb := log_height_abs_le_lem t
    have ha0 := apply_nonneg v (m.natAbs : E)
    by_contra coeff_ne_zero_of_val_lem
    have : v (m.natAbs : E) < 1 := lt_of_le_of_ne ha coeff_ne_zero_of_val_lem
    nlinarith [mul_le_mul_of_nonneg_left hb ha0]
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast]; exact h1
  · rw [h, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact h1

private theorem artin_galois_lt_of_mvpoly_poly_lem {n : ℕ} (W : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin n → E)
    (hw : ∀ j, v (w j) ≤ 1) (x : E) (hx : 1 < v x) (h0 : W.eval₂ (aeval w).toRingHom x = 0) :
    v (aeval w W.leadingCoeff) < 1 := by
  have hx0 : 0 < v x := by linarith
  have key : ∀ m, v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k) * v x ≤ v x ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hm : v (aeval w (W.coeff m) * x ^ m) ≤ v x ^ m := by
        rw [map_mul, map_pow]
        calc v (aeval w (W.coeff m)) * v x ^ m ≤ 1 * v x ^ m :=
              mul_le_mul_of_nonneg_right (mvpoly_poly_le_lem_14 v w hw _) (pow_nonneg hx0.le _)
          _ = v x ^ m := one_mul _
      have hxm : v x ^ m ≤ v x ^ (m + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ m)
      calc v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k + aeval w (W.coeff m) * x ^ m) * v x
          ≤ max (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k)) (v (aeval w (W.coeff m) * x ^ m)) * v x :=
            mul_le_mul_of_nonneg_right (FinitePlace.add_le v _ _) hx0.le
        _ ≤ v x ^ (m + 1) := by
            rcases le_total (v (∑ k ∈ Finset.range m, aeval w (W.coeff k) * x ^ k))
              (v (aeval w (W.coeff m) * x ^ m)) with hle | hle
            · rw [max_eq_right hle, pow_succ]
              exact mul_le_mul_of_nonneg_right hm hx0.le
            · rw [max_eq_left hle]; exact ih.trans hxm
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at h0
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0
  have hd : aeval w W.leadingCoeff * x ^ W.natDegree =
      -∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k := eq_neg_of_add_eq_zero_right h0
  have core_arithmetic_eq_lem_15176 : v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x ≤ v x ^ W.natDegree := by
    have h := key W.natDegree
    have hd' : ∑ k ∈ Finset.range W.natDegree, aeval w (W.coeff k) * x ^ k =
        -(aeval w W.leadingCoeff * x ^ W.natDegree) := by rw [hd, neg_neg]
    rwa [hd', map_neg_eq_map, map_mul, map_pow] at h
  have hpos : 0 < v x ^ W.natDegree := pow_pos hx0 _
  have hc0 := apply_nonneg v (aeval w W.leadingCoeff)
  have h2 : v (aeval w W.leadingCoeff) * v x ≤ 1 := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    have : v x ^ W.natDegree < v (aeval w W.leadingCoeff) * v x ^ W.natDegree * v x := by nlinarith
    linarith
  nlinarith

private theorem deriv_exists_of_mvpoly_poly_lem_8 {n : ℕ} {r : MvPolynomial (Fin n) ℤ} (hd : r.totalDegree ≠ 0) :
    ∃ i, pderiv i r ≠ 0 := by
  obtain ⟨m, hm, j, hj⟩ : ∃ m ∈ r.support, ∃ j, m j ≠ 0 := by
    by_contra hc
    exact hd ((totalDegree_eq_zero_iff (p := r)).mpr fun m hm j => by_contra fun hj => hc ⟨m, hm, j, hj⟩)
  refine ⟨j, fun h => ?_⟩
  have hle : Finsupp.single j 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj)
  have h1 := congrArg (fun p : MvPolynomial (Fin n) ℤ => p.coeff (m - Finsupp.single j 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at h1
  have h0 : (0 : MvPolynomial (Fin n) ℤ).coeff (m - Finsupp.single j 1) = 0 := by simp
  rw [h0] at h1
  have h2 : (((m - Finsupp.single j 1 : Fin n →₀ ℕ) j : ℤ) + 1) ≠ 0 := by positivity
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) h2 h1

private theorem deriv_tot_deg_le_of_mvpoly_poly_lem_30 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    (pderiv i r).totalDegree + 1 ≤ r.totalDegree ∨ pderiv i r = 0 := by
  by_cases h : pderiv i r = 0
  · exact Or.inr h
  left
  have key : ∀ m ∈ (pderiv i r).support, (m.sum fun _ e => e) + 1 ≤ r.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ r.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have h1 := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h1
  obtain ⟨m, hm⟩ : (pderiv i r).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
  have h1 := key m hm
  have h2 : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := Finset.sup_le fun m hm => by
    have := key m hm
    omega
  omega

private theorem artin_galois_eq_of_mvpoly_poly_lem_338 {n : ℕ} (w : Fin n → E) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) {b : ℕ} {r : MvPolynomial (Fin n) ℤ}
    (hb : Bounded2 b r) (h_step_hyp_49306 : b ≤ M) (hr : r ≠ 0) (hd : r.totalDegree = 0) : v (aeval w r) = 1 := by
  rw [totalDegree_eq_zero_iff_eq_C] at hd
  have h0 : r.coeff 0 ≠ 0 := by
    intro h
    apply hr
    rw [hd, h, C_0]
  rw [hd, aeval_C, algebraMap_int_eq, eq_intCast]
  apply hM _ h0
  have h1 : (r.coeff 0).natAbs ≤ 2 ^ b :=
    le_trans (Finset.single_le_sum (f := fun a => (r.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h0)) hb.2
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h_step_hyp_49306)

private theorem mvpoly_poly_deriv_exists_lem_38 {n : ℕ} (w : Fin n → E) (hw : ∀ j, v (w j) ≤ 1) (M : ℕ)
    (hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ M → v (m : E) = 1) :
    ∀ (k b : ℕ) (r : MvPolynomial (Fin n) ℤ), r.totalDegree ≤ k → 2 ^ k * b ≤ M → Bounded2 b r → r ≠ 0 →
      v (aeval w r) < 1 → ∃ (r' : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (2 ^ k * b) r' ∧
        v (aeval w r') < 1 ∧ v (aeval w (pderiv i r')) = 1 := by
  intro k
  induction k with
  | zero =>
    intro b r hd abs_eq_lem_1206 hb hr0 hlt
    have := artin_galois_eq_of_mvpoly_poly_lem_338 v w M hM hb (by simpa using abs_eq_lem_1206) hr0 (by omega)
    linarith
  | succ k ih =>
    intro b r hd abs_eq_lem_1206 hb hr0 hlt
    have h_le_hyp_774 : b ≤ 2 ^ (k + 1) * b := Nat.le_mul_of_pos_left b (by positivity)
    by_cases core_arithmetic_exists_lem_828 : r.totalDegree = 0
    · have := artin_galois_eq_of_mvpoly_poly_lem_338 v w M hM hb (h_le_hyp_774.trans abs_eq_lem_1206) hr0 core_arithmetic_exists_lem_828
      linarith
    obtain ⟨i, hi⟩ := deriv_exists_of_mvpoly_poly_lem_8 core_arithmetic_exists_lem_828
    by_cases h1 : v (aeval w (pderiv i r)) = 1
    · exact ⟨r, i, (combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) b _ r r).1 h_le_hyp_774 hb, hlt, h1⟩
    · have hlt' : v (aeval w (pderiv i r)) < 1 := lt_of_le_of_ne (mvpoly_poly_le_lem_14 v w hw _) h1
      have IsPolyCoeffNatDegLePred6 : (pderiv i r).totalDegree ≤ k := by
        rcases deriv_tot_deg_le_of_mvpoly_poly_lem_30 r i with h | h
        · omega
        · exact absurd h hi
      have h_step_hyp_8338 : 2 ^ k * (2 * b) ≤ M := by rw [← mul_assoc, ← pow_succ]; exact abs_eq_lem_1206
      obtain ⟨r', i', h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ :=
        ih (2 * b) (pderiv i r) IsPolyCoeffNatDegLePred6 h_step_hyp_8338 ((combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) b b r r).2.2.2.2.2.2.2.2.1 hb i) hi hlt'
      exact ⟨r', i', by rwa [pow_succ, mul_assoc], h2', h_eq_hyp_9622⟩

end Place

section ConvexMeasureNs2232

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have h := (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

private theorem mvpoly_poly_prop_lem_392 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (1 + g) (X i * P) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 g (X i) P).2.2.2.2.2.2.1 ((combinatorics_graph_eq_lem_6106 σ σ 1 g (X i) P).2.2.1 i) hP

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_118 {σ : Type} {g : ℕ} {P : MvPolynomial (Option σ) ℤ} (hP : Bounded2 g P) :
    PolynomialRingsNs1488 g (optionEquivLeft ℤ σ P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 P hP

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem polynomial_rings_prop_lem_384 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.ArtinGaloisNs1996 z e) : X.ArtinGaloisNs1996 z e' :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

private theorem polynomial_rings_eq_zero_lem_312 {K E : Type} [Field K] [Field E] (z : ArtinGaloisDefsNs6 K E) : z.val 0 = 0 := by
  unfold ArtinGaloisDefsNs6.val
  split_ifs
  · exact map_zero z.φ
  · rfl

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_58 {σ R : Type} [CommRing R] (P : MvPolynomial (Option σ) ℤ) (y : R) (w : σ → R) :
    aeval (fun o : Option σ => o.elim y w) P = (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y := by
  have h : ((Polynomial.eval₂RingHom (aeval w).toRingHom y).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) =
      (aeval (fun o : Option σ => o.elim y w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact (RingHom.congr_fun h P).symm

end ConvexMeasureNs2232

theorem artin_galois_eq_lem_6620 : IsArtinGaloisEqPred714 := by
  intro hF G G' hL hS hV s n X E _ _ z v u x mvpoly_poly_submodule_exists_lem_6 hgen hfac hframe hunit hx hxv
  obtain ⟨-, h_step_hyp_56674, h_step_hyp_33998, -⟩ := hS
  have hG := hL.1
  have hns : n ≤ s := mvpoly_poly_submodule_exists_lem_6.2.1
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hind : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim x u) := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_option, Cardinal.mk_fin] at h1
    have h2 : n + 1 ≤ n := by exact_mod_cast h1
    omega
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := h_step_hyp_33998 B (s + 1) (Option (Fin n)) (fun o => o.elim x u)
    ⟨by simp [B]; omega, by simp; omega, fun o => by
      cases o with
      | none => exact artin_galois_prop_lem_3028 (by omega) hx
      | some l => exact artin_galois_prop_lem_3028 (by omega) (hframe.1 l)⟩ hind
  set W := optionEquivLeft ℤ (Fin n) H with hW
  have h_step_hyp_44912 : PolynomialRingsNs1488 (G (s + 1)) W := combinatorics_graph_prop_of_mvpoly_poly_lem_118 h_step_hyp_60686
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := fun h => h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  set constantZero := G (s + 1) with hB0
  set WittSubspaceNs1172 := 2 ^ constantZero * constantZero * 2 with hB1
  set g := s + WittSubspaceNs1172 + 1 with hg
  have hp2 : ∀ b, 2 ^ (b + 2) ≤ G b := fun b => (Nat.pow_le_pow_left (by omega) _).trans (hG.2 b)
  have hlt : ∀ b, b < G b := fun b => by have := hp2 b; have := Nat.lt_two_pow_self (n := b + 2); omega
  have h_eq_hyp_534 : Monotone (fun k => G^[k] s) := monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (hlt _).le
  have hL' : ∀ {x : ℕ}, x ≤ G (G (G (G (G (G s))))) → x ≤ G' s := fun hx =>
    (hx.trans (h_eq_hyp_534 (show 6 ≤ 99 by norm_num))).trans (hL.2 s)
  have e2 : constantZero ≤ G (G s) := hG.1 (hlt s)
  have matrix_linear_eq_lem_9940 : WittSubspaceNs1172 ≤ G (G (G s)) := by
    refine le_trans ?_ ((hG.2 constantZero).trans (hG.1 e2))
    calc 2 ^ constantZero * constantZero * 2 ≤ (constantZero + 2) ^ constantZero * (constantZero + 2) * (constantZero + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) constantZero) (by omega)) (by omega)
      _ = (constantZero + 2) ^ (constantZero + 2) := by ring
  have matrix_linear_eq_lem_662 : G WittSubspaceNs1172 ≤ G (G (G (G s))) := hG.1 matrix_linear_eq_lem_9940
  have hsB : s ≤ WittSubspaceNs1172 := by
    have h1 := hlt (s + 1)
    have h2 : constantZero ≤ WittSubspaceNs1172 := by rw [hB1]; have := Nat.one_le_two_pow (n := constantZero); nlinarith
    omega
  have eg : g ≤ G WittSubspaceNs1172 := by
    have h1 := hp2 WittSubspaceNs1172
    have h2 := Nat.lt_two_pow_self (n := WittSubspaceNs1172)
    have h3 : 2 ^ (WittSubspaceNs1172 + 2) = 4 * 2 ^ WittSubspaceNs1172 := by ring
    omega
  have hb1 : 2 ^ WittSubspaceNs1172 ≤ G' s := hL' (((Nat.pow_le_pow_right (by norm_num) (by omega : WittSubspaceNs1172 ≤ WittSubspaceNs1172 + 2)).trans
    (hp2 WittSubspaceNs1172)).trans (matrix_linear_eq_lem_662.trans ((hlt _).le.trans (hlt _).le)))
  have hb2 : G g ≤ G' s := hL' ((hG.1 (eg.trans matrix_linear_eq_lem_662)).trans (hlt _).le)
  have h_mem_hyp_4052 : G (G g) ≤ G' s := hL' (hG.1 (hG.1 (eg.trans matrix_linear_eq_lem_662)))
  have hsg : s ≤ g := by omega
  have h_le_hyp_13138 : g ≤ G g := (hlt g).le
  obtain ⟨-, hinv, zmodDef_48⟩ := hV (G g) n X E z (by omega) (polynomial_rings_prop_lem_384 h_mem_hyp_4052 hgen)
  have hu' : ∀ l, AlgOfSize (G g) X.τ (u l) := fun l => artin_galois_prop_lem_3028 (by omega) (hframe.1 l)
  set w := z.val ∘ u with hw
  have hw1 : ∀ j, v (w j) ≤ 1 := fun j => (hunit j).le
  have hrel : W.eval₂ (aeval w).toRingHom (z.val x) = 0 := by
    have h := ((zmodDef_48 (Option (Fin n)) (fun o => o.elim x u) (fun o => by
      cases o with
      | none => exact artin_galois_prop_lem_3028 (by omega) hx
      | some l => exact hu' l)).1 H).1
    rw [h_step_hyp_45232, polynomial_rings_eq_zero_lem_312] at h
    have h' : (z.val ∘ fun o : Option (Fin n) => o.elim x u) = fun o => o.elim (z.val x) w := by
      funext o; cases o <;> rfl
    rw [h', combinatorics_graph_eq_of_mvpoly_poly_lem_58] at h
    exact h.symm
  have hlead := artin_galois_lt_of_mvpoly_poly_lem v W w hw1 (z.val x) hxv hrel
  have hM : ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 ^ WittSubspaceNs1172 → v (m : E) = 1 :=
    fun m hm hle => artin_galois_eq_lem_6364 v hfac m hm (hle.trans hb1)
  obtain ⟨r, i, core_arithmetic_eq_lem_22782, h_step_hyp_37146, hdr⟩ := mvpoly_poly_deriv_exists_lem_38 v w hw1 WittSubspaceNs1172 hM constantZero constantZero W.leadingCoeff (h_step_hyp_44912.2 _).1
    (by rw [hB1]; omega) (h_step_hyp_44912.2 _) (Polynomial.leadingCoeff_ne_zero.mpr h_prod_ne_zero_hyp_6) hlead
  have h_step_hyp_22252 : z.val (aeval u (pderiv i r)) = aeval w (pderiv i r) := ((zmodDef_48 (Fin n) u hu').1 _).1
  have polynomial_rings_eq_lem_1442 : aeval u (pderiv i r) ≠ 0 := by
    intro h
    rw [h, polynomial_rings_eq_zero_lem_312] at h_step_hyp_22252
    rw [← h_step_hyp_22252, map_zero] at hdr
    exact zero_ne_one hdr
  obtain ⟨hui, hy0, heq, coeff_ne_zero_of_val_lem⟩ := deriv_ne_zero_of_mvpoly_poly_lem hF X.D u i r hframe.2 polynomial_rings_eq_lem_1442
  have h_step_hyp_53530 : Bounded2 g r := witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) core_arithmetic_eq_lem_22782
  have hbg : Bounded2 g (MvPolynomial.X i * pderiv i r) := witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (mvpoly_poly_prop_lem_392 (deriv_prop_of_mvpoly_poly_lem_30 core_arithmetic_eq_lem_22782 i) i)
  have hQ : ∀ (a b : MvPolynomial (Fin n) ℤ) (y : X.K), Bounded2 g a → Bounded2 g b → aeval u b ≠ 0 →
      aeval u b * y = aeval u a → AlgOfSize (G g) X.τ y := fun a b y ha hb polynomial_rings_eq_lem_496 hy =>
    (h_step_hyp_56674 B g (Fin n)).1 u y (fun l => artin_galois_prop_lem_3028 hsg (hframe.1 l)) ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hy⟩
  have hbu : aeval u (MvPolynomial.X i * pderiv i r) = u i * aeval u (pderiv i r) := by simp
  have matrix_linear_exists_lem_1318 : u i * aeval u (pderiv i r) ≠ 0 := mul_ne_zero hui polynomial_rings_eq_lem_1442
  have hy : AlgOfSize (G g) X.τ (aeval u r) := hQ r 1 _ h_step_hyp_53530 (mvpoly_poly_eq_lem_34 g) (by simp) (by simp)
  have ht : AlgOfSize (G g) X.τ (u i * aeval u (pderiv i r)) :=
    hQ (MvPolynomial.X i * pderiv i r) 1 _ hbg (mvpoly_poly_eq_lem_34 g) (by simp) (by rw [hbu]; simp)
  have h_step_hyp_8450 : AlgOfSize (G g) X.τ (u i * aeval u (pderiv i r))⁻¹ :=
    hQ 1 (MvPolynomial.X i * pderiv i r) _ (mvpoly_poly_eq_lem_34 g) hbg (by rwa [hbu]) (by rw [hbu, mul_inv_cancel₀ matrix_linear_exists_lem_1318, map_one])
  have hc : AlgOfSize (G g) X.τ (aeval u r / (u i * aeval u (pderiv i r))) :=
    hQ r (MvPolynomial.X i * pderiv i r) _ h_step_hyp_53530 hbg (by rwa [hbu]) (by rw [hbu, mul_div_cancel₀ _ matrix_linear_exists_lem_1318])
  refine ⟨Function.update u i (aeval u r), aeval u r / (u i * aeval u (pderiv i r)), ⟨fun l => ?_, coeff_ne_zero_of_val_lem⟩, ?_,
    artin_galois_prop_lem_3028 hb2 hc, heq, ?_⟩
  · rcases eq_or_ne l i with rfl | h
    · rw [Function.update_self]; exact artin_galois_prop_lem_3028 hb2 hy
    · rw [Function.update_of_ne h]; exact artin_galois_prop_lem_3028 (by omega) (hframe.1 l)
  · exact div_mem (artin_galois_mem_of_mvpoly_poly_lem_112 u r)
      (mul_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (artin_galois_mem_of_mvpoly_poly_lem_112 u _))
  ·
    obtain ⟨-, htv⟩ := hinv _ matrix_linear_exists_lem_1318 ht
    have core_arithmetic_eq_of_poly_nat_deg_lem : aeval u r / (u i * aeval u (pderiv i r)) =
        aeval (fun o : Option (Fin n) => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (MvPolynomial.X none * rename some r) := by
      rw [map_mul, aeval_X, aeval_rename]
      simp only [Option.elim, div_eq_mul_inv]
      rw [mul_comm]
      rfl
    have h_exp_le_hyp_16 := ((zmodDef_48 (Option (Fin n)) (fun o => o.elim (u i * aeval u (pderiv i r))⁻¹ u) (fun o => by
      cases o with
      | none => exact h_step_hyp_8450
      | some l => exact hu' l)).1 (MvPolynomial.X none * rename some r)).1
    have h_step_hyp_17646 : z.val (u i * aeval u (pderiv i r)) = w i * aeval w (pderiv i r) := by
      rw [← hbu, ((zmodDef_48 (Fin n) u hu').1 _).1]; simp [hw]
    rw [← core_arithmetic_eq_of_poly_nat_deg_lem, map_mul, aeval_X, aeval_rename] at h_exp_le_hyp_16
    simp only [Function.comp_apply, Option.elim] at h_exp_le_hyp_16
    rw [h_exp_le_hyp_16, htv, h_step_hyp_17646, map_mul, map_inv₀, map_mul, hdr]
    change (v (w i) * 1)⁻¹ * v (aeval w r) < 1
    rw [show v (w i) = 1 from hunit i]
    simpa using h_step_hyp_37146

end Arithmetic2.MilnorWood.Cone
