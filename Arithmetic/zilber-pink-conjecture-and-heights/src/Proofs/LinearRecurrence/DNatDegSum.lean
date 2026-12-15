import Proofs.LinearRecurrence.DLinearRecurrence156

noncomputable section
namespace Arithmetic2.D
open Polynomial

variable {K : Type} [Field K]

private theorem nat_deg_sum_ne_zero_lem_2 {ι : Type*} (s : Finset ι) (f : ι → K[X]) (b : ℤ)
    (h : ∀ x ∈ s, f x ≠ 0 → ((f x).natDegree : ℤ) ≤ b) :
    ∑ x ∈ s, f x ≠ 0 → ((∑ x ∈ s, f x).natDegree : ℤ) ≤ b := by
  refine Finset.sum_induction f (fun p : K[X] => p ≠ 0 → (p.natDegree : ℤ) ≤ b) ?_ ?_ h
  · intro p q hp hq hpq
    by_cases h1 : p = 0
    · rw [h1, zero_add] at hpq ⊢
      exact hq hpq
    by_cases h2 : q = 0
    · rw [h2, add_zero] at hpq ⊢
      exact hp hpq
    have e1 := hp h1
    have e2 := hq h2
    rcases le_max_iff.mp (natDegree_add_le p q) with h3 | h3
    · have h4 : ((p + q).natDegree : ℤ) ≤ p.natDegree := by exact_mod_cast h3
      linarith
    · have h4 : ((p + q).natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast h3
      linarith
  · intro h0
    exact absurd rfl h0

private theorem mvpoly_poly_eq_zero_lem_176 {a : ℕ} {b : ℤ} : ConvexMeasureNs1494 a b (0 : K[X][X]) := by
  intro i hi
  simp at hi

private theorem polynomial_rings_eq_lem_3104 {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : ConvexMeasureNs1494 a b u) (core_arithmetic_eq_lem_15176 : ConvexMeasureNs1494 a b v) :
    ConvexMeasureNs1494 a b (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact core_arithmetic_eq_lem_15176 i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have e1 := hu i h1
  have e2 := core_arithmetic_eq_lem_15176 i h2
  rcases le_max_iff.mp (natDegree_add_le (u.coeff i) (v.coeff i)) with h3 | h3
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by
      exact_mod_cast h3
    linarith
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by
      exact_mod_cast h3
    linarith

private theorem coeff_nat_deg_eq_lem_38 {a : ℕ} {b : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a b u) : ConvexMeasureNs1494 a b (-u) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [natDegree_neg]
  exact hu i (neg_ne_zero.mp hi)

private theorem linear_recurrence_prop_lem_150 {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : ConvexMeasureNs1494 a b u) (core_arithmetic_eq_lem_15176 : ConvexMeasureNs1494 a b v) :
    ConvexMeasureNs1494 a b (u - v) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_eq_lem_3104 hu (coeff_nat_deg_eq_lem_38 core_arithmetic_eq_lem_15176)

private theorem linear_recurrence_prop_lem_84 {a : ℕ} {b : ℤ} (s : ℤˣ) {u : K[X][X]} (hu : ConvexMeasureNs1494 a b u) :
    ConvexMeasureNs1494 a b (s • u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using coeff_nat_deg_eq_lem_38 hu

private theorem linear_recurrence_prop_lem_98 {a : ℕ} {n m : ℤ} {u v : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (core_arithmetic_eq_lem_15176 : ConvexMeasureNs1494 a m v) :
    ConvexMeasureNs1494 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key := nat_deg_sum_ne_zero_lem_2 (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => u.coeff x.1 * v.coeff x.2) (n + m - a * k) (by
      rintro ⟨i, j⟩ hx coeff_ne_zero_of_val_lem
      have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : u.coeff i ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
      have h2 : v.coeff j ≠ 0 := right_ne_zero_of_mul coeff_ne_zero_of_val_lem
      have e1 := hu i h1
      have e2 := core_arithmetic_eq_lem_15176 j h2
      have matrix_linear_eq_lem_9940 : ((u.coeff i * v.coeff j).natDegree : ℤ) ≤
          (u.coeff i).natDegree + (v.coeff j).natDegree := by
        exact_mod_cast natDegree_mul_le
      subst hij
      push_cast
      linarith) hk
  linarith

private theorem sum_eq_lem_1000 {a : ℕ} {b : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (h : ∀ i ∈ s, ConvexMeasureNs1494 a b (f i)) : ConvexMeasureNs1494 a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ConvexMeasureNs1494 a b) (fun _ _ => polynomial_rings_eq_lem_3104) mvpoly_poly_eq_zero_lem_176 h

private theorem linear_recurrence_prop_of_nat_deg_lem_2 {a : ℕ} {b : ℤ} {c : K[X]} {k : ℕ}
    (h : c ≠ 0 → (c.natDegree : ℤ) + a * k ≤ b) : ConvexMeasureNs1494 a b (C c * X ^ k) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    exact h hi
  · exact absurd rfl hi

private theorem linear_recurrence_prop_of_nat_deg_lem {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    ConvexMeasureNs1494 a b (C c) := by
  have e : (C c : K[X][X]) = C c * X ^ 0 := by simp
  rw [e]
  exact linear_recurrence_prop_of_nat_deg_lem_2 fun hc => by simpa using h hc

private theorem sum_eq_lem_694 {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, ConvexMeasureNs1494 a (b i) (f i)) : ConvexMeasureNs1494 a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (linear_recurrence_prop_of_nat_deg_lem (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact linear_recurrence_prop_lem_98 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem nat_deg_eq_lem_126 {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : ConvexMeasureNs1494 a (a * N : ℤ) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a n (u %ₘ G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hb]
  rw [not_lt] at hb
  have h_ne_zero_hyp_1506 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_ne_zero_hyp_1506 hb
  have h_le_hyp_9864 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with h_step_hyp_24272
  have h_le_hyp_4532 : ConvexMeasureNs1494 a (n - a * N) w := by
    refine linear_recurrence_prop_of_nat_deg_lem_2 fun _ => ?_
    have g := hu k hlc
    rw [Nat.cast_sub h_le_hyp_9864]
    linarith
  have hwG : ConvexMeasureNs1494 a n (w * G) := by
    have := linear_recurrence_prop_lem_98 h_le_hyp_4532 hw
    rwa [sub_add_cancel] at this
  have absDef_164 : u %ₘ G = (u - w * G) %ₘ G := by
    conv_lhs => rw [← sub_add_cancel u (w * G)]
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hG).2 (dvd_mul_left G w), add_zero]
  rw [absDef_164]
  by_cases hu' : u - w * G = 0
  · rw [hu', zero_modByMonic]
    exact mvpoly_poly_eq_zero_lem_176
  have IsPolyCoeffNatDegLePred6 : (w * G).degree = u.degree := by
    rw [hG.degree_mul, h_step_hyp_24272, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_ne_zero_hyp_1506,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_le_hyp_9864]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_step_hyp_24272, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt IsPolyCoeffNatDegLePred6.symm hu0 hlead
  have log_height_abs_le_lem : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  exact ih _ log_height_abs_le_lem n (u - w * G) rfl (linear_recurrence_prop_lem_150 hu hwG)

private theorem matrix_coeff_eq_lem_14 {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem matrix_prop_of_nat_deg_lem {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_eq_hyp_838 : ConvexMeasureNs1494 a (a * N : ℤ) G) (hu : ConvexMeasureNs1494 a (n : ℤ) u) :
    ConvexMeasureNs1494 n ((N * n : ℕ) : ℤ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with h_step_hyp_22732
  have hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [h_step_hyp_22732, matrix_coeff_eq_lem_14] at h ⊢
    have hx : (X : K[X][X]) ^ (j : ℕ) = C 1 * X ^ (j : ℕ) := by simp
    have hxw : ConvexMeasureNs1494 a ((a : ℤ) * (j : ℕ)) ((X : K[X][X]) ^ (j : ℕ)) := by
      rw [hx]
      exact linear_recurrence_prop_of_nat_deg_lem_2 fun _ => by simp
    exact nat_deg_eq_lem_126 hG hN h_eq_hyp_838 _ _ _ rfl (linear_recurrence_prop_lem_98 hu hxw) i h
  have hE : ∀ i j : Fin (AdjoinRoot.powerBasis' hG).dim, ConvexMeasureNs1494 n ((n : ℤ) + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : M.charmatrix i i = X - C (M i i) := by simp
      have e2 : ((n : ℤ) + a * (i : ℕ) - a * (i : ℕ)) = n := by ring
      rw [e1, e2]
      have hX : ConvexMeasureNs1494 n (n : ℤ) (X : K[X][X]) := by
        have matrix_linear_eq_lem_9940 : (X : K[X][X]) = C 1 * X ^ 1 := by simp
        rw [matrix_linear_eq_lem_9940]
        exact linear_recurrence_prop_of_nat_deg_lem_2 fun _ => by simp
      refine linear_recurrence_prop_lem_150 hX (linear_recurrence_prop_of_nat_deg_lem fun h => ?_)
      have := hM i i h
      linarith
    · have e1 : M.charmatrix i j = -C (M i j) := by simp [hij]
      rw [e1]
      refine coeff_nat_deg_eq_lem_38 (linear_recurrence_prop_of_nat_deg_lem fun h => ?_)
      have := hM i j h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  apply sum_eq_lem_1000
  intro σ _
  apply linear_recurrence_prop_lem_84
  have e := Equiv.sum_comp σ (fun j : Fin (AdjoinRoot.powerBasis' hG).dim => (a : ℤ) * (j : ℕ))
  have hsum : ∑ j : Fin (AdjoinRoot.powerBasis' hG).dim, ((n : ℤ) + a * (j : ℕ) - a * ((σ j : Fin _) : ℕ)) = ((N * n : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, add_sub_cancel_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hsum]
  exact sum_eq_lem_694 _ _ _ fun j _ => hE (σ j) j

theorem linear_recurrence_eq_lem_80 : MatrixCoeffNatDegStruct := by
  intro K _ a N n G u hG hN h_eq_hyp_838 hu i hi
  have h_step_hyp_49608 : ConvexMeasureNs1494 a ((a : ℤ) * N) G := by
    rwa [Nat.cast_mul] at h_eq_hyp_838
  have h := matrix_prop_of_nat_deg_lem hG hN h_step_hyp_49608 hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have e := h (N - i) h0
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ ((i * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi] at e ⊢
      nlinarith
    exact_mod_cast key

end Arithmetic2.D
