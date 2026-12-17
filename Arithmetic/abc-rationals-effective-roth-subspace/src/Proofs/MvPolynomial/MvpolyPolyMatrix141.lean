import Proofs.MvPolynomial.MvpolyPolyPowerSeries16
import Proofs.MvPolynomial.MvpolyPolyMatrix147
import Proofs.MvPolynomial.MvpolyPolyMatrix146

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs4048
open aux_sym_5167
namespace AuxNs1950
open Polynomial aux_sym_5167.V.aux_sym_7037

variable {σ : Type}

def AuxNs3258 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      aux_sym_5167.V.aux_sym_7037.aux_sym_388 s F

theorem aux_le_lem_7769 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem mvpoly_lem_205 {D y g : ℕ} (h : D * y ≤ g) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (aux_le_lem_7769 D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem AuxNs3258.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : AuxNs3258 D x s q)
    (hs : s ≤ s') :
    AuxNs3258 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 hs hb⟩

theorem mvpoly_lem_167 (D x s : ℕ) : AuxNs3258 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 s⟩

theorem AuxNs3258.aux_decl_132 {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : AuxNs3258 D x s q) (y : ℕ) :
    AuxNs3258 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
      (mvpoly_lem_205 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem of_mvpoly_matrix_lem_23 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (A i j)) (hB : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 h (B i j))
    (i j : Fin n) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 Finset.univ _
      fun l _ => AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (hA i l) (hB l j)

theorem of_mvpoly_matrix_lem_30 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (A i j)) (m : ℕ) (i j : Fin n) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (by simp)
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
  | succ m ih =>
    rw [pow_succ]
    exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (le_of_eq
        (by ring)) (of_mvpoly_matrix_lem_23 (fun i j => ih i j) hA i j)

theorem poly_eq_of_mvpoly_lem_24 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem coeff_of_mvpoly_matrix_lem_2 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 s (A i j)) (k : ℕ) :
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_33424 (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
        (by omega) (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_226 _))
        (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714
            (by omega) (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499
                (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hA i j) _)))
    · rw [zero_add]; exact AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (by omega)
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499
              (AuxNs3157.AuxNs210.AuxNs3435.aux_sym_10023 (hA i j) _))
  have aux_sym_6395 := AuxNs3157.AuxNs210.AuxNs3435.det_of_mvpoly_matrix_lem_9 B hB
  have aux_sym_5060 : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, poly_eq_of_mvpoly_lem_24,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, poly_eq_of_mvpoly_lem_24]
  have h := (AuxNs3157.AuxNs210.AuxNs3435.of_mvpoly_option_lem_19 aux_sym_6395).2 k
  rw [aux_sym_5060] at h
  simpa using h

theorem coeff_of_poly_lem_2 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem card_eq_of_matrix_lem {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem coeff_of_mvpoly_matrix_lem {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (h_step_10951 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h_step_15700 : h_step_10951.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 s (h_step_10951 i j)) (k : ℕ) :
    AuxNs3258 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((AuxNs3138.poly_le_of_mvpoly_matrix_lem_2 A).trans_lt hk)]
    exact mvpoly_lem_167 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * h_step_10951.charpoly.coeff k, ?_,
    AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (mvpoly_lem_205
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (coeff_of_mvpoly_matrix_lem_2 h_step_10951 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (card_eq_of_matrix_lem (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeff_of_poly_lem_2, coeff_C_mul, Fintype.card_fin] at h1
  rw [← h_step_15700, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem coeff_of_mvpoly_poly_lem_4 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, AuxNs3258 D x s (g.coeff i)) (i : ℕ) :
    AuxNs3258 D (x + 1) (D + s) ((polyDef_59 n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [polyDef_59, coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvpoly_lem_167 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
      (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, polyDef_59, coeff_smul, coeff_derivative,
      MvPolynomial.smul_eq_C_mul]
    have h1 : ((i : MvPolynomial σ ℚ) + 1) = MvPolynomial.C ((i : ℚ) + 1) := by simp
    rw [h1]
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    have key : (Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ) * (((n + 1) * e : ℕ) : ℚ) ^ x =
        (((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1)) := by
      simp only [eq_intCast]
      push_cast
      field_simp
      ring
    calc MvPolynomial.C ((Int.castRingHom ℚ) ((e * (i + 1) : ℕ) : ℤ)) *
          (MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ x) * g.coeff (i + 1))
        = MvPolynomial.C ((((n + 1) * e : ℕ) : ℚ) ^ (x + 1) * (((n : ℚ) + 1)⁻¹ * ((i : ℚ) + 1))) *
            g.coeff (i + 1) := by rw [← key, map_mul, mul_assoc]
      _ = _ := by simp only [map_mul]; ring
  · rw [Int.natAbs_natCast]
    calc e * (i + 1) ≤ (n + 1) * e := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      _ ≤ 2 ^ ((n + 1) * e) := Nat.lt_two_pow_self.le

theorem aux_eq_lem_1145 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem coeff_of_mvpoly_poly_lem {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, AuxNs3258 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    AuxNs3258 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((polyAevalDef_10 n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeff_of_mvpoly_poly_lem_4 hD hg hc
  choose H hH h_step_53716 using hh
  choose G hG h_step_4260 using hc
  let aux_sym_3535 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have h_step_30659 : aux_sym_3535.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      aux_decl_775 n (polyDef_59 n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [aux_sym_3535, aux_decl_775, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have h_step_8670 : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (D + s) (aux_sym_3535 i j) := by
    intro i j
    simp only [aux_sym_3535, Matrix.of_apply]
    split_ifs
    · exact AuxNs3157.AuxNs210.AuxNs3435.aux_lem_16499 (h_step_53716 i)
    · exact mvpoly_lem_205 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_83 _
  have aux_sym_5406 : ∀ m, (aux_sym_3535 ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      aux_decl_775 n (polyDef_59 n g) ^ m := fun m => by
    rw [Matrix.map_pow, h_step_30659, _root_.smul_pow]
  let h_step_10951 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • aux_sym_3535 ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have h_step_15700 : h_step_10951.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (aux_decl_775 n (polyDef_59 n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [h_step_10951]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
      Matrix.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have aux_sym_6094 := congrFun (congrFun (aux_sym_5406 m) i) j
    rw [Matrix.map_apply] at aux_sym_6094
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, aux_sym_6094, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, aux_eq_lem_1145 hm', pow_add, pow_add,
      pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have h_step_51502 : ∀ i j, aux_sym_5167.V.aux_sym_7037.aux_sym_388
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (h_step_10951 i j) := by
    intro i j
    simp only [h_step_10951, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := AuxNs3157.AuxNs210.AuxNs3435.sum_of_mvpoly_lem_2 (Finset.range (n + 2)) _
        fun m hm => AuxNs3157.AuxNs210.AuxNs3435.aux_sym_6714 (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754 (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
          (AuxNs3157.AuxNs210.AuxNs3435.aux_lem_8754
        (mvpoly_lem_205 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (AuxNs3157.AuxNs210.AuxNs3435.mvpoly_lem_66 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_))
            (h_step_4260 (m + k)))
            (of_mvpoly_matrix_lem_30 h_step_8670 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := coeff_of_mvpoly_matrix_lem _ h_step_10951 h_step_15700 h_step_51502 i
  simpa [polyAevalDef_10] using this

theorem coeff_of_mvpoly_poly_lem_3 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, AuxNs3258 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    AuxNs3258 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((polyAevalDef_10 n k g).coeff i) := by
  refine (coeff_of_mvpoly_poly_lem hD hk hg hc hxs i).mono ?_
  have h_step_25156 : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
  have key : D * (x + (n + 1) * (x + 1)) +
      ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n) ≤
      12 * (n + 1) * (s + D) := by nlinarith
  calc _ = n * (D * (x + (n + 1) * (x + 1)) +
        ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 +
            n)) := by ring
    _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
    _ = _ := by ring

theorem mvpoly_poly_le_lem_67 {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, AuxNs3258 D x s (g.coeff i)) →
    ∀ q ∈ aux_decl_197 n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      AuxNs3258 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [aux_decl_197] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [aux_decl_197, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have h_step_4492 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
    have hF : 0 < n.factorial := Nat.factorial_pos n
    have hP : 0 < 13 ^ n := by positivity
    rw [Nat.factorial_succ, pow_succ 13 n]
    rcases hq with (⟨i, -, rfl⟩ | hq) | ⟨k, hk, hq⟩
    · refine ⟨x, ?_, (hc i).mono ?_⟩
      · have : 1 ≤ ((n + 1) * n.factorial) ^ 2 := Nat.one_le_pow _ _ (by positivity)
        nlinarith
      · have : 1 ≤ 13 ^ n * 13 * ((n + 1) * n.factorial) ^ 2 :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc s ≤ 1 * (s + D) := by omega
          _ ≤ _ := Nat.mul_le_mul_right _ this
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [aux_decl_197] at hq
      obtain ⟨x', hx', h'⟩ := mvpoly_poly_le_lem_67 hD0 n (x + 1) (D + s) (polyDef_59 n g) h_step_4492
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeff_of_mvpoly_poly_lem_4 hdvd hg hc) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h5 : 2 ≤ (n + 1) ^ 2 := by nlinarith
        have h4 : x + 1 + 1 ≤ (n + 1) ^ 2 * (x + 1) := by
          nlinarith [Nat.mul_le_mul_right (x + 1) h5]
        calc x' + 1 ≤ n.factorial ^ 2 * (x + 1 + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (D + s + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by
              have h5 : 2 ≤ 13 * (n + 1) ^ 2 := by nlinarith
              nlinarith [Nat.mul_le_mul_right (s + D) h5])
          _ = _ := by ring
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp hk
      have h_step_25156 : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := mvpoly_poly_le_lem_67 hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (polyAevalDef_10 n k g) h_step_4492
            (AuxNs3138.poly_le_of_mvpoly_matrix_lem_2 _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeff_of_mvpoly_poly_lem_3 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end AuxNs1950
end aux_sym_4781.aux_sym_9190.AuxNs4048
