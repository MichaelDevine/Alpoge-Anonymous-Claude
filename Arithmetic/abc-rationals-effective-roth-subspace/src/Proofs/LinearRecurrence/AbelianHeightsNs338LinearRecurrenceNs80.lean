import Proofs.LinearRecurrence.AbelianHeightsNs338SymbolsPolyMatrixCoeff
import Proofs.CombinatoricsGraph.AbelianHeightsNs338CombinatoricsGraphNs596
import Proofs.CombinatoricsGraph.PolynomialRingsNs54MvpolyPolySupp

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
open Arithmetic2
namespace LinearRecurrenceNs46
open Polynomial Arithmetic2.V.EffectiveForm

variable {σ : Type}

def LinearRecurrenceNs80 (D x s : ℕ) (q : MvPolynomial σ ℚ) : Prop :=
  ∃ F : MvPolynomial σ ℤ, F.map (Int.castRingHom ℚ) = MvPolynomial.C ((D : ℚ) ^ x) * q ∧
      Arithmetic2.V.EffectiveForm.Bounded2 s F

theorem mvpoly_poly_le_lem_260 (D y : ℕ) : D ^ y ≤ 2 ^ (D * y) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le y

theorem mvpoly_poly_eq_lem_1722 {D y g : ℕ} (h : D * y ≤ g) :
    Arithmetic2.V.EffectiveForm.Bounded2 g (MvPolynomial.C ((D : ℤ) ^ y) : MvPolynomial σ ℤ) :=
  MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (mvpoly_poly_le_lem_260 D y).trans (Nat.pow_le_pow_right (by norm_num) h))

theorem LinearRecurrenceNs80.mono {D x s s' : ℕ} {q : MvPolynomial σ ℚ} (h : LinearRecurrenceNs80 D x s q)
    (hs : s ≤ s') :
    LinearRecurrenceNs80 D x s' q := by
  obtain ⟨F, hF, hb⟩ := h
  exact ⟨F, hF, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 hs hb⟩

theorem mvpoly_poly_eq_lem_1434 (D x s : ℕ) : LinearRecurrenceNs80 D x s (0 : MvPolynomial σ ℚ) :=
  ⟨0, by simp, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 s⟩

theorem LinearRecurrenceNs80.core_arithmetic_prop_lem_18 {D x s : ℕ} {q : MvPolynomial σ ℚ} (h : LinearRecurrenceNs80 D x s q) (y : ℕ) :
    LinearRecurrenceNs80 D (x + y) (D * y + s) q := by
  obtain ⟨F, hF, hb⟩ := h
  refine ⟨MvPolynomial.C ((D : ℤ) ^ y) * F, ?_, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
      (mvpoly_poly_eq_lem_1722 le_rfl) hb⟩
  rw [map_mul, hF, MvPolynomial.map_C, ← mul_assoc, ← map_mul]
  simp [pow_add, mul_comm]

theorem linear_recurrence_prop_of_mvpoly_poly_lem_10 {n g h : ℕ} {A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 g (A i j)) (hB : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 h (B i j))
    (i j : Fin n) :
    Arithmetic2.V.EffectiveForm.Bounded2 (g + h + n) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  simpa using MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _
      fun l _ => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (hA i l) (hB l j)

theorem linear_recurrence_prop_of_mvpoly_poly_lem_16 {n g : ℕ} {A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 g (A i j)) (m : ℕ) (i j : Fin n) :
    Arithmetic2.V.EffectiveForm.Bounded2 (m * (g + n)) ((A ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · rw [zero_mul, ← MvPolynomial.C_1]; exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by simp)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  | succ m ih =>
    rw [pow_succ]
    exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (le_of_eq
        (by ring)) (linear_recurrence_prop_of_mvpoly_poly_lem_10 (fun i j => ih i j) hA i j)

theorem poly_eq_of_mvpoly_lem_140 (P : MvPolynomial σ ℤ) :
    MvPolynomial.optionEquivLeft ℤ σ (MvPolynomial.rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

theorem coeff_prop_of_mvpoly_poly_lem_24 {n s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (hA : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 s (A i j)) (k : ℕ) :
    Arithmetic2.V.EffectiveForm.Bounded2 (n * (s + 2 + n)) (A.charpoly.coeff k) := by
  classical
  let B : Matrix (Fin n) (Fin n) (MvPolynomial (Option σ) ℤ) := fun i j =>
    (if i = j then MvPolynomial.X none else 0) - MvPolynomial.rename some (A i j)
  have hB : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 (s + 2) (B i j) := by
    intro i j
    simp only [B, sub_eq_add_neg]
    split_ifs
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
        (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _))
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190
            (by omega) (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20
                (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hA i j) _)))
    · rw [zero_add]; exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega)
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20
              (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 (hA i j) _))
  have diff_det_eq_of_matrix_lem_6 := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.det_card_prop_of_mvpoly_poly_lem_8 B hB
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.optionEquivLeft ℤ σ B.det = A.charpoly := by
    rw [AlgEquiv.map_det, Matrix.charpoly]
    congr 1
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij
      change MvPolynomial.optionEquivLeft ℤ σ (B i i) = _
      simp [B, Matrix.charmatrix_apply, poly_eq_of_mvpoly_lem_140,
          MvPolynomial.optionEquivLeft_X_none]
    · change MvPolynomial.optionEquivLeft ℤ σ (B i j) = _
      simp [B, Matrix.charmatrix_apply, hij, poly_eq_of_mvpoly_lem_140]
  have h := (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.combinatorics_graph_prop_of_mvpoly_poly_lem_118 diff_det_eq_of_matrix_lem_6).2 k
  rw [mvpoly_poly_coeff_eq_lem_106] at h
  simpa using h

theorem coeff_eq_lem_104 {R : Type} [CommRing R] (c : R) (p : R[X]) (i : ℕ) :
    (p.comp (C c * X)).coeff i = c ^ i * p.coeff i := by
  rw [comp, eval₂_eq_sum, Polynomial.sum_def, finsetSum_coeff]
  simp_rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro b _ hb; simp [Ne.symm hb]
  · intro hi; simp [notMem_support_iff.mp hi]

theorem card_eq_of_matrix_lem_6 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (c : R)
    (A : Matrix n n R) :
    (c • A).charpoly.comp (C c * X) = C (c ^ Fintype.card n) * A.charpoly := by
  have h := RingHom.map_det (Polynomial.compRingHom (C c * X)) (c • A).charmatrix
  rw [Matrix.charpoly, ← coe_compRingHom_apply, h, Matrix.charpoly, C_pow, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.smul_apply, mul_sub, C_mul]
  · simp [Matrix.charmatrix_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, C_mul]

theorem coeff_prop_of_mvpoly_poly_lem_8 {n D y s : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (h_matrix_hyp_2 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h_step_hyp_17798 : h_matrix_hyp_2.map (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) • A)
    (hs : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 s (h_matrix_hyp_2 i j)) (k : ℕ) :
    LinearRecurrenceNs80 D (n * y) (D * y * n + n * (s + 2 + n)) (A.charpoly.coeff k) := by
  by_cases hk : n < k
  · rw [coeff_eq_zero_of_natDegree_lt ((CombinatoricsGraphNs480.nat_deg_le_of_mvpoly_poly_lem_38 A).trans_lt hk)]
    exact mvpoly_poly_eq_lem_1434 _ _ _
  push Not at hk
  refine ⟨MvPolynomial.C ((D : ℤ) ^ (y * k)) * h_matrix_hyp_2.charpoly.coeff k, ?_,
    MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_eq_lem_1722
        (by rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hk))
      (coeff_prop_of_mvpoly_poly_lem_24 h_matrix_hyp_2 hs k)⟩
  have h1 := congrArg (fun p => p.coeff k)
      (card_eq_of_matrix_lem_6 (MvPolynomial.C ((D : ℚ) ^ y) : MvPolynomial σ ℚ) A)
  simp only [coeff_eq_lem_104, coeff_C_mul, Fintype.card_fin] at h1
  rw [← h_step_hyp_17798, Matrix.charpoly_map, coeff_map] at h1
  rw [map_mul, MvPolynomial.map_C]
  simp only [← map_pow, ← pow_mul] at h1
  simpa [mul_comm] using h1

theorem coeff_prop_of_mvpoly_poly_lem_34 {n D x s : ℕ} (hD : (n + 1) ∣ D) {g : (MvPolynomial σ ℚ)[X]}
    (hg : g.natDegree ≤ n + 1) (hc : ∀ i, LinearRecurrenceNs80 D x s (g.coeff i)) (i : ℕ) :
    LinearRecurrenceNs80 D (x + 1) (D + s) ((derivDef_54 n g).coeff i) := by
  by_cases hi : n + 1 < i + 1
  · rw [derivDef_54, coeff_smul, coeff_derivative,
        coeff_eq_zero_of_natDegree_lt (hg.trans_lt hi)]
    simpa using mvpoly_poly_eq_lem_1434 (σ := σ) D (x + 1) (D + s)
  push Not at hi
  obtain ⟨e, rfl⟩ := hD
  obtain ⟨F, hF, hb⟩ := hc (i + 1)
  refine ⟨MvPolynomial.C ((e * (i + 1) : ℕ) : ℤ) * F, ?_, MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 ?_) hb⟩
  · rw [map_mul, hF, MvPolynomial.map_C, derivDef_54, coeff_smul, coeff_derivative,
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

theorem linear_recurrence_eq_lem_56 {n m x : ℕ} (hm : m ≤ n + 1) :
    x + (n + 1) * (x + 1) = (n + 1 - m) * (x + 1) + x + (x + 1) * m := by
  obtain ⟨r, hr⟩ : ∃ r, n + 1 = m + r := ⟨n + 1 - m, by omega⟩
  rw [hr, show m + r - m = r by omega]
  ring

theorem coeff_prop_of_mvpoly_poly_lem {n D x s k : ℕ} (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, LinearRecurrenceNs80 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    LinearRecurrenceNs80 D (n * (x + (n + 1) * (x + 1)))
      (D * (x + (n + 1) * (x + 1)) * n +
        n * ((D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) + 2 + n))
      ((coeffAbsDef_4 n k g).coeff i) := by
  set ι := MvPolynomial.map (σ := σ) (Int.castRingHom ℚ)
  have hh := coeff_prop_of_mvpoly_poly_lem_34 hD hg hc
  choose H hH h_step_hyp_60686 using hh
  choose G hG h_eq_hyp_696 using hc
  let MatrixLinearNs942 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := Matrix.of fun i j =>
    if j.1 + 1 = n then -H i else if i.1 = j.1 + 1 then MvPolynomial.C ((D : ℤ) ^ (x + 1)) else 0
  have h_eq_hyp_5310 : MatrixLinearNs942.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) •
      polyMatrixCoeffDef_2 n (derivDef_54 n g) := by
    refine Matrix.ext fun i j => ?_
    simp only [MatrixLinearNs942, polyMatrixCoeffDef_2, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · rw [map_neg, hH, mul_neg]
    · simp [ι]
    · simp
  have h_step_hyp_9860 : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2 (D + s) (MatrixLinearNs942 i j) := by
    intro i j
    simp only [MatrixLinearNs942, Matrix.of_apply]
    split_ifs
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 (h_step_hyp_60686 i)
    · exact mvpoly_poly_eq_lem_1722 (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
    · exact MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m, (MatrixLinearNs942 ^ m).map ι = (MvPolynomial.C ((D : ℚ) ^ (x + 1)) : MvPolynomial σ ℚ) ^ m •
      polyMatrixCoeffDef_2 n (derivDef_54 n g) ^ m := fun m => by
    rw [Matrix.map_pow, h_eq_hyp_5310, _root_.smul_pow]
  let h_matrix_hyp_2 : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ) := ∑ m ∈ Finset.range (n + 2),
    (MvPolynomial.C ((D : ℤ) ^ ((n + 1 - m) * (x + 1)) * ((m + k).choose k : ℤ)) * G
        (m + k)) • MatrixLinearNs942 ^ m
  have hlt : (hasseDeriv k g).natDegree < n + 2 :=
    (natDegree_hasseDeriv_le _ _).trans_lt (by omega)
  have h_step_hyp_17798 : h_matrix_hyp_2.map ι = (MvPolynomial.C ((D : ℚ) ^ (x + (n + 1) * (x + 1))) : MvPolynomial σ ℚ) •
      aeval (polyMatrixCoeffDef_2 n (derivDef_54 n g)) (hasseDeriv k g) := by
    refine Matrix.ext fun i j => ?_
    simp only [h_matrix_hyp_2]
    rw [Matrix.map_apply, Matrix.smul_apply, aeval_eq_sum_range' hlt, Matrix.sum_apply,
      Matrix.sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have matrix_linear_eq_lem_7668 := congrFun (congrFun (deriv_coeff_nat_deg_le_lem_6 m) i) j
    rw [Matrix.map_apply] at matrix_linear_eq_lem_7668
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, matrix_linear_eq_lem_7668, map_mul, hG,
      hasseDeriv_coeff, Matrix.smul_apply, smul_eq_mul, linear_recurrence_eq_lem_56 hm', pow_add, pow_add,
      pow_mul]
    simp only [ι, map_mul, map_pow, eq_intCast, Int.cast_natCast, map_natCast]
    ring
  have h_log_hyp_526 : ∀ i j, Arithmetic2.V.EffectiveForm.Bounded2
      (D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n) + (n + 2)) (h_matrix_hyp_2 i j) := by
    intro i j
    simp only [h_matrix_hyp_2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have := MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.card_sum_mem_of_mvpoly_poly_lem_10 (Finset.range (n + 2)) _
        fun m hm => MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (g' :=
      D * ((n + 1) * (x + 1)) + (2 * n + 1) + s + (n + 1) * (D + s + n)) ?_
      (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
          (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300
        (mvpoly_poly_eq_lem_1722 (D := D) (y := (n + 1 - m) * (x + 1)) le_rfl)
        (MatrixLinearNs1236.PolynomialRingsNs54.CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (g := 2 * n + 1) (m := ((m + k).choose k : ℤ)) ?_))
            (h_eq_hyp_696 (m + k)))
            (linear_recurrence_prop_of_mvpoly_poly_lem_16 h_step_hyp_9860 m i j))
    · simpa [map_mul, mul_assoc] using this
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h1 : D * ((n + 1 - m) * (x + 1)) ≤ D * ((n + 1) * (x + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      have h2 : m * (D + s + n) ≤ (n + 1) * (D + s + n) := Nat.mul_le_mul_right _ hm'
      omega
    · have hm' : m ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := coeff_prop_of_mvpoly_poly_lem_8 _ h_matrix_hyp_2 h_step_hyp_17798 h_log_hyp_526 i
  simpa [coeffAbsDef_4] using this

theorem coeff_prop_of_mvpoly_poly_lem_30 {n D x s k : ℕ} (hD0 : 0 < D) (hD : (n + 1) ∣ D) (hk : k ≤ n)
    {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1) (hc : ∀ i, LinearRecurrenceNs80 D x s (g.coeff i))
    (hxs : D * x ≤ s) (i : ℕ) :
    LinearRecurrenceNs80 D (n * (x + (n + 1) * (x + 1))) (12 * n * (n + 1) * (s + D))
        ((coeffAbsDef_4 n k g).coeff i) := by
  refine (coeff_prop_of_mvpoly_poly_lem hD hk hg hc hxs i).mono ?_
  have h_le_hyp_7018 : n + 1 ≤ D := Nat.le_of_dvd hD0 hD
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

theorem mvpoly_poly_coeff_exists_lem_74 {D : ℕ} (hD0 : 0 < D) : ∀ (n x s : ℕ) (g : (MvPolynomial σ ℚ)[X]),
    n.factorial ∣ D → g.natDegree ≤ n → D * x ≤ s → (∀ i, LinearRecurrenceNs80 D x s (g.coeff i)) →
    ∀ q ∈ coeffAbsDef n g, ∃ x', x' + 1 ≤ n.factorial ^ 2 * (x + 1) ∧
      LinearRecurrenceNs80 D x' (13 ^ n * n.factorial ^ 2 * (s + D)) q
  | 0, _, _, _, _, _, _, _, q, hq => by simp [coeffAbsDef] at hq
  | n + 1, x, s, g, hfac, hg, hxs, hc, q, hq => by
    simp only [coeffAbsDef, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hq
    have hdvd : (n + 1) ∣ D := (Nat.dvd_factorial (by omega) le_rfl).trans hfac
    have h_dvd_hyp_16 : n.factorial ∣ D := (Nat.factorial_dvd_factorial (by omega)).trans hfac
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
      · simp [coeffAbsDef] at hq
      obtain ⟨x', hx', h'⟩ := mvpoly_poly_coeff_exists_lem_74 hD0 n (x + 1) (D + s) (derivDef_54 n g) h_dvd_hyp_16
        ((natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)))
        (by rw [mul_add, mul_one, add_comm]; exact Nat.add_le_add_left hxs D)
        (coeff_prop_of_mvpoly_poly_lem_34 hdvd hg hc) q hq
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
      have h_le_hyp_7018 : n + 1 ≤ D := Nat.le_of_dvd hD0 hdvd
      obtain ⟨x', hx', h'⟩ := mvpoly_poly_coeff_exists_lem_74 hD0 n (n * (x + (n + 1) * (x + 1)))
        (12 * n * (n + 1) * (s + D)) (coeffAbsDef_4 n k g) h_dvd_hyp_16
            (CombinatoricsGraphNs480.nat_deg_le_of_mvpoly_poly_lem_38 _)
        (by
          have h3 : (n + 1) * (D * x) ≤ (n + 1) * s := Nat.mul_le_mul_left _ hxs
          have key : D * (x + (n + 1) * (x + 1)) ≤ 12 * (n + 1) * (s + D) := by nlinarith
          calc D * (n * (x + (n + 1) * (x + 1))) = n * (D * (x + (n + 1) * (x + 1))) := by ring
            _ ≤ n * (12 * (n + 1) * (s + D)) := Nat.mul_le_mul_left _ key
            _ = _ := by ring)
        (coeff_prop_of_mvpoly_poly_lem_30 hD0 hdvd hk' hg hc hxs) q hq
      refine ⟨x', ?_, h'.mono ?_⟩
      · have h4 : n * (x + (n + 1) * (x + 1)) + 1 ≤ (n + 1) ^ 2 * (x + 1) := by nlinarith
        calc x' + 1 ≤ n.factorial ^ 2 * (n * (x + (n + 1) * (x + 1)) + 1) := hx'
          _ ≤ n.factorial ^ 2 * ((n + 1) ^ 2 * (x + 1)) := Nat.mul_le_mul_left _ h4
          _ = ((n + 1) * n.factorial) ^ 2 * (x + 1) := by ring
      · calc 13 ^ n * n.factorial ^ 2 * (12 * n * (n + 1) * (s + D) + D) ≤
              13 ^ n * n.factorial ^ 2 * (13 * (n + 1) ^ 2 * (s + D)) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          _ = _ := by ring

end LinearRecurrenceNs46
end ExplicitBounds.PolynomialRingsNs1930.AbelianHeightsNs338
