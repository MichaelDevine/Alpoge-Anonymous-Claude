import Proofs.MvPolynomial.MvpolyFinsetCoeffLe9

section

noncomputable section
namespace aux_sym_4781.AuxNs6682
open aux_sym_5167 aux_sym_5167.AuxNs191
open MvPolynomial

def mvpolyPolyCoeffDef_28 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def mvpolyPolyAlgHomDef_29 : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem aux_lem_20150 {d : ℕ} {β C0 C1 C0' h_step_48095 : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ h_step_48095)
    (hF : mvpolyLogSqrtDef d β C0 C1) : mvpolyLogSqrtDef d β C0' h_step_48095 := by
  intro F aux_sym_2568 aux_sym_4641 x y hxy aux_sym_5417
  apply hF F aux_sym_2568 aux_sym_4641 x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [aux_sym_2598])
  have hL := Real.log_nonneg (le_of_mvpoly_lem_173 hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem coeff_sum_eq_of_poly_lem_22 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [aux_sym_2598, mvpolyPolyCoeffDef_28, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem eval_eq_of_poly_lem_15 {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [coeff_sum_eq_of_poly_lem_22, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have aux_sym_3241 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h_step_33282 : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' aux_sym_3241]
  rw [h_step_33282, div_pow]
  simp only [eq_intCast]
  field_simp

theorem coeff_finsupp_mem_of_poly_lem (d : ℕ) (f : Polynomial ℤ) :
    mvpolyPolyCoeffDef_28 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold mvpolyPolyCoeffDef_28
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem coeff_finsupp_eq_of_poly_lem (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (mvpolyPolyCoeffDef_28 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [coeff_finsupp_mem_of_poly_lem, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [if_neg]
    intro h
    apply hik
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  · intro hk
    have : f.coeff k = 0 := by
      by_contra h
      exact hk (Polynomial.mem_support_iff.mpr h)
    simp [this]

theorem eq_of_poly_lem_282 (d : ℕ) (f : Polynomial ℤ) : aux_sym_9593 (mvpolyPolyCoeffDef_28 d f) = AuxNs382 f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (mvpolyPolyCoeffDef_28 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_finsupp_mem_of_poly_lem, coeff_sum] at hm
    obtain ⟨i, hi, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at aux_sym_8036
    split_ifs at aux_sym_8036 with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl aux_sym_8036
  unfold aux_sym_9593 AuxNs382
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_finsupp_eq_of_poly_lem]

theorem of_poly_lem_233 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (mvpolyPolyCoeffDef_28 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have aux_sym_3241 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem mvpoly_coeff_mem_of_poly_lem (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [mvpolyPolyCoeffDef_28, map_sum]

theorem poly_eq_lem_90 (a : ℚ) (i j : ℕ) :
    mvpolyPolyAlgHomDef_29 (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : mvpolyPolyAlgHomDef_29 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : mvpolyPolyAlgHomDef_29 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : mvpolyPolyAlgHomDef_29 (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := mvpolyPolyAlgHomDef_29.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [mvpolyPolyAlgHomDef_29, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem mvpoly_of_poly_lem_2 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f)) := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, h_step_45036⟩ : ∃ P, P = mvpolyPolyAlgHomDef_29
      (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolyCoeffDef_28 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [h_step_45036, mvpoly_coeff_mem_of_poly_lem, map_sum]
    simp only [poly_eq_lem_90]
  have hPc : ∀ k, P.coeff k = C (f.coeff k : ℚ) * X 0 ^ (d - k) := by
    intro k
    rw [hP, Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ∈ f.support
    · simp [hk]
    · have : f.coeff k = 0 := by
        by_contra h
        exact hk (Polynomial.mem_support_iff.mpr h)
      simp [hk, this]
  have hfd : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr aux_sym_706
    exact_mod_cast this
  have h_step_28935 : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have h_step_50731 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, h_step_28935, hPc, Nat.sub_self, pow_zero, mul_one]
  have h_step_32599 : IsUnit P.leadingCoeff := by
    rw [h_step_50731]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have h_step_1237 : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, h_step_53407⟩ : ∃ A, A = mvpolyPolyAlgHomDef_29 a := ⟨_, rfl⟩
  have hA : P = A * A * mvpolyPolyAlgHomDef_29 b := by
    rw [h_step_45036, hb, map_mul, map_mul, h_step_53407]
  have h_step_1139 : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ h_step_32599
    exact ⟨A.leadingCoeff * (mvpolyPolyAlgHomDef_29 b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(mvpolyPolyAlgHomDef_29 b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← h_step_1237, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have aux_sym_8921 : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (h_step_1139.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← aux_sym_8921]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have h_step_46591 : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [h_step_53407] at h_step_46591
  simpa using h_step_46591.map mvpolyPolyAlgHomDef_29.symm

theorem ne_zero_of_poly_lem_4 {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y ≠ 0 := by
  intro h0
  have aux_sym_4921 : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := eval_eq_of_poly_lem_15 (K := ℚ) hd.le x y aux_sym_4921
  rw [h0, Int.cast_zero] at h
  have aux_sym_5102 : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ aux_sym_4921)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr aux_sym_5102
  have aux_sym_8921 : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, aux_sym_8921] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem coeff_eval_eq_of_poly_lem_14 (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem le_of_poly_eval_lem_2 {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (aux_sym_1538 : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ AuxNs382 f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ AuxNs382 f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [coeff_eval_eq_of_poly_lem_14, ← Finset.add_sum_erase _ _ hdm] at hα
  have hcd : f.coeff d ≠ 0 := by
    rw [← hd]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hfd : 1 ≤ |(f.coeff d : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hcd
  have key : |α| ^ d ≤ (∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)|) * |α| ^ (d - 1) := by
    calc |α| ^ d ≤ |(f.coeff d : ℝ)| * |α| ^ d := le_mul_of_one_le_left
           (pow_nonneg (abs_nonneg _) _) hfd
      _ = |(f.coeff d : ℝ) * α ^ d| := by rw [abs_mul, abs_pow]
      _ = |∑ i ∈ f.support.erase d, (f.coeff i : ℝ) * α ^ i| := by
          rw [eq_neg_of_add_eq_zero_left hα, abs_neg]
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ) * α ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| * |α| ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul, abs_pow]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hi1 : i ≠ d := Finset.ne_of_mem_erase hi
          have aux_sym_3241 : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ AuxNs382 f := by
    unfold AuxNs382
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ AuxNs382 f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem aux_le_lem_116 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (aux_sym_6589 : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := aux_le_lem_116 hR hu aux_sym_6589 i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have h_step_41242 : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) aux_sym_6589 i
    have h_step_21673 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right h_step_21673 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right h_step_41242 (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem eval_le_of_poly_lem_5 {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (aux_sym_6589 : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * AuxNs382 f * R ^ d * |u - v| := by
  rw [coeff_eval_eq_of_poly_lem_14, coeff_eval_eq_of_poly_lem_14, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have aux_sym_3241 : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := aux_le_lem_116 hR hu aux_sym_6589 i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast aux_sym_3241) (pow_le_pow_right₀ hR aux_sym_3241)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * AuxNs382 f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold AuxNs382
        ring

theorem of_sqrt_lem {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (h_step_38061 : β ≤ d - Real.sqrt (2 * d)) (aux_sym_9176 : 0 ≤ C0) (aux_sym_9197 : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : mvpolyLogSqrtDef d β C0 C1) :
    polyLogSqrtDef d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy aux_sym_5417
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have h_step_21006 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y ≠ 0 := ne_zero_of_poly_lem_4 hfd
      (by omega) hirr x y hy.ne'
  have hLc : aux_sym_9593 (mvpolyPolyCoeffDef_28 d f) = AuxNs382 f := eq_of_poly_lem_282 d f
  have aux_sym_9303 : 1 ≤ AuxNs382 f := by
    rw [← hLc]
    apply le_of_mvpoly_lem_173
    intro h
    apply hF0
    rw [h]
    simp [aux_sym_2598]
  have h_step_19180 : 0 ≤ Real.log (AuxNs382 f) := Real.log_nonneg aux_sym_9303
  have h_step_37854 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have h_step_16264 : 4 + A + B * Real.log (AuxNs382 f) ≤ Real.log y := by
    nlinarith [mul_nonneg aux_sym_9197 h_step_19180]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 h_step_19180]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have h_step_33407 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_8430 : |α| ≤ AuxNs382 f := le_of_poly_eval_lem_2 hfd (by omega) aux_sym_706 aux_sym_9303 h_step_33407
  have hrR : |(x : ℝ) / y| ≤ AuxNs382 f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := eval_le_of_poly_lem_5 hfd (by linarith : (1 : ℝ) ≤ AuxNs382 f + 1) hrR
      (by linarith : |α| ≤ AuxNs382 f + 1)
  rw [h_step_33407, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have aux_sym_6589 := eval_eq_of_poly_lem_15 (K := ℝ) hfd.le x y hY.ne'
  have h_step_11949 : |((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) := by
    rw [aux_sym_6589, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have h_step_28198 : C0 + C1 * Real.log (aux_sym_9593 (mvpolyPolyCoeffDef_28 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 h_step_19180]
  have aux_sym_8976 := hF (mvpolyPolyCoeffDef_28 d f) (of_poly_lem_233 hfd.le)
    (mvpoly_of_poly_lem_2 hfd hirr) x y hF0 h_step_28198
  have h_step_20093 : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have h_step_25146 : 0 < AuxNs382 f := by linarith
  have h_step_8789 : 0 < AuxNs382 f + 1 := by linarith
  have h_step_30515 : 0 < (d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d := mul_pos (mul_pos h_step_21006 h_step_25146)
      (pow_pos h_step_8789 d)
  have h_step_40286 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_step_21006
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_step_33487 : Real.log (AuxNs382 f + 1) ≤ 1 + Real.log (AuxNs382 f) := by
    have h2 : AuxNs382 f + 1 ≤ 2 * AuxNs382 f := by linarith
    have := Real.log_le_log h_step_8789 h2
    rw [Real.log_mul two_ne_zero h_step_25146.ne'] at this
    linarith
  have h_step_51460 : Real.log ((d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (AuxNs382 f) := by
    rw [Real.log_mul (mul_pos h_step_21006 h_step_25146).ne' (pow_ne_zero _ h_step_8789.ne'),
      Real.log_mul h_step_21006.ne' h_step_25146.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left h_step_33487 h_step_21006.le]
  have h_step_36946 : 2 * d - 1 + (d + 1) * Real.log (AuxNs382 f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_16264 hβ.le, mul_nonneg (sub_nonneg.mpr hB) h_step_19180,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) h_step_19180]
  have key : (d : ℝ) * AuxNs382 f * (AuxNs382 f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff h_step_30515 (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have aux_sym_4200 : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [aux_sym_4200]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := h_step_20093
      _ < |((aux_sym_2598 (mvpolyPolyCoeffDef_28 d f) x y : ℤ) : ℝ)| := aux_sym_8976
      _ ≤ (y : ℝ) ^ d * (d * AuxNs382 f * (AuxNs382 f + 1) ^ d * |α - x / y|) := h_step_11949
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem aux_lem_3692 : auxDef_6657 := by
  intro hR d hd β hβ h_step_38061
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ h_step_38061
  have h_step_45916 : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact of_sqrt_lem hd hβ h_step_38061 (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (aux_lem_20150 (le_max_left _ _) (le_max_left _ _) hF)

end aux_sym_4781.AuxNs6682
