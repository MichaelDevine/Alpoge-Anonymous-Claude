import Proofs.PolynomialRings.PolynomialRingsNs2266SuppLeMvpoly

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs2266
open Arithmetic2 Arithmetic2.Roth
open MvPolynomial

def mvpolyPolySuppDef_96 (d : ℕ) (f : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ i ∈ f.support, C (f.coeff i) * X 0 ^ i * X 1 ^ (d - i)

def IsMvpolyPolyLePred64 : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial (Fin 1) ℚ) :=
  finSuccEquiv ℚ 1

theorem polynomial_rings_prop_lem_1238 {d : ℕ} {β C0 C1 C0' h_step_hyp_54312 : ℝ} (h0 : C0 ≤ C0') (h1 : C1 ≤ h_step_hyp_54312)
    (hF : IsMvpolyPolyLogNeZeroPred d β C0 C1) : IsMvpolyPolyLogNeZeroPred d β C0' h_step_hyp_54312 := by
  intro F val_fld_1424 val_fld_2760 x y hxy diff_on_diff_exists_lem_8
  apply hF F val_fld_1424 val_fld_2760 x y hxy
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hxy (by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288])
  have hL := Real.log_nonneg (supp_le_of_mvpoly_poly_lem_18 hF0)
  nlinarith [mul_le_mul_of_nonneg_right h1 hL]

theorem supp_coeff_mem_of_poly_lem_2 (d : ℕ) (f : Polynomial ℤ) (x y : ℤ) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y = ∑ i ∈ f.support, f.coeff i * x ^ i * y ^ (d - i) := by
  simp [polynomial_rings_eq_of_mvpoly_poly_lem_288, mvpolyPolySuppDef_96, map_sum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

theorem polynomial_rings_eq_of_poly_nat_deg_lem_2 {K : Type*} [Field K] {d : ℕ} {f : Polynomial ℤ}
    (hd : f.natDegree ≤ d)
    (x y : ℤ) (hy : (y : K) ≠ 0) :
    ((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : K) = (y : K) ^ d * (f.map (Int.castRingHom K)).eval
        ((x : K) / y) := by
  rw [supp_coeff_mem_of_poly_lem_2, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
      Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have norm_le_lem_352 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h_step_hyp_37684 : (y : K) ^ d = (y : K) ^ i * (y : K) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' norm_le_lem_352]
  rw [h_step_hyp_37684, div_pow]
  simp only [eq_intCast]
  field_simp

theorem supp_coeff_mem_of_poly_lem (d : ℕ) (f : Polynomial ℤ) :
    mvpolyPolySuppDef_96 d f =
      ∑ i ∈ f.support, monomial (Finsupp.single 0 i + Finsupp.single 1 (d - i)) (f.coeff i) := by
  unfold mvpolyPolySuppDef_96
  apply Finset.sum_congr rfl
  intro i _
  first
  | rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one]
  | simp [X_pow_eq_monomial, C_mul_monomial, monomial_mul]

theorem coeff_eq_of_poly_lem (d : ℕ) (f : Polynomial ℤ) (k : ℕ) :
    (mvpolyPolySuppDef_96 d f).coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) = f.coeff k := by
  rw [supp_coeff_mem_of_poly_lem, MvPolynomial.coeff_sum]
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

theorem supp_mem_of_poly_lem_2 (d : ℕ) (f : Polynomial ℤ) : PolynomialRingsNs2010 (mvpolyPolySuppDef_96 d f) = coefficientNorm f := by
  have hinj : ∀ i ∈ f.support, ∀ j ∈ f.support,
      (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) =
        Finsupp.single (0 : Fin 2) j + Finsupp.single 1 (d - j) → i = j := by
    intro i _ j _ h
    have := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    simpa using this
  have hsub : (mvpolyPolySuppDef_96 d f).support ⊆
      f.support.image (fun i => Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (d - i)) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, supp_coeff_mem_of_poly_lem, coeff_sum] at hm
    obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [coeff_monomial] at coeff_ne_zero_of_val_lem
    split_ifs at coeff_ne_zero_of_val_lem with h
    · exact Finset.mem_image.mpr ⟨i, hi, h⟩
    · exact absurd rfl coeff_ne_zero_of_val_lem
  unfold PolynomialRingsNs2010 coefficientNorm
  rw [Finset.sum_subset hsub (fun m _ hm => by
    rw [MvPolynomial.mem_support_iff, not_not] at hm
    simp [hm])]
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_eq_of_poly_lem]

theorem polynomial_rings_prop_of_poly_nat_deg_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    (mvpolyPolySuppDef_96 d f).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i hi
  have norm_le_lem_352 : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h := ((isHomogeneous_C (σ := Fin 2) (f.coeff i)).mul
      (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) i)).mul
    (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) (d - i))
  have e : 0 + i + (d - i) = d := by omega
  rwa [e] at h

theorem mvpoly_poly_supp_mem_lem_60 (d : ℕ) (f : Polynomial ℤ) :
    MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f) =
      ∑ i ∈ f.support, C (f.coeff i : ℚ) * X 0 ^ i * X 1 ^ (d - i) := by
  simp [mvpolyPolySuppDef_96, map_sum]

theorem poly_eq_lem_136 (a : ℚ) (i j : ℕ) :
    IsMvpolyPolyLePred64 (C a * X 0 ^ i * X 1 ^ j) = Polynomial.C (C a * X 0 ^ j) * Polynomial.X ^ i := by
  have h0 : IsMvpolyPolyLePred64 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have h1 : IsMvpolyPolyLePred64 (X 1) = Polynomial.C (X 0) := by
    rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
    exact finSuccEquiv_X_succ
  have hc : IsMvpolyPolyLePred64 (C a) = Polynomial.C (C a) := by
    first
    | exact finSuccEquiv_C ..
    | (have h := IsMvpolyPolyLePred64.commutes a
       rw [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] at h
       exact h)
    | simp [IsMvpolyPolyLePred64, finSuccEquiv_apply]
  rw [map_mul, map_mul, map_pow, map_pow, h0, h1, hc, Polynomial.C_mul, Polynomial.C_pow]
  ring

theorem mvpoly_poly_prop_of_irred_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) :
    Squarefree (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f)) := by
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  obtain ⟨P, h_step_hyp_50862⟩ : ∃ P, P = IsMvpolyPolyLePred64
      (MvPolynomial.map (Int.castRingHom ℚ) (mvpolyPolySuppDef_96 d f)) :=
    ⟨_, rfl⟩
  have hP : P = ∑ i ∈ f.support, Polynomial.C
      (C (f.coeff i : ℚ) * X 0 ^ (d - i)) * Polynomial.X ^ i := by
    rw [h_step_hyp_50862, mvpoly_poly_supp_mem_lem_60, map_sum]
    simp only [poly_eq_lem_136]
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
      exact Polynomial.leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
    exact_mod_cast this
  have h_eq_hyp_4996 : P.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      have : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [hd]; exact_mod_cast hk)
      rw [hPc, this]
      simp
    · rw [hPc, Nat.sub_self, pow_zero, mul_one]
      simpa using hfd
  have h_step_hyp_57318 : P.leadingCoeff = C (f.coeff d : ℚ) := by
    rw [Polynomial.leadingCoeff, h_eq_hyp_4996, hPc, Nat.sub_self, pow_zero, mul_one]
  have h_val_hyp_196 : IsUnit P.leadingCoeff := by
    rw [h_step_hyp_57318]
    exact (isUnit_iff_ne_zero.mpr hfd).map C
  have h_step_hyp_1450 : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)) = f.map (Int.castRingHom ℚ) := by
    ext k
    rw [Polynomial.coeff_map, hPc, Polynomial.coeff_map]
    simp
  intro a ha
  obtain ⟨b, hb⟩ := ha
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A, A = IsMvpolyPolyLePred64 a := ⟨_, rfl⟩
  have hA : P = A * A * IsMvpolyPolyLePred64 b := by
    rw [h_step_hyp_50862, hb, map_mul, map_mul, h_step_hyp_60346]
  have h_not_hyp_8 : IsUnit A.leadingCoeff := by
    apply isUnit_of_dvd_unit _ h_val_hyp_196
    exact ⟨A.leadingCoeff * (IsMvpolyPolyLePred64 b).leadingCoeff, by
      rw [hA, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul]
      ring⟩
  have hm : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))) *
      (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)))
      ∣ f.map (Int.castRingHom ℚ) :=
    ⟨(IsMvpolyPolyLePred64 b).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ)), by
      rw [← h_step_hyp_1450, hA, Polynomial.map_mul, Polynomial.map_mul]⟩
  have hu := hirr.squarefree _ hm
  have IsPolyCoeffNatDegLePred6 : (A.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).natDegree = A.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (h_not_hyp_8.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℚ))).ne_zero
  have h0 : A.natDegree = 0 := by
    rw [← IsPolyCoeffNatDegLePred6]
    exact Polynomial.natDegree_eq_zero_of_isUnit hu
  have h_step_hyp_52618 : IsUnit A := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply Polynomial.isUnit_C.mpr
    have : A.leadingCoeff = A.coeff 0 := by rw [Polynomial.leadingCoeff, h0]
    rwa [← this]
  rw [h_step_hyp_60346] at h_step_hyp_52618
  simpa using h_step_hyp_52618.map IsMvpolyPolyLePred64.symm

theorem polynomial_rings_ne_zero_of_poly_irred_lem {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (h2 : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (x y : ℤ) (hy : y ≠ 0) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y ≠ 0 := by
  intro h0
  have polynomial_rings_eq_lem_3176 : (y : ℚ) ≠ 0 := by exact_mod_cast hy
  have h := polynomial_rings_eq_of_poly_nat_deg_lem_2 (K := ℚ) hd.le x y polynomial_rings_eq_lem_3176
  rw [h0, Int.cast_zero] at h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (f.map (Int.castRingHom ℚ)).IsRoot ((x : ℚ) / y) :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ polynomial_rings_eq_lem_3176)
  have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr witt_subspace_prop_of_mvpoly_poly_lem_138
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ))]
    exact hd
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, IsPolyCoeffNatDegLePred6] at h1
  have : d = 1 := by exact_mod_cast h1
  omega

theorem supp_coeff_mem_of_poly_lem_4 (f : Polynomial ℤ) (z : ℝ) :
    (f.map (Int.castRingHom ℝ)).eval z = ∑ i ∈ f.support, (f.coeff i : ℝ) * z ^ i := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp

theorem abs_le_of_poly_nat_deg_lem_2 {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hf : f ≠ 0)
    (hL : 1 ≤ coefficientNorm f) {α : ℝ} (hα : (f.map (Int.castRingHom ℝ)).eval α = 0) : |α| ≤ coefficientNorm f := by
  by_cases h1 : |α| ≤ 1
  · linarith
  push_neg at h1
  have hdm : d ∈ f.support := by
    rw [← hd]
    exact Polynomial.natDegree_mem_support_of_nonzero hf
  rw [supp_coeff_mem_of_poly_lem_4, ← Finset.add_sum_erase _ _ hdm] at hα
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
          have norm_le_lem_352 : i ≤ d := by
            have := Polynomial.le_natDegree_of_mem_supp i (Finset.mem_of_mem_erase hi)
            omega
          exact pow_le_pow_right₀ h1.le (by omega)
      _ = _ := by rw [Finset.sum_mul]
  have hsum : ∑ i ∈ f.support.erase d, |(f.coeff i : ℝ)| ≤ coefficientNorm f := by
    unfold coefficientNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => abs_nonneg _)
  have hpos : 0 < |α| ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : |α| ^ d = |α| * |α| ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : |α| * |α| ^ (d - 1) ≤ coefficientNorm f * |α| ^ (d - 1) := by
    rw [← hsplit]
    exact key.trans (mul_le_mul_of_nonneg_right hsum hpos.le)
  exact le_of_mul_le_mul_right h3 hpos

theorem abs_le_lem_24 {u v R : ℝ} (hR : 1 ≤ R) (hu : |u| ≤ R) (core_arithmetic_eq_lem_15176 : |v| ≤ R) :
    ∀ i : ℕ, |u ^ i - v ^ i| ≤ i * R ^ i * |u - v|
  | 0 => by simp
  | i + 1 => by
    have ih := abs_le_lem_24 hR hu core_arithmetic_eq_lem_15176 i
    have e : u ^ (i + 1) - v ^ (i + 1) = u * (u ^ i - v ^ i) + v ^ i * (u - v) := by ring
    have h_eq_hyp_7176 : |v ^ i| ≤ R ^ i := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) core_arithmetic_eq_lem_15176 i
    have h_integrable_hyp_56 : 0 ≤ R ^ i * |u - v| := mul_nonneg (pow_nonneg (by linarith) _) (abs_nonneg _)
    have h3 : R ^ i * |u - v| ≤ R ^ i * |u - v| * R := le_mul_of_one_le_right h_integrable_hyp_56 hR
    rw [e]
    calc |u * (u ^ i - v ^ i) + v ^ i * (u - v)| ≤ |u| * |u ^ i - v ^ i| + |v ^ i| * |u - v| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
      _ ≤ R * (i * R ^ i * |u - v|) + R ^ i * |u - v| :=
          add_le_add (mul_le_mul hu ih (abs_nonneg _) (by linarith))
            (mul_le_mul_of_nonneg_right h_eq_hyp_7176 (abs_nonneg _))
      _ ≤ ((i + 1 : ℕ) : ℝ) * R ^ (i + 1) * |u - v| := by
          push_cast
          rw [pow_succ]
          nlinarith [h3]

theorem abs_le_of_poly_nat_deg_lem {f : Polynomial ℤ} {d : ℕ} (hd : f.natDegree = d) {u v R : ℝ} (hR : 1 ≤ R)
    (hu : |u| ≤ R) (core_arithmetic_eq_lem_15176 : |v| ≤ R) :
    |(f.map (Int.castRingHom ℝ)).eval u - (f.map (Int.castRingHom ℝ)).eval v| ≤
      d * coefficientNorm f * R ^ d * |u - v| := by
  rw [supp_coeff_mem_of_poly_lem_4, supp_coeff_mem_of_poly_lem_4, ← Finset.sum_sub_distrib]
  calc |∑ i ∈ f.support, ((f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i)|
      ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ) * u ^ i - (f.coeff i : ℝ) * v ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (d * R ^ d * |u - v|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have norm_le_lem_352 : i ≤ d := by
          have := Polynomial.le_natDegree_of_mem_supp i hi
          omega
        calc |u ^ i - v ^ i| ≤ i * R ^ i * |u - v| := abs_le_lem_24 hR hu core_arithmetic_eq_lem_15176 i
          _ ≤ d * R ^ d * |u - v| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul (by exact_mod_cast norm_le_lem_352) (pow_le_pow_right₀ hR norm_le_lem_352)
              (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
    _ = d * coefficientNorm f * R ^ d * |u - v| := by
        rw [← Finset.sum_mul]
        unfold coefficientNorm
        ring

theorem polynomial_rings_prop_of_sqrt_lem {d : ℕ} {β C0 C1 A B : ℝ} (hd : 3 ≤ d) (hβ : 0 < β)
    (h_eq_hyp_6626 : β ≤ d - Real.sqrt (2 * d)) (val_fld_5594 : 0 ≤ C0) (val_fld_5610 : 0 ≤ C1)
    (hA : 4 * (d : ℝ) ≤ A * β) (hB : 4 * ((d : ℝ) + 1) ≤ B * β) (hF : IsMvpolyPolyLogNeZeroPred d β C0 C1) :
    IsPolyLogSqrtEqZeroPred d β (C0 + A + 4) (C1 + B) := by
  intro f hfd hirr α hα x y hy diff_on_diff_exists_lem_8
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have h_lt_hyp_842 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hF0 : polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y ≠ 0 := polynomial_rings_ne_zero_of_poly_irred_lem hfd
      (by omega) hirr x y hy.ne'
  have hLc : PolynomialRingsNs2010 (mvpolyPolySuppDef_96 d f) = coefficientNorm f := supp_mem_of_poly_lem_2 d f
  have val_fld_5668 : 1 ≤ coefficientNorm f := by
    rw [← hLc]
    apply supp_le_of_mvpoly_poly_lem_18
    intro h
    apply hF0
    rw [h]
    simp [polynomial_rings_eq_of_mvpoly_poly_lem_288]
  have h_log_abs_hyp_6 : 0 ≤ Real.log (coefficientNorm f) := Real.log_nonneg val_fld_5668
  have h_ne_zero_hyp_1368 : 0 ≤ A := by nlinarith
  have hB0 : 0 ≤ B := by nlinarith
  have h_log_height_hyp_32 : 4 + A + B * Real.log (coefficientNorm f) ≤ Real.log y := by
    nlinarith [mul_nonneg val_fld_5610 h_log_abs_hyp_6]
  have hy1 : (1 : ℝ) < y := by
    by_contra hc
    push_neg at hc
    have := Real.log_nonpos hY.le hc
    nlinarith [mul_nonneg hB0 h_log_abs_hyp_6]
  by_cases h1 : 1 ≤ |α - x / y|
  · have hs : 0 < Real.sqrt (2 * d) + 2 * β := by positivity
    calc (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg hy1 (by linarith)
      _ ≤ |α - x / y| := h1
  push_neg at h1
  have h_eq_zero_hyp_98 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have h_step_hyp_9590 : |α| ≤ coefficientNorm f := abs_le_of_poly_nat_deg_lem_2 hfd (by omega) core_arithmetic_eq_zero_lem_46 val_fld_5668 h_eq_zero_hyp_98
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := abs_le_of_poly_nat_deg_lem hfd (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR
      (by linarith : |α| ≤ coefficientNorm f + 1)
  rw [h_eq_zero_hyp_98, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have core_arithmetic_eq_lem_15176 := polynomial_rings_eq_of_poly_nat_deg_lem_2 (K := ℝ) hfd.le x y hY.ne'
  have h_step_hyp_13546 : |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
    rw [core_arithmetic_eq_lem_15176, abs_mul, abs_pow, abs_of_pos hY]
    exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)
  have hM : (y : ℝ) ≤ max |(x : ℝ)| |(y : ℝ)| := by
    rw [abs_of_pos hY]
    exact le_max_right _ _
  have h_diff_on_diff_eventually_hyp : C0 + C1 * Real.log (PolynomialRingsNs2010 (mvpolyPolySuppDef_96 d f)) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
    rw [hLc]
    have := Real.log_le_log hY hM
    nlinarith [mul_nonneg hB0 h_log_abs_hyp_6]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hF (mvpolyPolySuppDef_96 d f) (polynomial_rings_prop_of_poly_nat_deg_lem hfd.le)
    (mvpoly_poly_prop_of_irred_lem hfd hirr) x y hF0 h_diff_on_diff_eventually_hyp
  have h_diff_on_diff_hyp_14 : (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) ≤
      (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) :=
    Real.rpow_le_rpow hY.le hM (by linarith)
  have h_lt_hyp_998 : 0 < coefficientNorm f := by linarith
  have h_lt_hyp_346 : 0 < coefficientNorm f + 1 := by linarith
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d := mul_pos (mul_pos h_lt_hyp_842 h_lt_hyp_998)
      (pow_pos h_lt_hyp_346 d)
  have h_log_le_hyp_836 : Real.log d ≤ d - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_842
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have h_step_hyp_37910 : Real.log (coefficientNorm f + 1) ≤ 1 + Real.log (coefficientNorm f) := by
    have h2 : coefficientNorm f + 1 ≤ 2 * coefficientNorm f := by linarith
    have := Real.log_le_log h_lt_hyp_346 h2
    rw [Real.log_mul two_ne_zero h_lt_hyp_998.ne'] at this
    linarith
  have h_log_hyp_524 : Real.log ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d) ≤ 2 * d - 1 + (d + 1) * Real.log
      (coefficientNorm f) := by
    rw [Real.log_mul (mul_pos h_lt_hyp_842 h_lt_hyp_998).ne' (pow_ne_zero _ h_lt_hyp_346.ne'),
      Real.log_mul h_lt_hyp_842.ne' h_lt_hyp_998.ne', Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_37910 h_lt_hyp_842.le]
  have h_log_le_hyp_752 : 2 * d - 1 + (d + 1) * Real.log (coefficientNorm f) ≤ β * Real.log y := by
    nlinarith [mul_le_mul_of_nonneg_left h_log_height_hyp_32 hβ.le, mul_nonneg (sub_nonneg.mpr hB) h_log_abs_hyp_6,
      mul_nonneg (by linarith : (0 : ℝ) ≤ d + 1) h_log_abs_hyp_6]
  have key : (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d ≤ (y : ℝ) ^ β := by
    rw [← Real.log_le_log_iff h_ideal_norm_ideal_lt_hyp_12 (Real.rpow_pos_of_pos hY β), Real.log_rpow hY]
    linarith
  have matrix_linear_eq_lem_5150 : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) =
      (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hY, ← Real.rpow_add hY]
    congr 1
    ring
  have hpos : 0 < (y : ℝ) ^ d * (y : ℝ) ^ β := mul_pos (pow_pos hY d) (Real.rpow_pos_of_pos hY β)
  have hfin : (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) * ((y : ℝ) ^ d * (y : ℝ) ^ β) <
      |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by
    rw [matrix_linear_eq_lem_5150]
    calc (y : ℝ) ^ ((d : ℝ) - Real.sqrt (2 * d) - β)
        ≤ (max |(x : ℝ)| |(y : ℝ)|) ^ ((d : ℝ) - Real.sqrt (2 * d) - β) := h_diff_on_diff_hyp_14
      _ < |((polynomial_rings_eq_of_mvpoly_poly_lem_288 (mvpolyPolySuppDef_96 d f) x y : ℤ) : ℝ)| := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := h_step_hyp_13546
      _ ≤ (y : ℝ) ^ d * ((y : ℝ) ^ β * |α - x / y|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (abs_nonneg _))
              (pow_nonneg hY.le _)
      _ = |α - x / y| * ((y : ℝ) ^ d * (y : ℝ) ^ β) := by ring
  exact lt_of_mul_lt_mul_right hfin hpos.le

theorem polynomial_rings_eq_lem_766 : IsPolynomialRingsEqPred742 := by
  intro hR d hd β hβ h_eq_hyp_6626
  obtain ⟨C0, C1, hF⟩ := hR d hd β hβ h_eq_hyp_6626
  have h_ne_zero_hyp_1696 : β ≠ 0 := hβ.ne'
  refine ⟨max C0 0 + 4 * d / β + 4, max C1 0 + 4 * (d + 1) / β, ?_⟩
  exact polynomial_rings_prop_of_sqrt_lem hd hβ h_eq_hyp_6626 (le_max_right _ _) (le_max_right _ _)
    (le_of_eq (by field_simp)) (le_of_eq (by field_simp))
    (polynomial_rings_prop_lem_1238 (le_max_left _ _) (le_max_left _ _) hF)

end ExplicitBounds.PolynomialRingsNs2266
