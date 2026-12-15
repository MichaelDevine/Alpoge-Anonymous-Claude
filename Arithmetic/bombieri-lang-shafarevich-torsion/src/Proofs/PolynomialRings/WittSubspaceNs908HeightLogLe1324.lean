import Proofs.PolynomialRings.WittSubspaceNs908CardStruct148

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

section Height

theorem log_le_lem_1324 (a : ℤ) : 0 ≤ artinGaloisDef a := Real.log_nonneg (le_max_left _ _)

theorem log_eq_zero_of_abs_lem {a : ℤ} (h : |(a : ℝ)| ≤ 1) : artinGaloisDef a = 0 := by
  unfold artinGaloisDef
  rw [max_eq_left h, Real.log_one]

theorem log_le_lem_892 (a : ℤ) : artinGaloisDef (-a) = artinGaloisDef a := by
  unfold artinGaloisDef
  rw [Int.cast_neg, abs_neg]

theorem log_abs_le_lem_8 (a b : ℤ) : artinGaloisDef (a + b) ≤ artinGaloisDef a + artinGaloisDef b + Real.log 2 := by
  unfold artinGaloisDef
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem mvpoly_poly_log_eq_zero_lem (a b : ℤ) : artinGaloisDef (a - b) ≤ artinGaloisDef a + artinGaloisDef b + Real.log 2 := by
  rw [sub_eq_add_neg, ← log_le_lem_892 b]
  exact log_abs_le_lem_8 a (-b)

theorem mvpoly_poly_coeff_eq_zero_lem_42 {σ : Type} (i j : σ) (m : σ →₀ ℕ) : artinGaloisDef ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_eq_zero_of_abs_lem
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem mvpoly_poly_log_eq_zero_lem_2 {σ : Type} (m : σ →₀ ℕ) : artinGaloisDef ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_eq_zero_of_abs_lem
  rw [coeff_one]
  split_ifs <;> simp

theorem log_coeff_le_of_mvpoly_poly_lem_6 {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    artinGaloisDef ((F - X i * X j).coeff m) ≤ artinGaloisDef (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := mvpoly_poly_log_eq_zero_lem (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_poly_coeff_eq_zero_lem_42] at h
  linarith

theorem mvpoly_poly_log_le_lem_8 {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    artinGaloisDef ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := mvpoly_poly_log_eq_zero_lem ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_abs_le_lem_8 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_poly_coeff_eq_zero_lem_42, mvpoly_poly_coeff_eq_zero_lem_42] at h2
  rw [mvpoly_poly_log_eq_zero_lem_2] at h1
  linarith

theorem mvpoly_poly_tot_deg_le_lem_68 {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_812 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem polynomial_rings_eq_lem_2806 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, coreArithmeticDef_1746, Finsupp.single_apply] using this

theorem polynomial_rings_prop_of_mvpoly_poly_lem_434 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : PolynomialRingsStruct44 ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (coreArithmeticDef_1746 : PolynomialRingsStruct44 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (polynomial_rings_eq_lem_2806 w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_394 {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * artinGaloisDef (U.coeff a) ≤ J) (m : PolynomialRingsStruct44 ι φ s →₀ ℕ) :
    (Q : ℝ) * artinGaloisDef ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases polynomial_rings_prop_of_mvpoly_poly_lem_434 w E U m with h | ⟨a, h⟩
  · rw [h, log_eq_zero_of_abs_lem (by simp), mul_zero]
    exact matrix_eq_zero_lem_168
  · rw [h]
    exact hU a

theorem polynomial_rings_prop_of_mvpoly_poly_lem_886 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_812]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem polynomial_rings_le_lem_108 {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem polynomial_rings_le_of_mvpoly_poly_lem_66 (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ mvpolyPolySuppDef_14 w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem polynomial_rings_le_of_mvpoly_poly_lem_124 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    mvpolyPolySuppDef_14 w U ≤ B * d := by
  unfold mvpolyPolySuppDef_14
  refine Finset.sup_le fun a ha => (polynomial_rings_le_lem_108 w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem polynomial_rings_eq_lem_4224 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem polynomial_rings_prop_of_mvpoly_poly_lem_830 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : PolynomialRingsStruct44 ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x coreArithmeticDef_1746 ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x coreArithmeticDef_1746 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x coreArithmeticDef_1746 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_812, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, polynomial_rings_eq_lem_4224, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem witt_subspace_eq_lem_1580 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section CoreArithmeticNs2644

theorem artin_galois_le_lem_42 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold ackermannBound
  rw [Nat.ceil_le]
  unfold polynomialRingsDef_772
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem polynomial_rings_le_lem_912 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ polynomialRingsDef_150 k := by
  unfold polynomialRingsDef_150
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem polynomial_rings_le_lem_724 {k : ℕ} (hk : 1 ≤ k) : 2 ≤ polynomialRingsDef_150 k := by
  unfold polynomialRingsDef_150
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end CoreArithmeticNs2644

section Values

theorem polynomial_rings_eq_zero_lem_460 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (val_eq_lem_462 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (val_eq_lem_462 : ℚ) -
      (val_eq_lem_462 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (val_eq_lem_462 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem polynomial_rings_eq_zero_lem_276 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (val_eq_lem_462 : ℤ) (hu : val_eq_lem_462 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % val_eq_lem_462 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % val_eq_lem_462) / val_eq_lem_462 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((val_eq_lem_462 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have h_le_hyp_10526 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / val_eq_lem_462 = B
  push_cast
  rw [h_le_hyp_10526]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_440 {n s k IsAbsExistsPred382 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_le_hyp_10838 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ IsAbsExistsPred382)
    (hC : ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (i : PolynomialRingsStruct392 κ φ s) :
    ArtinGaloisNs60 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (mvpolyPolyAbsDef_80 n k τ ρ u i) := by
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h_lt_hyp_1466 : 0 ≤ J := h_ne_zero_hyp_604.trans h_le_hyp_10838
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_12096 : 3 * J ≤ (polynomialRingsDef_1130 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold polynomialRingsDef_1130
    push_cast
    nlinarith
  have h_log_le_hyp_894 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_ne_zero_hyp_604).trans (by linarith)
  have h_le_hyp_8318 : ∀ l, ackermannBound n k τ l ≤ (n + 1) * k ^ 2 := artin_galois_le_lem_42 n k τ (fun l => (hC.1 l).2)
  have IsPolyCoeffNatDegLePred6 := polynomial_rings_le_lem_912 hk hnk
  have h2 := polynomial_rings_le_lem_724 hk
  have h_step_hyp_40776 : ∀ P : MvPolynomial ι ℤ, ArtinGaloisNs60 k IsAbsExistsPred382 J P → ∀ a, (Q' : ℝ) * artinGaloisDef (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (log_le_lem_1324 _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, ArtinGaloisNs60 k IsAbsExistsPred382 J P →
      (hom (φ := φ) (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) P) P).totalDegree ≤ polynomialRingsDef_150 k ∧
      ∀ m, (Q' : ℝ) * artinGaloisDef ((hom (φ := φ) (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(polynomial_rings_prop_of_mvpoly_poly_lem_886 _ _ _ hP.1).trans ((Nat.add_le_add_left (polynomial_rings_le_of_mvpoly_poly_lem_124 _ h_le_hyp_8318 _ hP.1) k).trans IsPolyCoeffNatDegLePred6),
      polynomial_rings_prop_of_mvpoly_poly_lem_394 _ _ _ h_lt_hyp_1466 (h_step_hyp_40776 P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show ArtinGaloisNs60 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J)
        (hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_coeff_le_of_mvpoly_poly_lem_6
        (hom (φ := φ) (s := s) (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f)) (polynomialRingsDef_220 j f 0) (polynomialRingsDef_220 j f 1) m) h_ne_zero_hyp_604
      have h4 := hc m
      nlinarith
    · show ArtinGaloisNs60 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2) ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (mvpoly_poly_log_le_lem_8
          (polynomialRingsDef_220 j f 2 : PolynomialRingsStruct44 ι φ s) coreArithmeticDef_1746 (polynomialRingsDef_220 j f 3) (polynomialRingsDef_220 j f 0) m) h_ne_zero_hyp_604
        nlinarith

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_212 {n s k IsAbsExistsPred382 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (i : PolynomialRingsStruct392 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvpolyPolyAbsDef_80 n k τ ρ u i) = 0 := by
  have polynomial_rings_eq_lem_1442 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : PolynomialRingsStruct44 ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x coreArithmeticDef_1746 ^ ackermannBound n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (mvpolyPolyLogDef_4 n k q J * ackermannBound n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ mvpolyPolyLogDef_4 n k q J) ^ ackermannBound n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (ρ i)) (ρ i)) = 0
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_830 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => polynomial_rings_le_of_mvpoly_poly_lem_66 _ _ ha), witt_subspace_eq_lem_1580,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (ackermannBound n k τ) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) (u j f) - X (polynomialRingsDef_220 j f 0) * X (polynomialRingsDef_220 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        polynomial_rings_prop_of_mvpoly_poly_lem_830 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => polynomial_rings_le_of_mvpoly_poly_lem_66 _ _ ha), witt_subspace_eq_lem_1580]
      exact polynomial_rings_eq_zero_lem_460 q (mvpolyPolyLogDef_4 n k q J) (mvpolyPolyAbsDef_78 q z u j f) (mvpolyPolySuppDef_14 (ackermannBound n k τ) (u j f)) polynomial_rings_eq_lem_1442 _
    · show aeval x (X (polynomialRingsDef_220 j f 2) * X coreArithmeticDef_1746 + X (polynomialRingsDef_220 j f 3) * X (polynomialRingsDef_220 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact polynomial_rings_eq_zero_lem_276 q (mvpolyPolyLogDef_4 n k q J) (mvpolyPolyAbsDef_78 q z u j f) polynomial_rings_eq_lem_1442 _ hu.ne'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_290 {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (IsMvpolyPolyLtPred4 s j f) = eval z (u j f) := by
  rw [IsMvpolyPolyLtPred4, dif_pos hj]
  rfl

end Main

theorem polynomial_rings_le_lem_1390 : MvpolyPolyPrimeStruct4 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ IsAbsExistsPred382 Q' J z ρ u g τ γ q matrix_eq_zero_lem_168 matrix_linear_eq_lem_12664 hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have h_le_hyp_10838 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) matrix_eq_zero_lem_168
  exact ⟨fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_440 hk hnk h_le_hyp_10838 (by omega) hC i, polynomial_rings_eq_zero_of_mvpoly_poly_lem_212 q hq hC i⟩,
    fun j hj f => polynomial_rings_prop_of_mvpoly_poly_lem_290 z u hj f⟩

end Arithmetic2.E.WittSubspaceNs908
