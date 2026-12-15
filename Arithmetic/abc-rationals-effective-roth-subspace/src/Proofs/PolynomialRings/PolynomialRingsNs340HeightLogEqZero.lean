import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsStruct210

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville MvPolynomial

section Height

private theorem log_eq_zero_of_abs_lem {a : ℤ} (h : |(a : ℝ)| ≤ 1) : Arithmetic2.artinGaloisDef a = 0 := by
  rw [Arithmetic2.artinGaloisDef, max_eq_left h, Real.log_one]

private theorem log_abs_le_lem_8 (a b : ℤ) : Arithmetic2.artinGaloisDef (a + b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem mvpoly_poly_log_eq_zero_lem (a b : ℤ) : Arithmetic2.artinGaloisDef (a - b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b + Real.log 2 := by
  have h : Arithmetic2.artinGaloisDef (-b) = Arithmetic2.artinGaloisDef b := by rw [Arithmetic2.artinGaloisDef, Arithmetic2.artinGaloisDef, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact log_abs_le_lem_8 a (-b)

variable {σ : Type}

private theorem mvpoly_poly_coeff_eq_zero_lem_42 (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic2.artinGaloisDef ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_eq_zero_of_abs_lem
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem mvpoly_poly_log_eq_zero_lem_2 (m : σ →₀ ℕ) : Arithmetic2.artinGaloisDef ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply log_eq_zero_of_abs_lem
  rw [coeff_one]
  split_ifs <;> simp

private theorem log_coeff_le_of_mvpoly_poly_lem_6 (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    Arithmetic2.artinGaloisDef ((F - X i * X j).coeff m) ≤ Arithmetic2.artinGaloisDef (F.coeff m) + Real.log 2 := by
  have h := mvpoly_poly_log_eq_zero_lem (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvpoly_poly_coeff_eq_zero_lem_42, add_zero] at h
  rwa [coeff_sub]

private theorem mvpoly_poly_log_le_lem_8 (a b c d : σ) (m : σ →₀ ℕ) :
    Arithmetic2.artinGaloisDef ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := mvpoly_poly_log_eq_zero_lem ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := log_abs_le_lem_8 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [mvpoly_poly_coeff_eq_zero_lem_42, mvpoly_poly_coeff_eq_zero_lem_42] at h2
  rw [mvpoly_poly_log_eq_zero_lem_2] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem mvpoly_poly_tot_deg_le_lem_68 (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_714 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    mvpolyPolyDef_10 (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X polynomialRingsDef_282 ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem coeff_exists_of_mvpoly_poly_lem (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : PolynomialRingsStruct210 ι φ s →₀ ℕ) :
    (mvpolyPolyDef_10 w E U).coeff m = 0 ∨ ∃ a, (mvpolyPolyDef_10 w E U).coeff m = U.coeff a := by
  classical
  unfold mvpolyPolyDef_10
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (polynomialRingsDef_282 : PolynomialRingsStruct210 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, polynomialRingsDef_282, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem card_tot_deg_le_of_mvpoly_poly_lem_2 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (mvpolyPolyDef_10 (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_714]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem tot_deg_le_of_mvpoly_poly_lem_96 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : mvpolyPolySuppDef_94 w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem polynomial_rings_eq_lem_4224 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem artin_galois_eq_of_mvpoly_poly_lem_270 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : PolynomialRingsStruct210 ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x polynomialRingsDef_282 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (mvpolyPolyDef_10 (φ := φ) (s := s) w E U) = x polynomialRingsDef_282 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x polynomialRingsDef_282 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [polynomial_rings_prop_of_mvpoly_poly_lem_714, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, polynomial_rings_eq_lem_4224, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem witt_subspace_eq_lem_1580 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem polynomial_rings_le_lem_1084 {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    mvpolyPolyDef_696 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [mvpolyPolyDef_696, Nat.ceil_le, polynomialRingsDef_386]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem polynomial_rings_eq_zero_lem_360 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (val_eq_lem_462 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (val_eq_lem_462 : ℚ) -
      (val_eq_lem_462 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (val_eq_lem_462 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem polynomial_rings_eq_zero_lem_362 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (val_eq_lem_462 : ℤ) (hu : val_eq_lem_462 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % val_eq_lem_462 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % val_eq_lem_462) / val_eq_lem_462 : ℤ) : ℚ) /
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
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem polynomial_rings_prop_of_mvpoly_poly_lem_166 {IsAbsExistsPred382 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (h_le_hyp_10838 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ IsAbsExistsPred382)
    (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (i : PolynomialRingsStruct410 κ φ s) :
    Arithmetic2.ArtinGaloisNs60 (polynomialRingsDef_1110 k) Q' (polynomialRingsDef_464 k * J) (mvpolyPolyAbsDef_20 n k τ ρ u i) := by
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_le_hyp_12096 : 3 * J ≤ (polynomialRingsDef_464 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [polynomialRingsDef_464]
    push_cast
    nlinarith
  have h_log_le_hyp_894 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_ne_zero_hyp_604).trans (by linarith)
  have h_dvd_hyp_98 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have IsPolyCoeffNatDegLePred6 : k + (n + 1) * k ^ 2 * k ≤ polynomialRingsDef_1110 k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [polynomialRingsDef_1110]
    omega
  have h2 : 2 ≤ polynomialRingsDef_1110 k := by
    rw [polynomialRingsDef_1110]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, Arithmetic2.ArtinGaloisNs60 k IsAbsExistsPred382 J P →
      Arithmetic2.ArtinGaloisNs60 (polynomialRingsDef_1110 k) Q' J (mvpolyPolyDef_10 (φ := φ) (s := s) (mvpolyPolyDef_696 n k τ)
        (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) P) P) := fun P hP =>
    ⟨(card_tot_deg_le_of_mvpoly_poly_lem_2 _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (tot_deg_le_of_mvpoly_poly_lem_96 _ (polynomial_rings_le_lem_1084 fun l => (hC.1 l).2) _ hP.1) k).trans IsPolyCoeffNatDegLePred6,
      fun m => by
        rcases coeff_exists_of_mvpoly_poly_lem (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, log_eq_zero_of_abs_lem (by simp), mul_zero]
          exact h_ne_zero_hyp_604.trans h_le_hyp_10838
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change Arithmetic2.ArtinGaloisNs60 _ _ _ (mvpolyPolyDef_10 _ _ (u j f) - X (mvpolyPolyDef_1218 j f 0) * X (mvpolyPolyDef_1218
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (log_coeff_le_of_mvpoly_poly_lem_6 (mvpolyPolyDef_10 (φ := φ) (s := s)
        (mvpolyPolyDef_696 n k τ) (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) (u j f)) (u j f))
        (mvpolyPolyDef_1218 j f 0) (mvpolyPolyDef_1218 j f 1) m) h_ne_zero_hyp_604
      have := hc m
      nlinarith
    · change Arithmetic2.ArtinGaloisNs60 _ _ _ (X (mvpolyPolyDef_1218 j f 2) * X polynomialRingsDef_282 +
        X (mvpolyPolyDef_1218 j f 3) * X (mvpolyPolyDef_1218 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2) ((mvpoly_poly_tot_deg_le_lem_68 _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (mvpoly_poly_log_le_lem_8
        (mvpolyPolyDef_1218 j f 2 : PolynomialRingsStruct210 ι φ s) polynomialRingsDef_282 (mvpolyPolyDef_1218 j f 3) (mvpolyPolyDef_1218 j f 0) m)
        h_ne_zero_hyp_604
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_196 {IsAbsExistsPred382 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ)
    (i : PolynomialRingsStruct410 κ φ s) :
    aeval (fun l => (absMvpolyPolyDef_6 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyPolyDef_1046 n k q J τ z u l)
      (mvpolyPolyAbsDef_20 n k τ ρ u i) = 0 := by
  have polynomial_rings_eq_lem_1442 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : PolynomialRingsStruct210 ι φ s → ℚ :=
    fun l => (absMvpolyPolyDef_6 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyPolyDef_1046 n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x polynomialRingsDef_282 ^ mvpolyPolyDef_696 n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (mvpolyPolyLogDef n k q J * mvpolyPolyDef_696 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ mvpolyPolyLogDef n k q J) ^ mvpolyPolyDef_696 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => artin_galois_eq_of_mvpoly_poly_lem_270 (φ := φ) (s := s) (mvpolyPolyDef_696 n k τ)
    (mvpolyPolySuppDef_94 (mvpolyPolyDef_696 n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (mvpolyPolyDef_10 _ _ (ρ i)) = 0
    rw [hU, witt_subspace_eq_lem_1580, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (mvpolyPolyDef_10 _ _ (u j f) - X (mvpolyPolyDef_1218 j f 0) * X (mvpolyPolyDef_1218 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, witt_subspace_eq_lem_1580]
      exact polynomial_rings_eq_zero_lem_360 q _ _ _ polynomial_rings_eq_lem_1442 _
    · change aeval x (X (mvpolyPolyDef_1218 j f 2) * X polynomialRingsDef_282 +
        X (mvpolyPolyDef_1218 j f 3) * X (mvpolyPolyDef_1218 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact polynomial_rings_eq_zero_lem_362 q _ _ polynomial_rings_eq_lem_1442 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_236 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {IsAbsExistsPred382 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (matrix_eq_zero_lem_168 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ IsAbsExistsPred382) (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (hq : q.Prime)
    (h_le_hyp_12064 : (q : ℝ) ≤ 2 * (polynomialRingsDef_464 k * J) ^ 10) (i : PolynomialRingsStruct410 κ φ s) :
    Arithmetic2.ArtinGaloisNs60 (polynomialRingsDef_1110 k) Q' (polynomialRingsDef_464 k * J) (mvpolyPolyAbsDef_20 n k τ ρ u i) ∧
      aeval (fun l => (absMvpolyPolyDef_6 n k q J z u l : ℚ) / (q : ℚ) ^ mvpolyPolyDef_1046 n k q J τ z u l)
        (mvpolyPolyAbsDef_20 n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨polynomial_rings_prop_of_mvpoly_poly_lem_166 hk hnk (le_trans (by exact_mod_cast hN) matrix_eq_zero_lem_168) (by omega) hC i,
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_196 hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem polynomial_rings_eq_of_mvpoly_poly_lem_198 {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    absMvpolyPolyDef_6 n k q J z u (IsMvpolyPolyLtPred26 s j f) = eval z (u j f) := by
  simp only [IsMvpolyPolyLtPred26, hj, ↓reduceDIte]
  rfl

end ExplicitBounds.PolynomialRingsNs340
