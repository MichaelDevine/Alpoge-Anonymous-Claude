import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExistsPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial

section h_step_hyp_13030
variable {R : Type} [CommRing R] {r : ℕ}

private def mvpolyPolyIdealDef_186 (R : Type) [CommRing R] (r m : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {η | ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0}
  add_mem' := by
    intro a b ha hb μ hμ
    simp [ha μ hμ, hb μ hμ]
  zero_mem' := by
    intro μ _
    simp
  smul_mem' := by
    classical
    intro c η hη μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp
    rw [map_add] at h
    have h2 : p.2.degree < m := by omega
    simp [hη _ h2]

private theorem coeff_deg_eq_zero_of_mvpoly_poly_lem {m : ℕ} {η : MvPolynomial (Fin r) R} :
    η ∈ mvpolyPolyIdealDef_186 R r m ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < m → η.coeff μ = 0 :=
  Iff.rfl

private theorem matrix_linear_le_of_mvpoly_poly_lem_40 (η : MvPolynomial (Fin r) R) : η ∈ mvpolyPolyIdealDef_186 R r 0 :=
  coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun _ h => absurd h (Nat.not_lt_zero _)

private theorem mvpoly_poly_le_lem_186 {a b : ℕ} (h : a ≤ b) : mvpolyPolyIdealDef_186 R r b ≤ mvpolyPolyIdealDef_186 R r a :=
  fun _ hη => coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun μ hμ => coeff_deg_eq_zero_of_mvpoly_poly_lem.1 hη μ (lt_of_lt_of_le hμ h)

private theorem matrix_linear_mem_of_mvpoly_poly_lem_84 {a b : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ mvpolyPolyIdealDef_186 R r a) (hy : y ∈ mvpolyPolyIdealDef_186 R r b) : x * y ∈ mvpolyPolyIdealDef_186 R r (a + b) := by
  classical
  refine coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun μ hμ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h := congrArg Finsupp.degree hp
  rw [map_add] at h
  rcases lt_or_ge p.1.degree a with h1 | h1
  · simp [coeff_deg_eq_zero_of_mvpoly_poly_lem.1 hx _ h1]
  · have h2 : p.2.degree < b := by omega
    simp [coeff_deg_eq_zero_of_mvpoly_poly_lem.1 hy _ h2]

private theorem mvpoly_poly_mem_lem_162 (i : Fin r) :
    (X i : MvPolynomial (Fin r) R) ∈ mvpolyPolyIdealDef_186 R r 1 := by
  refine coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp

private theorem deg_mem_lem_10 (ν : Fin r →₀ ℕ) (c : R) :
    monomial ν c ∈ mvpolyPolyIdealDef_186 R r ν.degree := by
  classical
  refine coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun μ hμ => ?_
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    exact absurd hμ (lt_irrefl _)
  · rfl

private theorem matrix_linear_mem_of_mvpoly_poly_lem_198 {η : MvPolynomial (Fin r) R} {a : R} (h : η.coeff 0 = a) :
    η - C a ∈ mvpolyPolyIdealDef_186 R r 1 := by
  refine coeff_deg_eq_zero_of_mvpoly_poly_lem.2 fun μ hμ => ?_
  obtain rfl : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  simp [h]

private theorem matrix_linear_iff_of_mvpoly_poly_lem_24 {m : ℕ} {η η' : MvPolynomial (Fin r) R} :
    MatrixLinearTaylorNs6 m η η' ↔ η - η' ∈ mvpolyPolyIdealDef_186 R r m := by
  simp only [MatrixLinearTaylorNs6, coeff_deg_eq_zero_of_mvpoly_poly_lem, coeff_sub, sub_eq_zero]

private theorem sum_prod_mem_of_mvpoly_poly_lem_10 {ι : Type} (S : Finset ι) (a : ι → ℕ)
    (x y : ι → MvPolynomial (Fin r) R) (hx : ∀ k ∈ S, x k ∈ mvpolyPolyIdealDef_186 R r (a k))
    (hxy : ∀ k ∈ S, x k - y k ∈ mvpolyPolyIdealDef_186 R r (a k + 1)) :
    ∏ k ∈ S, x k ∈ mvpolyPolyIdealDef_186 R r (∑ k ∈ S, a k) ∧
      ∏ k ∈ S, x k - ∏ k ∈ S, y k ∈ mvpolyPolyIdealDef_186 R r (∑ k ∈ S, a k + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨matrix_linear_le_of_mvpoly_poly_lem_40 _, by simp⟩
  | insert k S hk ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hxy j (Finset.mem_insert_of_mem hj))
    have schemes_curves_mem_lem_272 := hx k (Finset.mem_insert_self k S)
    have core_arithmetic_eq_lem_1694 := hxy k (Finset.mem_insert_self k S)
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    refine ⟨matrix_linear_mem_of_mvpoly_poly_lem_84 schemes_curves_mem_lem_272 h1, ?_⟩
    have e : x k * ∏ j ∈ S, x j - y k * ∏ j ∈ S, y j =
        (x k - y k) * ∏ j ∈ S, x j + y k * (∏ j ∈ S, x j - ∏ j ∈ S, y j) := by ring
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · have h3 := matrix_linear_mem_of_mvpoly_poly_lem_84 core_arithmetic_eq_lem_1694 h1
      rwa [show a k + 1 + ∑ j ∈ S, a j = a k + ∑ j ∈ S, a j + 1 by ring] at h3
    · have hyk : y k ∈ mvpolyPolyIdealDef_186 R r (a k) := by
        have h4 := Ideal.sub_mem _ schemes_curves_mem_lem_272 (mvpoly_poly_le_lem_186 (Nat.le_succ _) core_arithmetic_eq_lem_1694)
        simpa using h4
      have h5 := matrix_linear_mem_of_mvpoly_poly_lem_84 hyk h2
      rwa [← add_assoc] at h5

private theorem matrix_linear_mem_of_mvpoly_poly_lem_128 {a : ℕ} {x y : MvPolynomial (Fin r) R}
    (hx : x ∈ mvpolyPolyIdealDef_186 R r a) (hxy : x - y ∈ mvpolyPolyIdealDef_186 R r (a + 1)) (n : ℕ) :
    x ^ n ∈ mvpolyPolyIdealDef_186 R r (n * a) ∧ x ^ n - y ^ n ∈ mvpolyPolyIdealDef_186 R r (n * a + 1) := by
  have h := sum_prod_mem_of_mvpoly_poly_lem_10 (Finset.range n) (fun _ => a) (fun _ => x) (fun _ => y)
    (fun _ _ => hx) (fun _ _ => hxy)
  simpa [Finset.prod_const, Finset.sum_const, Finset.card_range] using h

end h_step_hyp_13030

section Taylor
variable {F : Type} [Field F] {r : ℕ}

private theorem matrix_linear_eq_of_mvpoly_poly_lem_140 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (P + Q) = mvpolyPolyMvpolyDef_258 s P + mvpolyPolyMvpolyDef_258 s Q :=
  map_add (aeval fun i => C (s i) + X i) P Q

private theorem matrix_linear_eq_of_mvpoly_poly_lem_278 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyMvpolyDef_258 s (P * Q) = mvpolyPolyMvpolyDef_258 s P * mvpolyPolyMvpolyDef_258 s Q :=
  map_mul (aeval fun i => C (s i) + X i) P Q

private theorem matrix_linear_eq_of_mvpoly_poly_lem_54 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) (n : ℕ) :
    mvpolyPolyMvpolyDef_258 s (P ^ n) = mvpolyPolyMvpolyDef_258 s P ^ n :=
  map_pow (aeval fun i => C (s i) + X i) P n

private theorem prod_mem_of_mvpoly_poly_lem_34 {ι : Type} (s : Fin r → 𝓞 F) (S : Finset ι)
    (P : ι → MvPolynomial (Fin r) ℤ) : mvpolyPolyMvpolyDef_258 s (∏ k ∈ S, P k) = ∏ k ∈ S, mvpolyPolyMvpolyDef_258 s (P k) :=
  map_prod (aeval fun i => C (s i) + X i) P S

private theorem mvpoly_poly_coeff_eq_zero_lem_62 (s : Fin r → 𝓞 F) : mvpolyPolyMvpolyDef_258 s 0 = 0 :=
  map_zero (aeval fun i => C (s i) + X i)

private theorem coeff_eq_of_mvpoly_poly_lem_154 (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) :
    (mvpolyPolyMvpolyDef_258 s P).coeff 0 = aeval s P := by
  have h : (constantCoeff : MvPolynomial (Fin r) (𝓞 F) →+* 𝓞 F).toIntAlgHom.comp
      (aeval fun i => C (s i) + X i) = aeval s :=
    MvPolynomial.algHom_ext fun i => by simp
  exact DFunLike.congr_fun h P

private theorem mvpoly_poly_eq_of_matrix_lem_10 (s : Fin r → 𝓞 F) (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P)) (a : 𝓞 F) :
    ∃ P : MvPolynomial (Fin r) ℤ, aeval s P = a :=
  hs a

private def MatrixLinearTaylorNs4 (s : Fin r → 𝓞 F) (m : ℕ) (η : MvPolynomial (Fin r) (𝓞 F)) : Prop :=
  ∃ P, η - mvpolyPolyMvpolyDef_258 s P ∈ mvpolyPolyIdealDef_186 (𝓞 F) r m

private theorem matrix_linear_prop_of_mvpoly_poly_lem_420 (s : Fin r → 𝓞 F) {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : η ∈ mvpolyPolyIdealDef_186 (𝓞 F) r m) : MatrixLinearTaylorNs4 s m η :=
  ⟨0, by rwa [mvpoly_poly_coeff_eq_zero_lem_62, sub_zero]⟩

private theorem MatrixLinearTaylorNs4.add {s : Fin r → 𝓞 F} {m : ℕ} {η η' : MvPolynomial (Fin r) (𝓞 F)}
    (h : MatrixLinearTaylorNs4 s m η) (h' : MatrixLinearTaylorNs4 s m η') : MatrixLinearTaylorNs4 s m (η + η') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨P', hP'⟩ := h'
  refine ⟨P + P', ?_⟩
  rw [matrix_linear_eq_of_mvpoly_poly_lem_140, show η + η' - (mvpolyPolyMvpolyDef_258 s P + mvpolyPolyMvpolyDef_258 s P') =
    (η - mvpolyPolyMvpolyDef_258 s P) + (η' - mvpolyPolyMvpolyDef_258 s P') by ring]
  exact Ideal.add_mem _ hP hP'

private theorem sum_mem_of_mvpoly_poly_lem_114 {ι : Type} {s : Fin r → 𝓞 F} {m : ℕ} (S : Finset ι)
    (η : ι → MvPolynomial (Fin r) (𝓞 F)) (h : ∀ k ∈ S, MatrixLinearTaylorNs4 s m (η k)) :
    MatrixLinearTaylorNs4 s m (∑ k ∈ S, η k) :=
  Finset.sum_induction η (MatrixLinearTaylorNs4 s m) (fun _ _ => MatrixLinearTaylorNs4.add)
    (matrix_linear_prop_of_mvpoly_poly_lem_420 s (Submodule.zero_mem _)) h

private theorem MatrixLinearTaylorNs4.matrix_linear_eq_of_mvpoly_poly_lem_278 {s : Fin r → 𝓞 F} {m : ℕ} {η : MvPolynomial (Fin r) (𝓞 F)}
    (h : MatrixLinearTaylorNs4 s m η) (Q : MvPolynomial (Fin r) ℤ) : MatrixLinearTaylorNs4 s m (mvpolyPolyMvpolyDef_258 s Q * η) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Q * P, ?_⟩
  rw [Arithmetic2.AllDegreesForm.matrix_linear_eq_of_mvpoly_poly_lem_278, ← mul_sub]
  exact Ideal.mul_mem_left _ _ hP

private theorem deg_prop_of_mvpoly_poly_lem_2 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvpolyPolyMvpolyDef_258 s (Q i) ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 2) (μ : Fin r →₀ ℕ) (a : 𝓞 F) :
    MatrixLinearTaylorNs4 s (μ.degree + 1) (d ^ μ.degree * monomial μ a) := by
  obtain ⟨ArtinGaloisNs1868, hPa⟩ := mvpoly_poly_eq_of_matrix_lem_10 s hs a
  have h_mem_hyp_2866 : ∀ i, d * X i ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 1 := fun i =>
    Ideal.mul_mem_left _ _ (mvpoly_poly_mem_lem_162 i)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ i, (d * X i) ^ μ i ∈ mvpolyPolyIdealDef_186 (𝓞 F) r (μ i) ∧
      (d * X i) ^ μ i - mvpolyPolyMvpolyDef_258 s (Q i) ^ μ i ∈ mvpolyPolyIdealDef_186 (𝓞 F) r (μ i + 1) := fun i => by
    simpa using matrix_linear_mem_of_mvpoly_poly_lem_128 (h_mem_hyp_2866 i) (hQ i) (μ i)
  have mvpoly_poly_tot_deg_le_lem_206 := sum_prod_mem_of_mvpoly_poly_lem_10 μ.support μ (fun i => (d * X i) ^ μ i)
    (fun i => mvpolyPolyMvpolyDef_258 s (Q i) ^ μ i) (fun i _ => (deriv_coeff_nat_deg_le_lem_6 i).1) (fun i _ => (deriv_coeff_nat_deg_le_lem_6 i).2)
  rw [← Finsupp.degree_apply] at mvpoly_poly_tot_deg_le_lem_206
  have h_mem_hyp_3354 : C a - mvpolyPolyMvpolyDef_258 s ArtinGaloisNs1868 ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 1 := by
    have h := matrix_linear_mem_of_mvpoly_poly_lem_198 (R := 𝓞 F) (r := r) (a := a) (η := C a) (by simp)
    have h' := matrix_linear_mem_of_mvpoly_poly_lem_198 (R := 𝓞 F) (η := mvpolyPolyMvpolyDef_258 s ArtinGaloisNs1868)
      ((coeff_eq_of_mvpoly_poly_lem_154 s ArtinGaloisNs1868).trans hPa)
    simpa using Ideal.sub_mem _ h h'
  refine ⟨ArtinGaloisNs1868 * ∏ i ∈ μ.support, Q i ^ μ i, ?_⟩
  have e1 : d ^ μ.degree * monomial μ a = C a * ∏ i ∈ μ.support, (d * X i) ^ μ i := by
    rw [monomial_eq, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  rw [e1, Arithmetic2.AllDegreesForm.matrix_linear_eq_of_mvpoly_poly_lem_278, prod_mem_of_mvpoly_poly_lem_34]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_54]
  rw [show C a * ∏ i ∈ μ.support, (d * X i) ^ μ i -
      mvpolyPolyMvpolyDef_258 s ArtinGaloisNs1868 * ∏ i ∈ μ.support, mvpolyPolyMvpolyDef_258 s (Q i) ^ μ i =
      (C a - mvpolyPolyMvpolyDef_258 s ArtinGaloisNs1868) * ∏ i ∈ μ.support, (d * X i) ^ μ i +
        mvpolyPolyMvpolyDef_258 s ArtinGaloisNs1868 * (∏ i ∈ μ.support, (d * X i) ^ μ i -
          ∏ i ∈ μ.support, mvpolyPolyMvpolyDef_258 s (Q i) ^ μ i) by ring]
  refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ mvpoly_poly_tot_deg_le_lem_206.2)
  have h := matrix_linear_mem_of_mvpoly_poly_lem_84 h_mem_hyp_3354 mvpoly_poly_tot_deg_le_lem_206.1
  rwa [add_comm 1] at h

private theorem matrix_linear_prop_of_mvpoly_poly_lem_472 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {d : MvPolynomial (Fin r) (𝓞 F)} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, d * X i - mvpolyPolyMvpolyDef_258 s (Q i) ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 2) (j : ℕ)
    {η : MvPolynomial (Fin r) (𝓞 F)} (hη : η ∈ mvpolyPolyIdealDef_186 (𝓞 F) r j) :
    MatrixLinearTaylorNs4 s (j + 1) (d ^ j * η) := by
  rw [η.as_sum, Finset.mul_sum]
  refine sum_mem_of_mvpoly_poly_lem_114 _ _ fun ν _ => ?_
  rcases lt_trichotomy ν.degree j with h | h | h
  · rw [coeff_deg_eq_zero_of_mvpoly_poly_lem.1 hη ν h, monomial_zero, mul_zero]
    exact matrix_linear_prop_of_mvpoly_poly_lem_420 s (Submodule.zero_mem _)
  · subst h
    exact deg_prop_of_mvpoly_poly_lem_2 hs hQ ν _
  · exact matrix_linear_prop_of_mvpoly_poly_lem_420 s (Ideal.mul_mem_left _ _
      (mvpoly_poly_le_lem_186 (by omega) (deg_mem_lem_10 ν _)))

private theorem matrix_linear_prop_of_mvpoly_poly_lem_58 {s : Fin r → 𝓞 F} (hs : Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P))
    {h_mvpoly_poly_hyp_24 : MvPolynomial (Fin r) ℤ} {Q : Fin r → MvPolynomial (Fin r) ℤ}
    (hQ : ∀ i, mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 * X i - mvpolyPolyMvpolyDef_258 s (Q i) ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 2) (k : ℕ)
    (η : MvPolynomial (Fin r) (𝓞 F)) : MatrixLinearTaylorNs4 s k (mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ (k ^ 2) * η) := by
  induction k with
  | zero => exact matrix_linear_prop_of_mvpoly_poly_lem_420 s (matrix_linear_le_of_mvpoly_poly_lem_40 _)
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q', hQ'⟩ := matrix_linear_prop_of_mvpoly_poly_lem_472 hs hQ k hP
    refine ⟨h_mvpoly_poly_hyp_24 ^ (2 * k + 1) * P + h_mvpoly_poly_hyp_24 ^ (k + 1) * Q', ?_⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_140, Arithmetic2.AllDegreesForm.matrix_linear_eq_of_mvpoly_poly_lem_278, Arithmetic2.AllDegreesForm.matrix_linear_eq_of_mvpoly_poly_lem_278, matrix_linear_eq_of_mvpoly_poly_lem_54,
      matrix_linear_eq_of_mvpoly_poly_lem_54]
    rw [show mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ ((k + 1) ^ 2) * η -
        (mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ (2 * k + 1) * mvpolyPolyMvpolyDef_258 s P + mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ (k + 1) * mvpolyPolyMvpolyDef_258 s Q') =
        mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ (k + 1) * (mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ k * (mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 ^ (k ^ 2) * η -
          mvpolyPolyMvpolyDef_258 s P) - mvpolyPolyMvpolyDef_258 s Q') by ring]
    exact Ideal.mul_mem_left _ _ hQ'

private theorem abs_le_lem_2396 {m k : ℕ} (hm : 1 ≤ m) (h : m ^ 3 < k + m) : m ^ 2 ≤ k := by
  rcases Nat.lt_or_ge m 2 with h1 | h1
  · obtain rfl : m = 1 := by omega
    omega
  · have h2 : m ^ 2 * 2 ≤ m ^ 3 := by
      rw [show m ^ 3 = m ^ 2 * m by ring]
      exact Nat.mul_le_mul_left _ h1
    have h3 : 2 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h1
    omega

end Taylor

theorem abs_eq_lem_948 : MvpolyPolySurjStruct2 := by
  intro F _ _ r m s δ hs hδ η
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun μ hμ => absurd hμ (Nat.not_lt_zero _)⟩
  choose Q hQ using hδ
  obtain ⟨h_mvpoly_poly_hyp_24, h_step_hyp_54136⟩ := mvpoly_poly_eq_of_matrix_lem_10 s hs δ
  set d := mvpolyPolyMvpolyDef_258 s h_mvpoly_poly_hyp_24 with hd
  have hε : C δ - d ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 1 := by
    have h := matrix_linear_mem_of_mvpoly_poly_lem_198 (R := 𝓞 F) (r := r) (a := δ) (η := C δ) (by simp)
    have h' := matrix_linear_mem_of_mvpoly_poly_lem_198 (R := 𝓞 F) (η := d) ((coeff_eq_of_mvpoly_poly_lem_154 s h_mvpoly_poly_hyp_24).trans h_step_hyp_54136)
    simpa using Ideal.sub_mem _ h h'
  have h_step_hyp_19662 : ∀ i, d * X i - mvpolyPolyMvpolyDef_258 s (Q i) ∈ mvpolyPolyIdealDef_186 (𝓞 F) r 2 := fun i => by
    have h1 := matrix_linear_mem_of_mvpoly_poly_lem_84 hε (mvpoly_poly_mem_lem_162 (R := 𝓞 F) i)
    have h2 := (matrix_linear_iff_of_mvpoly_poly_lem_24 (R := 𝓞 F)).1 (hQ i)
    rw [show d * X i - mvpolyPolyMvpolyDef_258 s (Q i) =
      -((C δ - d) * X i) - (mvpolyPolyMvpolyDef_258 s (Q i) - C δ * X i) by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 h1) h2
  have h_eq_hyp_1326 : MatrixLinearTaylorNs4 s m (C (δ ^ m ^ 3) * η) := by
    rw [map_pow, show C δ = d + (C δ - d) by ring, add_pow, Finset.sum_mul]
    refine sum_mem_of_mvpoly_poly_lem_114 _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    by_cases artin_galois_eq_lem_8704 : m ≤ m ^ 3 - k
    · refine matrix_linear_prop_of_mvpoly_poly_lem_420 s ?_
      have h := (matrix_linear_mem_of_mvpoly_poly_lem_128 (y := C δ - d) hε
        (by rw [sub_self]; exact Submodule.zero_mem _) (m ^ 3 - k)).1
      rw [mul_one] at h
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      rw [show d ^ k * (C δ - d) ^ (m ^ 3 - k) * c * η =
        (C δ - d) ^ (m ^ 3 - k) * (d ^ k * c * η) by ring]
      exact Ideal.mul_mem_right _ _ (mvpoly_poly_le_lem_186 artin_galois_eq_lem_8704 h)
    · have core_arithmetic_eq_lem_1694 : m ^ 2 ≤ k := abs_le_lem_2396 hm (by omega)
      set c : MvPolynomial (Fin r) (𝓞 F) := ((m ^ 3).choose k : MvPolynomial (Fin r) (𝓞 F))
      have h := (matrix_linear_prop_of_mvpoly_poly_lem_58 hs h_step_hyp_19662 m ((C δ - d) ^ (m ^ 3 - k) * c * η)).matrix_linear_eq_of_mvpoly_poly_lem_278
        (h_mvpoly_poly_hyp_24 ^ (k - m ^ 2))
      rw [matrix_linear_eq_of_mvpoly_poly_lem_54, ← hd] at h
      convert h using 1
      rw [← Nat.sub_add_cancel core_arithmetic_eq_lem_1694, pow_add, Nat.add_sub_cancel]
      ring
  obtain ⟨P, hP⟩ := h_eq_hyp_1326
  exact ⟨P, (matrix_linear_iff_of_mvpoly_poly_lem_24 (R := 𝓞 F)).2 (by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 hP)⟩

end Arithmetic2.AllDegreesForm
