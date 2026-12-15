module
public import Proofs.AbelianHeights.CorollariesMvpolyPoly606

@[expose] public section

namespace Corollaries

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def contSumDef_12 (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem coeff_sum_mem_of_supp_lem_8 (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : contSumDef_12 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem coeff_sum_le_lem_10 (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ contSumDef_12 ν p := by
  rw [coeff_sum_mem_of_supp_lem_8 hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem polynomial_rings_eq_zero_lem_518 (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ contSumDef_12 ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem has_sum_norm_abs_le_lem : contSumDef_12 ν (0 : R[X]) = 0 := by
  simp [contSumDef_12]

private theorem polynomial_rings_eq_lem_4362 (hν : ν 0 = 0) (n : ℕ) (c : R) :
    contSumDef_12 ν (monomial n c) = ν c := by
  rw [coeff_sum_mem_of_supp_lem_8 hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem polynomial_rings_le_lem_1842 (hν : ν 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : contSumDef_12 ν (p + q) ≤ contSumDef_12 ν p + contSumDef_12 ν q := by
  rw [coeff_sum_mem_of_supp_lem_8 hν support_add,
    coeff_sum_mem_of_supp_lem_8 hν (subset_union_left (s₂ := q.support)),
    coeff_sum_mem_of_supp_lem_8 hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact matrix_linear_le_lem_250 _ _

private theorem sum_le_lem_1266 (hν : ν 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    contSumDef_12 ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, contSumDef_12 ν (f i) :=
  Finset.le_sum_of_subadditive (contSumDef_12 ν) has_sum_norm_abs_le_lem.le (polynomial_rings_le_lem_1842 hν matrix_linear_le_lem_250) s f

private theorem polynomial_rings_le_lem_476 (hν : ν 0 = 0) (matrix_linear_le_lem_250 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    contSumDef_12 ν (p * q) ≤ contSumDef_12 ν p * contSumDef_12 ν q := by
  have hpq : contSumDef_12 ν p * contSumDef_12 ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [contSumDef_12]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (sum_le_lem_1266 hν matrix_linear_le_lem_250 _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (sum_le_lem_1266 hν matrix_linear_le_lem_250 _ _).trans (sum_le_sum fun j _ => ?_)
  rw [polynomial_rings_eq_lem_4362 hν]
  exact hmul _ _

end Weight

section h_step_hyp_6456

private noncomputable def absDef_410 (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def IsCoreArithmeticLePred364 (p : ℤ[X]) : ℝ := contSumDef_12 absDef_410 p

private theorem polynomial_rings_eq_zero_lem_164 : absDef_410 0 = 0 := by simp [absDef_410]

private theorem polynomial_rings_le_lem_1846 (a b : ℤ) : absDef_410 (a + b) ≤ absDef_410 a + absDef_410 b := by
  simp only [absDef_410, Int.cast_add]; exact abs_add_le _ _

private theorem polynomial_rings_le_lem_70 (a b : ℤ) : absDef_410 (a * b) ≤ absDef_410 a * absDef_410 b := by
  simp [absDef_410, abs_mul]

private theorem polynomial_rings_eq_zero_lem_30 (a : ℤ) : 0 ≤ absDef_410 a := abs_nonneg _

private theorem polynomial_rings_eq_zero_lem_398 : IsCoreArithmeticLePred364 0 = 0 := has_sum_norm_abs_le_lem

private theorem core_arithmetic_ne_zero_lem_490 (p : ℤ[X]) : 0 ≤ IsCoreArithmeticLePred364 p :=
  polynomial_rings_eq_zero_lem_518 polynomial_rings_eq_zero_lem_30 p

private theorem polynomial_rings_le_lem_1820 (p q : ℤ[X]) : IsCoreArithmeticLePred364 (p + q) ≤ IsCoreArithmeticLePred364 p + IsCoreArithmeticLePred364 q :=
  polynomial_rings_le_lem_1842 polynomial_rings_eq_zero_lem_164 polynomial_rings_le_lem_1846 p q

private theorem abs_le_lem_1652 (p q : ℤ[X]) : IsCoreArithmeticLePred364 (p * q) ≤ IsCoreArithmeticLePred364 p * IsCoreArithmeticLePred364 q :=
  polynomial_rings_le_lem_476 polynomial_rings_eq_zero_lem_164 polynomial_rings_le_lem_1846 polynomial_rings_le_lem_70 p q

private theorem abs_eq_lem_502 (n : ℕ) (c : ℤ) : IsCoreArithmeticLePred364 (monomial n c) = |(c : ℝ)| :=
  polynomial_rings_eq_lem_4362 polynomial_rings_eq_zero_lem_164 n c

private theorem polynomial_rings_eq_lem_2972 : IsCoreArithmeticLePred364 1 = 1 := by
  rw [← monomial_zero_one, abs_eq_lem_502]; simp

private theorem abs_prod_le_lem_32 (u : ℤˣ) (p : ℤ[X]) : IsCoreArithmeticLePred364 (u • p) = IsCoreArithmeticLePred364 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [IsCoreArithmeticLePred364, contSumDef_12, absDef_410]

private theorem prod_le_lem_98 {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    IsCoreArithmeticLePred364 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsCoreArithmeticLePred364 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_rings_eq_lem_2972]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (abs_le_lem_1652 _ _).trans (mul_le_mul_of_nonneg_left ih (core_arithmetic_ne_zero_lem_490 _))

private theorem det_sum_le_of_matrix_lem_2 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    IsCoreArithmeticLePred364 M.det ≤ ∏ j, ∑ i, IsCoreArithmeticLePred364 (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc IsCoreArithmeticLePred364 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), IsCoreArithmeticLePred364 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ polynomial_rings_eq_zero_lem_398.le polynomial_rings_le_lem_1820 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, IsCoreArithmeticLePred364 (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [abs_prod_le_lem_32]; exact prod_le_lem_98 _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, IsCoreArithmeticLePred364 (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, IsCoreArithmeticLePred364 (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => core_arithmetic_ne_zero_lem_490 _

private theorem exp_le_of_sum_lem (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, IsCoreArithmeticLePred364 (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      contSumDef_12 IsCoreArithmeticLePred364 g := by
  classical
  simp only [apply_ite IsCoreArithmeticLePred364, polynomial_rings_eq_zero_lem_398]
  rw [← sum_filter, ← sum_image (f := fun t => IsCoreArithmeticLePred364 (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact coeff_sum_le_lem_10 polynomial_rings_eq_zero_lem_398 core_arithmetic_ne_zero_lem_490 g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem sum_le_lem_636 (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, IsCoreArithmeticLePred364 (sylvester f g m n i j) ≤ contSumDef_12 IsCoreArithmeticLePred364 f + contSumDef_12 IsCoreArithmeticLePred364 g := by
  have hf := polynomial_rings_eq_zero_lem_518 core_arithmetic_ne_zero_lem_490 f
  have hg := polynomial_rings_eq_zero_lem_518 core_arithmetic_ne_zero_lem_490 g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [exp_le_of_sum_lem g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [exp_le_of_sum_lem f j m (m + n)]

private theorem polynomial_rings_le_lem_1048 (f g : ℤ[X][X]) (m n : ℕ) :
    IsCoreArithmeticLePred364 (resultant f g m n) ≤
      (contSumDef_12 IsCoreArithmeticLePred364 f + contSumDef_12 IsCoreArithmeticLePred364 g) ^ (m + n) := by
  refine (det_sum_le_of_matrix_lem_2 _).trans ?_
  calc ∏ j, ∑ i, IsCoreArithmeticLePred364 (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (contSumDef_12 IsCoreArithmeticLePred364 f + contSumDef_12 IsCoreArithmeticLePred364 g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => core_arithmetic_ne_zero_lem_490 _)
          fun j _ => sum_le_lem_636 f g m n j
    _ = _ := by simp

end h_step_hyp_6456

section Resultant

private theorem polynomial_rings_eq_zero_of_deg_nat_deg_lem {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have polynomial_rings_eq_lem_1442 : q = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at coeff_ne_zero_of_val_lem
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at coeff_ne_zero_of_val_lem
    have h1 := (natDegree_lt_iff_degree_lt coeff_ne_zero_of_val_lem).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, polynomial_rings_eq_lem_1442⟩
  rw [polynomial_rings_eq_lem_1442, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra coeff_ne_zero_of_val_lem
    have h1 := (natDegree_lt_iff_degree_lt coeff_ne_zero_of_val_lem).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem nat_deg_ne_zero_lem_14 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_61964⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h_ne_zero_hyp_1302 : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, h_step_hyp_61964] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply core_arithmetic_eq_lem_15176
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val h_ne_zero_hyp_1302
  obtain ⟨hp0, polynomial_rings_eq_lem_1442⟩ := polynomial_rings_eq_zero_of_deg_nat_deg_lem f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext polynomial_rings_eq_lem_1442))

end Resultant

section Bivariate

private noncomputable def mvpolyPolyDef_654 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def mvpolyPolyDef_856 : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_900 (A : MvPolynomial (Fin 2) ℚ) : mvpolyPolyDef_856 (mvpolyPolyDef_654 ℚ A) = A := by
  have h : mvpolyPolyDef_856.comp (mvpolyPolyDef_654 ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_856, mvpolyPolyDef_654])
      (fun i => by fin_cases i <;> simp [mvpolyPolyDef_856, mvpolyPolyDef_654])
  exact congr($h A)

private theorem schemes_curves_eq_lem_1668 (p : ℚ[X][X]) : mvpolyPolyDef_654 ℚ (mvpolyPolyDef_856 p) = p := by
  have h1 : ((mvpolyPolyDef_654 ℚ).toRingHom.comp mvpolyPolyDef_856).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_856, mvpolyPolyDef_654]) (by simp [mvpolyPolyDef_856, mvpolyPolyDef_654])
  have h2 : (mvpolyPolyDef_654 ℚ).toRingHom.comp mvpolyPolyDef_856 = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [mvpolyPolyDef_856, mvpolyPolyDef_654])
  exact congr($h2 p)

private theorem mvpoly_poly_eq_lem_2546 (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    mvpolyPolyDef_654 R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [mvpolyPolyDef_654, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem supp_coeff_mem_of_mvpoly_poly_lem_128 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    mvpolyPolyDef_654 R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [mvpoly_poly_eq_lem_2546]

private theorem nat_deg_le_of_mvpoly_poly_lem_46 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (mvpolyPolyDef_654 R A).natDegree ≤ D := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_128]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem supp_coeff_le_of_mvpoly_poly_lem_62 (A : MvPolynomial (Fin 2) ℤ) :
    contSumDef_12 IsCoreArithmeticLePred364 (mvpolyPolyDef_654 ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [supp_coeff_mem_of_mvpoly_poly_lem_128]
  refine (sum_le_lem_1266 polynomial_rings_eq_zero_lem_398 polynomial_rings_le_lem_1820 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [polynomial_rings_eq_lem_4362 polynomial_rings_eq_zero_lem_398, abs_eq_lem_502]

private theorem mvpoly_poly_eq_lem_574 (A : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyDef_654 ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (mvpolyPolyDef_654 ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (mvpolyPolyDef_654 ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (mvpolyPolyDef_654 ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_654])
      (fun i => by fin_cases i <;> simp [mvpolyPolyDef_654])
  exact congr($h A)

private theorem mvpoly_poly_eq_lem_1186 {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (mvpolyPolyDef_654 ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (mvpolyPolyDef_654 ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyDef_654])
      (fun i => by fin_cases i <;> simp [mvpolyPolyDef_654])
  exact congr($h A)

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_126 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ mvpolyPolyDef_654 ℚ A) (hB : d ∣ mvpolyPolyDef_654 ℚ B) : IsUnit d := by
  have hu : IsUnit (mvpolyPolyDef_856 d) :=
    h (by simpa [polynomial_rings_eq_of_mvpoly_poly_lem_900] using map_dvd mvpolyPolyDef_856 hA)
      (by simpa [polynomial_rings_eq_of_mvpoly_poly_lem_900] using map_dvd mvpolyPolyDef_856 hB)
  simpa [schemes_curves_eq_lem_1668] using hu.map (mvpolyPolyDef_654 ℚ)

private theorem polynomial_rings_dvd_of_mvpoly_poly_lem_34 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : mvpolyPolyDef_654 ℚ B ∣ mvpolyPolyDef_654 ℚ A * q) : mvpolyPolyDef_654 ℚ B ∣ q := by
  have h1 : B ∣ A * mvpolyPolyDef_856 q := by
    simpa [polynomial_rings_eq_of_mvpoly_poly_lem_900] using map_dvd mvpolyPolyDef_856 hq
  simpa [schemes_curves_eq_lem_1668] using map_dvd (mvpolyPolyDef_654 ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem mvpoly_poly_eq_lem_30 {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : IsCoeffAbsMvpolyExistsPred H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz h_mem_hyp_3410 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact h_mem_hyp_3410 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem card_supp_le_of_mvpoly_poly_lem_30 {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem polynomial_rings_eq_lem_7200 : IsMvpolyPolyPrimeExistsPred76 := by
  intro A B D H hH hAB hAD hBD h_le_hyp_2816 h_lt_hyp_1598
  obtain ⟨A', hA', hAs, h_step_hyp_34548⟩ := mvpoly_poly_eq_lem_30 h_le_hyp_2816
  obtain ⟨B', hB', hBs, hBc⟩ := mvpoly_poly_eq_lem_30 h_lt_hyp_1598
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : mvpolyPolyDef_654 ℚ A = (mvpolyPolyDef_654 ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', mvpoly_poly_eq_lem_574]
  have hb : mvpolyPolyDef_654 ℚ B = (mvpolyPolyDef_654 ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', mvpoly_poly_eq_lem_574]
  have ham : (mvpolyPolyDef_654 ℚ A).natDegree = (mvpolyPolyDef_654 ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have artin_galois_exists_lem_376 : (mvpolyPolyDef_654 ℚ B).natDegree = (mvpolyPolyDef_654 ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (mvpolyPolyDef_654 ℚ A) (mvpolyPolyDef_654 ℚ B) (mvpolyPolyDef_654 ℤ A').natDegree
      (mvpolyPolyDef_654 ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (mvpolyPolyDef_654 ℤ A') (mvpolyPolyDef_654 ℤ B') (mvpolyPolyDef_654 ℤ A').natDegree
          (mvpolyPolyDef_654 ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have h_tot_deg_le_hyp_24 : (mvpolyPolyDef_654 ℤ A').natDegree ≤ D := nat_deg_le_of_mvpoly_poly_lem_46 ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have h_nat_deg_le_hyp_40 : (mvpolyPolyDef_654 ℤ B').natDegree ≤ D := nat_deg_le_of_mvpoly_poly_lem_46 ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have h_ne_zero_hyp_280 : 0 ≤ H := by linarith
  have h_step_hyp_3576 : contSumDef_12 IsCoreArithmeticLePred364 (mvpolyPolyDef_654 ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (supp_coeff_le_of_mvpoly_poly_lem_62 A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => h_step_hyp_34548 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (card_supp_le_of_mvpoly_poly_lem_30 hAD)
    exact mul_le_mul_of_nonneg_right hcard h_ne_zero_hyp_280
  have hwB : contSumDef_12 IsCoreArithmeticLePred364 (mvpolyPolyDef_654 ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (supp_coeff_le_of_mvpoly_poly_lem_62 B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (card_supp_le_of_mvpoly_poly_lem_30 hBD)
    exact mul_le_mul_of_nonneg_right hcard h_ne_zero_hyp_280
  refine ⟨resultant (mvpolyPolyDef_654 ℤ A') (mvpolyPolyDef_654 ℤ B') (mvpolyPolyDef_654 ℤ A').natDegree (mvpolyPolyDef_654 ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine nat_deg_ne_zero_lem_14 (mvpolyPolyDef_654 ℚ A) (mvpolyPolyDef_654 ℚ B) (polynomial_rings_dvd_of_mvpoly_poly_lem_34 hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← polynomial_rings_eq_of_mvpoly_poly_lem_900 B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (mvpolyPolyDef_654 ℚ))
    · rw [ham, artin_galois_exists_lem_376, hres, h0, map_zero]
  · change IsCoreArithmeticLePred364 _ ≤ _
    refine (polynomial_rings_le_lem_1048 _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (contSumDef_12 IsCoreArithmeticLePred364 (mvpolyPolyDef_654 ℤ A') + contSumDef_12 IsCoreArithmeticLePred364 (mvpolyPolyDef_654 ℤ B')) ^
          ((mvpolyPolyDef_654 ℤ A').natDegree + (mvpolyPolyDef_654 ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((mvpolyPolyDef_654 ℤ A').natDegree + (mvpolyPolyDef_654 ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (polynomial_rings_eq_zero_lem_518 core_arithmetic_ne_zero_lem_490 _)
            (polynomial_rings_eq_zero_lem_518 core_arithmetic_ne_zero_lem_490 _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y h_ne_zero_hyp_1368 hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (mvpolyPolyDef_654 ℤ A').natDegree = 0 ∧ (mvpolyPolyDef_654 ℤ B').natDegree = 0
    · exfalso
      have h_eq_hyp_7740 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have h_le_hyp_5088 := eq_C_of_natDegree_eq_zero (artin_galois_exists_lem_376.trans hmn.2)
      have hcop : IsRelPrime ((mvpolyPolyDef_654 ℚ A).coeff 0) ((mvpolyPolyDef_654 ℚ B).coeff 0) := by
        intro d h_sum_le_hyp_20 h_step_hyp_38314
        refine Polynomial.isUnit_C.mp (polynomial_rings_prop_of_mvpoly_poly_lem_126 hAB ?_ ?_)
        · rw [h_eq_hyp_7740]; exact map_dvd Polynomial.C h_sum_le_hyp_20
        · rw [h_le_hyp_5088]; exact map_dvd Polynomial.C h_step_hyp_38314
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((mvpolyPolyDef_654 ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← h_ne_zero_hyp_1368, ← mvpoly_poly_eq_lem_1186, h_eq_hyp_7740, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((mvpolyPolyDef_654 ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← mvpoly_poly_eq_lem_1186, h_le_hyp_5088, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (mvpolyPolyDef_654 ℚ A) (mvpolyPolyDef_654 ℚ B)
        ham.le artin_galois_exists_lem_376.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, mvpoly_poly_eq_lem_1186, mvpoly_poly_eq_lem_1186, h_ne_zero_hyp_1368, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end Corollaries
