module
public import Proofs.NumberField.NumberFieldMvpolyPoly105

@[expose] public section

namespace AuxNs3019

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def auxDef_6808 (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem coeff_sum_eq_of_poly_lem_21 (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : auxDef_6808 ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem coeff_sum_le_of_poly_lem_4 (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ auxDef_6808 ν p := by
  rw [coeff_sum_eq_of_poly_lem_21 hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem le_of_poly_lem_135 (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ auxDef_6808 ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem aux_lem_30420 : auxDef_6808 ν (0 : R[X]) = 0 := by
  simp [auxDef_6808]

private theorem aux_eq_lem_9826 (hν : ν 0 = 0) (n : ℕ) (c : R) :
    auxDef_6808 ν (monomial n c) = ν c := by
  rw [coeff_sum_eq_of_poly_lem_21 hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem le_of_poly_lem_124 (hν : ν 0 = 0) (aux_sym_1264 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : auxDef_6808 ν (p + q) ≤ auxDef_6808 ν p + auxDef_6808 ν q := by
  rw [coeff_sum_eq_of_poly_lem_21 hν support_add,
    coeff_sum_eq_of_poly_lem_21 hν (subset_union_left (s₂ := q.support)),
    coeff_sum_eq_of_poly_lem_21 hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact aux_sym_1264 _ _

private theorem sum_le_of_poly_finset_lem_8 (hν : ν 0 = 0) (aux_sym_1264 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    auxDef_6808 ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, auxDef_6808 ν (f i) :=
  Finset.le_sum_of_subadditive (auxDef_6808 ν) aux_lem_30420.le (le_of_poly_lem_124 hν aux_sym_1264) s f

private theorem le_of_poly_lem_31 (hν : ν 0 = 0) (aux_sym_1264 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    auxDef_6808 ν (p * q) ≤ auxDef_6808 ν p * auxDef_6808 ν q := by
  have hpq : auxDef_6808 ν p * auxDef_6808 ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [auxDef_6808]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (sum_le_of_poly_finset_lem_8 hν aux_sym_1264 _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (sum_le_of_poly_finset_lem_8 hν aux_sym_1264 _ _).trans (sum_le_sum fun j _ => ?_)
  rw [aux_eq_lem_9826 hν]
  exact hmul _ _

end Weight

section h_step_5643

private noncomputable def auxDef_10068 (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def auxDef_10149 (p : ℤ[X]) : ℝ := auxDef_6808 auxDef_10068 p

private theorem aux_eq_zero_lem_598 : auxDef_10068 0 = 0 := by simp [auxDef_10068]

private theorem aux_le_lem_10057 (a b : ℤ) : auxDef_10068 (a + b) ≤ auxDef_10068 a + auxDef_10068 b := by
  simp only [auxDef_10068, Int.cast_add]; exact abs_add_le _ _

private theorem aux_le_lem_301 (a b : ℤ) : auxDef_10068 (a * b) ≤ auxDef_10068 a * auxDef_10068 b := by
  simp [auxDef_10068, abs_mul]

private theorem aux_le_lem_510 (a : ℤ) : 0 ≤ auxDef_10068 a := abs_nonneg _

private theorem aux_eq_zero_lem_1690 : auxDef_10149 0 = 0 := aux_lem_30420

private theorem aux_sym_6618 (p : ℤ[X]) : 0 ≤ auxDef_10149 p :=
  le_of_poly_lem_135 aux_le_lem_510 p

private theorem le_of_poly_lem_122 (p q : ℤ[X]) : auxDef_10149 (p + q) ≤ auxDef_10149 p + auxDef_10149 q :=
  le_of_poly_lem_124 aux_eq_zero_lem_598 aux_le_lem_10057 p q

private theorem le_of_poly_lem_91 (p q : ℤ[X]) : auxDef_10149 (p * q) ≤ auxDef_10149 p * auxDef_10149 q :=
  le_of_poly_lem_31 aux_eq_zero_lem_598 aux_le_lem_10057 aux_le_lem_301 p q

private theorem aux_eq_lem_5283 (n : ℕ) (c : ℤ) : auxDef_10149 (monomial n c) = |(c : ℝ)| :=
  aux_eq_lem_9826 aux_eq_zero_lem_598 n c

private theorem aux_eq_lem_6658 : auxDef_10149 1 = 1 := by
  rw [← monomial_zero_one, aux_eq_lem_5283]; simp

private theorem eq_of_poly_lem_265 (u : ℤˣ) (p : ℤ[X]) : auxDef_10149 (u • p) = auxDef_10149 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [auxDef_10149, auxDef_6808, auxDef_10068]

private theorem prod_le_of_poly_finset_lem {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    auxDef_10149 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, auxDef_10149 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_6658]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (le_of_poly_lem_91 _ _).trans (mul_le_mul_of_nonneg_left ih (aux_sym_6618 _))

private theorem det_sum_le_of_poly_lem {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    auxDef_10149 M.det ≤ ∏ j, ∑ i, auxDef_10149 (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc auxDef_10149 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), auxDef_10149 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ aux_eq_zero_lem_1690.le le_of_poly_lem_122 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, auxDef_10149 (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [eq_of_poly_lem_265]; exact prod_le_of_poly_finset_lem _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, auxDef_10149 (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, auxDef_10149 (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => aux_sym_6618 _

private theorem sum_le_lem_35 (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, auxDef_10149 (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      auxDef_6808 auxDef_10149 g := by
  classical
  simp only [apply_ite auxDef_10149, aux_eq_zero_lem_1690]
  rw [← sum_filter, ← sum_image (f := fun t => auxDef_10149 (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact coeff_sum_le_of_poly_lem_4 aux_eq_zero_lem_1690 aux_sym_6618 g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem sum_le_of_poly_lem (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, auxDef_10149 (sylvester f g m n i j) ≤ auxDef_6808 auxDef_10149 f + auxDef_6808 auxDef_10149 g := by
  have hf := le_of_poly_lem_135 aux_sym_6618 f
  have hg := le_of_poly_lem_135 aux_sym_6618 g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [sum_le_lem_35 g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [sum_le_lem_35 f j m (m + n)]

private theorem poly_le_lem_106 (f g : ℤ[X][X]) (m n : ℕ) :
    auxDef_10149 (resultant f g m n) ≤
      (auxDef_6808 auxDef_10149 f + auxDef_6808 auxDef_10149 g) ^ (m + n) := by
  refine (det_sum_le_of_poly_lem _).trans ?_
  calc ∏ j, ∑ i, auxDef_10149 (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (auxDef_6808 auxDef_10149 f + auxDef_6808 auxDef_10149 g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => aux_sym_6618 _)
          fun j _ => sum_le_of_poly_lem f g m n j
    _ = _ := by simp

end h_step_5643

section Resultant

private theorem eq_zero_of_poly_lem_20 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have aux_sym_2439 : q = 0 := by
    by_contra aux_sym_8036
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at aux_sym_8036
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at aux_sym_8036
    have h1 := (natDegree_lt_iff_degree_lt aux_sym_8036).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, aux_sym_2439⟩
  rw [aux_sym_2439, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra aux_sym_8036
    have h1 := (natDegree_lt_iff_degree_lt aux_sym_8036).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem poly_ne_zero_lem_5 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, aux_sym_6589, h_step_54861⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have h_step_36299 : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, h_step_54861] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply aux_sym_6589
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val h_step_36299
  obtain ⟨hp0, aux_sym_2439⟩ := eq_zero_of_poly_lem_20 f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext aux_sym_2439))

end Resultant

section Bivariate

private noncomputable def mvpolyPolyAlgHomDef_17 (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def mvpolyPolyRingHomDef_12 : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem eq_of_mvpoly_lem_208 (A : MvPolynomial (Fin 2) ℚ) : mvpolyPolyRingHomDef_12 (mvpolyPolyAlgHomDef_17 ℚ A) = A := by
  have h : mvpolyPolyRingHomDef_12.comp (mvpolyPolyAlgHomDef_17 ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17])
      (fun i => by fin_cases i <;> simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17])
  exact congr($h A)

private theorem eq_of_poly_lem_114 (p : ℚ[X][X]) : mvpolyPolyAlgHomDef_17 ℚ (mvpolyPolyRingHomDef_12 p) = p := by
  have h1 : ((mvpolyPolyAlgHomDef_17 ℚ).toRingHom.comp mvpolyPolyRingHomDef_12).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17]) (by simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17])
  have h2 : (mvpolyPolyAlgHomDef_17 ℚ).toRingHom.comp mvpolyPolyRingHomDef_12 = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [mvpolyPolyRingHomDef_12, mvpolyPolyAlgHomDef_17])
  exact congr($h2 p)

private theorem mvpoly_eq_lem_226 (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    mvpolyPolyAlgHomDef_17 R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [mvpolyPolyAlgHomDef_17, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem coeff_sum_eq_of_mvpoly_lem_55 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    mvpolyPolyAlgHomDef_17 R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [mvpoly_eq_lem_226]

private theorem poly_le_of_mvpoly_lem_20 (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (mvpolyPolyAlgHomDef_17 R A).natDegree ≤ D := by
  rw [coeff_sum_eq_of_mvpoly_lem_55]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem coeff_sum_le_of_mvpoly_lem_15 (A : MvPolynomial (Fin 2) ℤ) :
    auxDef_6808 auxDef_10149 (mvpolyPolyAlgHomDef_17 ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [coeff_sum_eq_of_mvpoly_lem_55]
  refine (sum_le_of_poly_finset_lem_8 aux_eq_zero_lem_1690 le_of_poly_lem_122 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [aux_eq_lem_9826 aux_eq_zero_lem_1690, aux_eq_lem_5283]

private theorem mvpoly_lem_73 (A : MvPolynomial (Fin 2) ℤ) :
    mvpolyPolyAlgHomDef_17 ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (mvpolyPolyAlgHomDef_17 ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (mvpolyPolyAlgHomDef_17 ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (mvpolyPolyAlgHomDef_17 ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyAlgHomDef_17])
      (fun i => by fin_cases i <;> simp [mvpolyPolyAlgHomDef_17])
  exact congr($h A)

private theorem mvpoly_poly_lem_33 {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (mvpolyPolyAlgHomDef_17 ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (mvpolyPolyAlgHomDef_17 ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [mvpolyPolyAlgHomDef_17])
      (fun i => by fin_cases i <;> simp [mvpolyPolyAlgHomDef_17])
  exact congr($h A)

private theorem of_mvpoly_poly_lem_12 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ mvpolyPolyAlgHomDef_17 ℚ A) (hB : d ∣ mvpolyPolyAlgHomDef_17 ℚ B) : IsUnit d := by
  have hu : IsUnit (mvpolyPolyRingHomDef_12 d) :=
    h (by simpa [eq_of_mvpoly_lem_208] using map_dvd mvpolyPolyRingHomDef_12 hA)
      (by simpa [eq_of_mvpoly_lem_208] using map_dvd mvpolyPolyRingHomDef_12 hB)
  simpa [eq_of_poly_lem_114] using hu.map (mvpolyPolyAlgHomDef_17 ℚ)

private theorem of_mvpoly_poly_lem_87 {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : mvpolyPolyAlgHomDef_17 ℚ B ∣ mvpolyPolyAlgHomDef_17 ℚ A * q) : mvpolyPolyAlgHomDef_17 ℚ B ∣ q := by
  have h1 : B ∣ A * mvpolyPolyRingHomDef_12 q := by
    simpa [eq_of_mvpoly_lem_208] using map_dvd mvpolyPolyRingHomDef_12 hq
  simpa [eq_of_poly_lem_114] using map_dvd (mvpolyPolyAlgHomDef_17 ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem aux_lem_655 {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : mvpolyCoeffDef_11 H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz h_step_44395 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact h_step_44395 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem aux_le_lem_8643 {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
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

theorem aux_lem_32219 : mvpolyPolyCoeffDef_22 := by
  intro A B D H hH hAB hAD hBD h_step_10372 h_step_38876
  obtain ⟨A', hA', hAs, h_step_30459⟩ := aux_lem_655 h_step_10372
  obtain ⟨B', hB', hBs, hBc⟩ := aux_lem_655 h_step_38876
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : mvpolyPolyAlgHomDef_17 ℚ A = (mvpolyPolyAlgHomDef_17 ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', mvpoly_lem_73]
  have hb : mvpolyPolyAlgHomDef_17 ℚ B = (mvpolyPolyAlgHomDef_17 ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', mvpoly_lem_73]
  have ham : (mvpolyPolyAlgHomDef_17 ℚ A).natDegree = (mvpolyPolyAlgHomDef_17 ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have aux_sym_4348 : (mvpolyPolyAlgHomDef_17 ℚ B).natDegree = (mvpolyPolyAlgHomDef_17 ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (mvpolyPolyAlgHomDef_17 ℚ A) (mvpolyPolyAlgHomDef_17 ℚ B) (mvpolyPolyAlgHomDef_17 ℤ A').natDegree
      (mvpolyPolyAlgHomDef_17 ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (mvpolyPolyAlgHomDef_17 ℤ A') (mvpolyPolyAlgHomDef_17 ℤ B') (mvpolyPolyAlgHomDef_17 ℤ A').natDegree
          (mvpolyPolyAlgHomDef_17 ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have h_step_13811 : (mvpolyPolyAlgHomDef_17 ℤ A').natDegree ≤ D := poly_le_of_mvpoly_lem_20 ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have h_step_16948 : (mvpolyPolyAlgHomDef_17 ℤ B').natDegree ≤ D := poly_le_of_mvpoly_lem_20 ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have h_step_8519 : 0 ≤ H := by linarith
  have h_step_3140 : auxDef_6808 auxDef_10149 (mvpolyPolyAlgHomDef_17 ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (coeff_sum_le_of_mvpoly_lem_15 A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => h_step_30459 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (aux_le_lem_8643 hAD)
    exact mul_le_mul_of_nonneg_right hcard h_step_8519
  have hwB : auxDef_6808 auxDef_10149 (mvpolyPolyAlgHomDef_17 ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (coeff_sum_le_of_mvpoly_lem_15 B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (aux_le_lem_8643 hBD)
    exact mul_le_mul_of_nonneg_right hcard h_step_8519
  refine ⟨resultant (mvpolyPolyAlgHomDef_17 ℤ A') (mvpolyPolyAlgHomDef_17 ℤ B') (mvpolyPolyAlgHomDef_17 ℤ A').natDegree (mvpolyPolyAlgHomDef_17 ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine poly_ne_zero_lem_5 (mvpolyPolyAlgHomDef_17 ℚ A) (mvpolyPolyAlgHomDef_17 ℚ B) (of_mvpoly_poly_lem_87 hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← eq_of_mvpoly_lem_208 B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (mvpolyPolyAlgHomDef_17 ℚ))
    · rw [ham, aux_sym_4348, hres, h0, map_zero]
  · change auxDef_10149 _ ≤ _
    refine (poly_le_lem_106 _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (auxDef_6808 auxDef_10149 (mvpolyPolyAlgHomDef_17 ℤ A') + auxDef_6808 auxDef_10149 (mvpolyPolyAlgHomDef_17 ℤ B')) ^
          ((mvpolyPolyAlgHomDef_17 ℤ A').natDegree + (mvpolyPolyAlgHomDef_17 ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((mvpolyPolyAlgHomDef_17 ℤ A').natDegree + (mvpolyPolyAlgHomDef_17 ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (le_of_poly_lem_135 aux_sym_6618 _)
            (le_of_poly_lem_135 aux_sym_6618 _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y h_step_37854 hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (mvpolyPolyAlgHomDef_17 ℤ A').natDegree = 0 ∧ (mvpolyPolyAlgHomDef_17 ℤ B').natDegree = 0
    · exfalso
      have h_step_44479 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have h_step_18296 := eq_C_of_natDegree_eq_zero (aux_sym_4348.trans hmn.2)
      have hcop : IsRelPrime ((mvpolyPolyAlgHomDef_17 ℚ A).coeff 0) ((mvpolyPolyAlgHomDef_17 ℚ B).coeff 0) := by
        intro d h_step_8017 h_step_33835
        refine Polynomial.isUnit_C.mp (of_mvpoly_poly_lem_12 hAB ?_ ?_)
        · rw [h_step_44479]; exact map_dvd Polynomial.C h_step_8017
        · rw [h_step_18296]; exact map_dvd Polynomial.C h_step_33835
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((mvpolyPolyAlgHomDef_17 ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← h_step_37854, ← mvpoly_poly_lem_33, h_step_44479, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((mvpolyPolyAlgHomDef_17 ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← mvpoly_poly_lem_33, h_step_18296, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (mvpolyPolyAlgHomDef_17 ℚ A) (mvpolyPolyAlgHomDef_17 ℚ B)
        ham.le aux_sym_4348.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, mvpoly_poly_lem_33, mvpoly_poly_lem_33, h_step_37854, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end AuxNs3019
