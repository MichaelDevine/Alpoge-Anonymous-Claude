import Proofs.WittSubspace.RothTheoremWittPrime20

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth
namespace WittSubspaceNs82
open Polynomial

theorem matrix_linear_eq_lem_10244 (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 :=
    Finsupp.cons_succ 0 k m

theorem matrix_linear_eq_lem_12284 (μ : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem matrix_linear_eq_lem_1630 (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [matrix_linear_eq_lem_12284, Finsupp.cons_zero, matrix_linear_eq_lem_10244]

theorem mvpoly_poly_weighted_homog_eq_lem_18 (m : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m =
    (m 0 : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem mvpoly_poly_weighted_homog_eq_lem_10 {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv R 1 F).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      ((d : ℤ) - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [matrix_linear_eq_lem_1630] at h
  rw [mvpoly_poly_weighted_homog_eq_lem_18]
  omega

theorem coeff_eq_zero_of_mvpoly_poly_lem_44 {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) :
        (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp coeff_ne_zero_of_val_lem
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have h : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = d := hF hm
  rw [matrix_linear_eq_lem_1630] at h
  omega

theorem mvpoly_poly_coeff_eq_lem_30 {R : Type*} [CommRing R] {d : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : F.IsHomogeneous d) :
    (MvPolynomial.finSuccEquiv R 1 F).coeff d = MvPolynomial.C (F.coeff (Finsupp.cons d 0)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; rfl
  · by_contra hm
    have hw : Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons d m) = d := hF hm
    rw [matrix_linear_eq_lem_1630] at hw
    apply h
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega

theorem coeff_eq_of_mvpoly_poly_lem_86 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 = F.coeff (Finsupp.cons d 0) := by
  have h0 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 0 = d := Finsupp.cons_zero d 0
  have h1 : Finsupp.cons d (0 : Fin 1 →₀ ℕ) 1 = 0 := matrix_linear_eq_lem_10244 d 0
  unfold polynomial_rings_eq_of_mvpoly_poly_lem_288
  rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.cons d 0)]
  · simp [Fin.prod_univ_two, h0, h1]
  · intro μ hμ coeff_ne_zero_of_val_lem
    have hw : μ 0 + μ 1 = d := by
      have h := hF (MvPolynomial.mem_support_iff.mp hμ)
      rwa [matrix_linear_eq_lem_12284] at h
    have hμ1 : μ 1 ≠ 0 := by
      intro hμ1
      apply coeff_ne_zero_of_val_lem
      refine Finsupp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [h0]; omega
      · rw [h1]; exact hμ1
    simp [Fin.prod_univ_two, hμ1]
  · intro h
    rw [MvPolynomial.mem_support_iff, not_not] at h
    simp [h]

theorem mvpoly_poly_coeff_exists_lem_44 {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (W : ℤ)
    (hq : q.IsWeightedHomogeneous (fun _ => (1 : ℤ)) W) :
    ∃ m, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff m ∧ ∀ m', q.coeff m' ≠ 0 → m' = m := by
  have huniq : ∀ m m', q.coeff m ≠ 0 → q.coeff m' ≠ 0 → m' = m := by
    intro m m' h h'
    have e1 := hq h
    have e2 := hq h'
    rw [mvpoly_poly_weighted_homog_eq_lem_18] at e1 e2
    have matrix_linear_eq_lem_9940 : m' 0 = m 0 := by omega
    refine Finsupp.ext fun i => ?_
    rw [Subsingleton.elim i 0]
    exact matrix_linear_eq_lem_9940
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · exact ⟨0, by simp [polynomial_rings_eq_lem_1442], fun m' h => by simp [polynomial_rings_eq_lem_1442] at h⟩
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp polynomial_rings_eq_lem_1442
  refine ⟨m, ?_, fun m' h' => huniq m m' hm h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single m (fun m' hm' coeff_ne_zero_of_val_lem => ?_) (fun hm' => ?_)
  · exact absurd (huniq m m' hm (MvPolynomial.mem_support_iff.mp hm')) coeff_ne_zero_of_val_lem
  · exact absurd (MvPolynomial.mem_support_iff.mpr hm) hm'

theorem weighted_homog_deriv_eq_of_mvpoly_poly_lem {R : Type*} [CommRing R] {D : ℤ}
    {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (k : ℕ) :
    ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := by
  have e : (derivative P).coeff k = (k + 1) • P.coeff (k + 1) := by
    rw [coeff_derivative, nsmul_eq_mul]; push_cast; ring
  have h := hP (k + 1)
  have hw : D - ((k + 1 : ℕ) : ℤ) = D - 1 - k := by push_cast; ring
  rw [hw] at h
  have hm : P.coeff (k + 1) ∈
      MvPolynomial.weightedHomogeneousSubmodule R (fun _ : Fin 1 => (1 : ℤ)) (D - 1 - k) := h
  rw [e]
  exact nsmul_mem hm (k + 1)

theorem weighted_homog_eq_of_mvpoly_poly_lem_8 {R : Type*} [CommRing R] {D₁ D₂ : ℤ}
    {f g : (MvPolynomial (Fin 1) R)[X]} (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₁ - k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D₂ - k))
    (i j : Fin (m + n)) :
    (sylvester f g m n i j).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ))
      (Fin.addCases (fun j : Fin m => D₂ + ((j : ℕ) : ℤ)) (fun j : Fin n => D₁ + ((j : ℕ) : ℤ)) j -
        ((i : ℕ) : ℤ)) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hg ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have h1 : (j : ℕ) ≤ i := h.1
      convert hf ((i : ℕ) - j) using 1
      omega
    · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem weighted_homog_det_prop_of_mvpoly_poly_lem {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - ((τ i : ℕ) : ℤ)) = ∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

theorem deriv_nat_deg_eq_lem_14 {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _

theorem prime_nat_deg_ne_zero_lem {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) →
          f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with polynomial_rings_eq_lem_774 | polynomial_rings_eq_lem_774
      · have e : g1 * A = a * C' := by
          apply mul_left_cancel₀ polynomial_rings_eq_lem_1442
          calc q * (g1 * A) = q * g1 * A := by ring
            _ = q * a * C' := hgA
            _ = q * (a * C') := by ring
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul polynomial_rings_eq_lem_1442 ha, polynomial_rings_eq_lem_774, zero_add]
        exact this
      · exact (hpr q hq polynomial_rings_eq_lem_774 (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := by
        apply mul_left_cancel₀ polynomial_rings_eq_lem_1442
        calc q * (g * A1) = g * (q * A1) := by ring
          _ = q * a * C' := hgA
          _ = q * (a * C') := by ring
      have := ih g A1 C' e hA1 ha
          (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
      rw [natDegree_mul polynomial_rings_eq_lem_1442 ha, natDegree_mul polynomial_rings_eq_lem_1442 hA1]
      omega

theorem matrix_linear_not_of_deriv_prime_lem {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X])
    (hf : Squarefree f) (h : B[X]) (hh : Prime h) (h1 : 0 < h.natDegree) (artin_galois_eq_lem_6832 : h ∣ f)
    (h_diff_hyp_66 : h ∣ derivative f) : False := by
  obtain ⟨q, rfl⟩ := artin_galois_eq_lem_6832
  rw [derivative_mul] at h_diff_hyp_66
  have h2 : h ∣ derivative h * q := (dvd_add_left (dvd_mul_right h (derivative q))).mp h_diff_hyp_66
  rcases hh.dvd_or_dvd h2 with h3 | h3
  · have core_arithmetic_exists_lem_828 : derivative h ≠ 0 := by
      intro h0
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 core_arithmetic_exists_lem_828
    rw [deriv_nat_deg_eq_lem_14] at this
    omega
  · obtain ⟨s, rfl⟩ := h3
    exact hh.not_isUnit (hf h ⟨s, by ring⟩)

theorem matrix_linear_ne_zero_of_prime_nat_deg_lem {B : Type*} [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0)
        (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj : Function.Injective ι := IsFractionRing.injective B K
  have e1 : (f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2 : (g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1 : resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0 : a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have IsPolyCoeffNatDegLePred6 : 0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply core_arithmetic_exists_lem_828
    rw [eq_C_of_natDegree_eq_zero (by omega : d.natDegree = 0), hc0, map_zero]
  have h_nat_deg_le_hyp_6 : a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul core_arithmetic_exists_lem_828 ha0]; omega
  have hrel : g.map ι * a' = f.map ι * b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, matrix_linear_eq_lem_13958⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, norm_le_lem_26, artin_galois_le_lem_2990⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set matrix_linear_eq_lem_4104 := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have h_ne_zero_hyp_1604 : c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have h_le_hyp_11460 : c2 ≠ 0 := nonZeroDivisors.ne_zero norm_le_lem_26
  have ea' : map ι a0 = C (ι c1) * a' := by
    rw [matrix_linear_eq_lem_13958]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb' : map ι matrix_linear_eq_lem_4104 = C (ι c2) * b' := by
    rw [artin_galois_le_lem_2990]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key : g * (C c2 * a0) = f * (C c1 * matrix_linear_eq_lem_4104) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1) * C (ι c2)) * hrel
  have h_le_hyp_10096 : ι c1 ≠ 0 := fun h => h_ne_zero_hyp_1604 (inj (h.trans (map_zero ι).symm))
  have h_step_hyp_624 : a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr h_le_hyp_10096) ha0 ea'.symm
  have hα : C c2 * a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr h_le_hyp_11460) h_step_hyp_624
  have hle := prime_nat_deg_ne_zero_lem f g (C c2 * a0) (C c1 * matrix_linear_eq_lem_4104) key hα hf hfg
  rw [natDegree_C_mul h_le_hyp_11460, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul h_le_hyp_10096] at hle
  omega

end WittSubspaceNs82

end ExplicitBounds.RothTheorem
