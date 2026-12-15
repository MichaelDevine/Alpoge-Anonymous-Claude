module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open Polynomial

theorem witt_subspace_eq_lem_3140 (α β : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt α β) d = d 0 * α + d 1 * β := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Arithmetic2.Roth.wt]

theorem mvpoly_poly_weighted_homog_eq_lem_18 (β : ℤ) (d : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp

theorem weighted_homog_det_prop_of_mvpoly_poly_lem {R σ : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (w : σ → ℤ) (c : Fin n → ℤ) (e : ℤ)
    (h : ∀ i j, (M i j).IsWeightedHomogeneous w (c j - e * ((i : ℕ) : ℤ))) :
    M.det.IsWeightedHomogeneous w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
  have hmem : ∀ τ : Equiv.Perm (Fin n), (∏ i, M (τ i) i).IsWeightedHomogeneous w
      (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    intro τ
    have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => M (τ i) i)
      (fun i => c i - e * ((τ i : ℕ) : ℤ)) (fun i _ => h (τ i) i)
    have hs : ∑ i : Fin n, (c i - e * ((τ i : ℕ) : ℤ)) = ∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact Equiv.sum_comp τ (fun i : Fin n => ((i : ℕ) : ℤ))
    rw [hs] at hp
    exact hp
  rw [Matrix.det_apply]
  have hsum : (∑ τ : Equiv.Perm (Fin n), Equiv.Perm.sign τ • ∏ i, M (τ i) i) ∈
      MvPolynomial.weightedHomogeneousSubmodule R w (∑ j, c j - e * ∑ i : Fin n, ((i : ℕ) : ℤ)) := by
    refine Submodule.sum_mem _ fun τ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (hmem τ) _
  exact hsum

theorem mvpoly_poly_coeff_exists_lem_44 {R : Type*} [CommRing R] (q : MvPolynomial (Fin 1) R) (β D : ℤ)
    (hβ : β ≠ 0) (hq : q.IsWeightedHomogeneous (fun _ => β) D) :
    ∃ d, MvPolynomial.eval (fun _ => (1 : R)) q = q.coeff d ∧ ∀ d', q.coeff d' ≠ 0 → d' = d := by
  have huniq : ∀ d d', q.coeff d ≠ 0 → q.coeff d' ≠ 0 → d' = d := by
    intro d d' h h'
    have hw : ∀ d : Fin 1 →₀ ℕ, Finsupp.weight (fun _ => β) d = ((d 0 : ℕ) : ℤ) * β :=
      fun d => mvpoly_poly_weighted_homog_eq_lem_18 β d
    have e1 := hq h
    have e2 := hq h'
    rw [hw] at e1 e2
    have matrix_linear_eq_lem_9940 : ((d' 0 : ℕ) : ℤ) = ((d 0 : ℕ) : ℤ) := mul_right_cancel₀ hβ (e2.trans e1.symm)
    exact Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact_mod_cast matrix_linear_eq_lem_9940
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · exact ⟨0, by simp [polynomial_rings_eq_lem_1442], fun d' h => by simp [polynomial_rings_eq_lem_1442] at h⟩
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp polynomial_rings_eq_lem_1442
  refine ⟨d, ?_, fun d' h' => huniq d d' hd h'⟩
  rw [MvPolynomial.eval_eq]
  simp only [one_pow, Finset.prod_const_one, mul_one]
  refine Finset.sum_eq_single d (fun d' hd' coeff_ne_zero_of_val_lem => ?_) (fun hd' => ?_)
  · exact absurd (huniq d d' hd (MvPolynomial.mem_support_iff.mp hd')) coeff_ne_zero_of_val_lem
  · exact absurd (MvPolynomial.mem_support_iff.mpr hd) hd'

theorem mvpoly_poly_eq_lem_644 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]

theorem matrix_linear_prop_lem_206 {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) {x : A}
    (hx : Squarefree x) : Squarefree (e x) := by
  intro y hy
  have h1 : e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2

theorem mvpoly_poly_dvd_lem_8 {R : Type*} [CommRing R] (i : Fin 2) (k : ℕ) (f : MvPolynomial (Fin 2) R)
    (h : ∀ d ∈ f.support, k ≤ d i) : MvPolynomial.X i ^ k ∣ f := by
  rw [f.as_sum]
  refine Finset.dvd_sum fun d hd => ⟨MvPolynomial.monomial (d - Finsupp.single i k) (f.coeff d), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul,
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (h d hd))]

theorem deriv_nat_deg_eq_lem_14 {B : Type*} [CommRing B] [IsDomain B] [CharZero B] (f : B[X]) :
    (derivative f).natDegree = f.natDegree - 1 := by
  refine le_antisymm (natDegree_derivative_le f) ?_
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hf : f ≠ 0 := by rintro rfl; simp at hpos
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hpos]
  refine mul_ne_zero (leadingCoeff_ne_zero.mpr hf) ?_
  exact Nat.cast_add_one_ne_zero _


theorem weighted_homog_exists_of_mvpoly_poly_lem_2 {R : Type*} [CommRing R] (f g : Polynomial (MvPolynomial (Fin 1) R))
    (β a polynomial_rings_prop_lem_664 dg : ℤ) (m n : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).IsWeightedHomogeneous (fun _ => β) (polynomial_rings_prop_lem_664 - a * k))
    (hg : ∀ k : ℕ, (g.coeff k).IsWeightedHomogeneous (fun _ => β) (dg - a * k)) :
    ∃ D, (resultant f g m n).IsWeightedHomogeneous (fun _ => β) D := by
  refine ⟨∑ j, (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ))
      (fun j : Fin n => polynomial_rings_prop_lem_664 + a * ((j : ℕ) : ℤ)) j : ℤ) - a * ∑ i : Fin (m + n), ((i : ℕ) : ℤ), ?_⟩
  rw [resultant]
  refine weighted_homog_det_prop_of_mvpoly_poly_lem (sylvester f g m n) (fun _ => β)
    (Fin.addCases (fun j : Fin m => dg + a * ((j : ℕ) : ℤ)) (fun j : Fin n => polynomial_rings_prop_lem_664 + a * ((j : ℕ) : ℤ))) a ?_
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs with h
    · have hk := hg ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs with h
    · have hk := hf ((i : ℕ) - (j : ℕ)); rw [Nat.cast_sub h.1] at hk; convert hk using 1; ring
    · exact fun d hd => (hd (by simp)).elim


theorem prime_nat_deg_ne_zero_lem {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    (f : B[X]) : ∀ g A C' : B[X], g * A = f * C' → A ≠ 0 → f ≠ 0 →
      (∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) → f.natDegree ≤ A.natDegree := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro g A C' _ _ hf; exact absurd rfl hf
  | h₂ u hu => intro g A C' _ _ _ _; rw [natDegree_eq_zero_of_isUnit hu]; exact Nat.zero_le _
  | h₃ a q ha hq ih =>
    intro g A C' hgA hA hf hpr
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := hq.ne_zero
    have hdvd : q ∣ g * A := ⟨a * C', by rw [hgA]; ring⟩
    rcases hq.dvd_or_dvd hdvd with ⟨g1, rfl⟩ | ⟨A1, rfl⟩
    · rcases Nat.eq_zero_or_pos q.natDegree with polynomial_rings_eq_lem_774 | polynomial_rings_eq_lem_774
      · have e : g1 * A = a * C' := mul_left_cancel₀ polynomial_rings_eq_lem_1442 (by linear_combination hgA)
        have := ih g1 A C' e hA ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q)
          (dvd_mul_of_dvd_right hg q))
        rw [natDegree_mul polynomial_rings_eq_lem_1442 ha, polynomial_rings_eq_lem_774, zero_add]
        exact this
      · exact (hpr q hq polynomial_rings_eq_lem_774 (dvd_mul_right q a) (dvd_mul_right q g1)).elim
    · have hA1 : A1 ≠ 0 := by rintro rfl; simp at hA
      have e : g * A1 = a * C' := mul_left_cancel₀ polynomial_rings_eq_lem_1442 (by linear_combination hgA)
      have := ih g A1 C' e hA1 ha (fun h hh h1 ha' hg => hpr h hh h1 (dvd_mul_of_dvd_right ha' q) hg)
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
      have := deriv_nat_deg_eq_lem_14 h
      rw [h0, natDegree_zero] at this
      have hc := congrArg (fun t => t.coeff (h.natDegree - 1)) h0
      simp only [coeff_derivative, coeff_zero, Nat.sub_add_cancel h1] at hc
      rcases mul_eq_zero.mp hc with hc | hc
      · exact hh.ne_zero (leadingCoeff_eq_zero.mp hc)
      · exact Nat.cast_add_one_ne_zero _ hc
    have := natDegree_le_of_dvd h3 core_arithmetic_exists_lem_828
    rw [deriv_nat_deg_eq_lem_14] at this
    omega
  · obtain ⟨s, rfl⟩ := h3; exact hh.not_unit (hf h ⟨s, by ring⟩)

theorem matrix_linear_ne_zero_of_prime_nat_deg_lem {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g : B[X]} (hf : f ≠ 0) (hfg : ∀ h : B[X], Prime h → 0 < h.natDegree → h ∣ f → h ∣ g → False) :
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


theorem mvpoly_poly_deg_eq_zero_lem_4 (α β δ : ℕ) (H : ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hδ : β < δ) (hiso : Ψ.IsWeightedHomogeneous (Arithmetic2.Roth.wt α β) δ)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ)) (hH : ∀ d, |Ψ.coeff d| ≤ H) :
    ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) ∧
      ∀ (K : Type) [Field K] (φ : ℤ →+* K), φ c ≠ 0 →
        MvPolynomial.map φ Ψ ≠ 0 ∧
          ∀ x : MvPolynomial (Fin 2) K, x * x ∣ MvPolynomial.map φ Ψ → x.degreeOf 0 = 0 := by
  classical
  have h_eq_hyp_3550 : Ψ ≠ 0 := by rintro rfl; exact hsq.ne_zero (map_zero _)
  have h_le_hyp_1782 : 1 ≤ H := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h_eq_hyp_3550; exact le_trans (Int.one_le_abs hd) (hH d)
  set P := MvPolynomial.finSuccEquiv ℤ 1 Ψ with h_step_hyp_50862
  have h_deg_hyp_10 : P.natDegree = Ψ.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Ψ
  have hwt : ∀ d, Ψ.coeff d ≠ 0 → d 0 * α + d 1 * β = δ := by
    intro d hd; have := hiso hd; rwa [witt_subspace_eq_lem_3140] at this
  have h_step_hyp_45270 : P.natDegree ≤ δ := by
    rw [h_deg_hyp_10, MvPolynomial.degreeOf_le_iff]
    intro d hd
    have := hwt d (MvPolynomial.mem_support_iff.mp hd)
    nlinarith
  have hm1 : 1 ≤ P.natDegree := by
    by_contra hlt
    have h0 : Ψ.degreeOf 0 ≤ 0 := by omega
    rw [MvPolynomial.degreeOf_le_iff] at h0
    have h2 : MvPolynomial.X (1 : Fin 2) ^ 2 ∣ Ψ := by
      refine mvpoly_poly_dvd_lem_8 1 2 Ψ fun d hd => ?_
      have e := hwt d (MvPolynomial.mem_support_iff.mp hd)
      have e0 : d 0 = 0 := by have := h0 d hd; omega
      rw [e0, zero_mul, zero_add] at e
      by_contra hc
      have h3 : d 1 ≤ 1 := by omega
      have h4 : d 1 * β ≤ β := by nlinarith
      omega
    have h3 := map_dvd (MvPolynomial.map (Int.castRingHom ℚ)) h2; rw [map_pow, MvPolynomial.map_X, pow_two] at h3
    have hu := (hsq _ h3).map (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ))
    rw [MvPolynomial.eval_X] at hu; exact not_isUnit_zero hu
  have hPc : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ)) ((δ : ℤ) - α * k) := by
    intro k d hd
    rw [h_step_hyp_50862, MvPolynomial.finSuccEquiv_coeff_coeff] at hd
    have e := hwt _ hd
    have c0 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 0 = k := Finsupp.cons_zero k d
    have c1 : (Finsupp.cons k d : Fin 2 →₀ ℕ) 1 = d 0 := Finsupp.cons_succ 0 k d
    rw [c0, c1] at e
    rw [mvpoly_poly_weighted_homog_eq_lem_18]
    have e' : ((k * α + d 0 * β : ℕ) : ℤ) = δ := by exact_mod_cast e
    push_cast at e'
    linarith
  have h_coeff_hyp_16 : ∀ k : ℕ, ((derivative P).coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (β : ℤ))
      (((δ : ℤ) - α) - α * k) := by
    intro k d hd
    rw [coeff_derivative] at hd
    have hd' : (P.coeff (k + 1)).coeff d ≠ 0 := by
      intro h0; apply hd
      rw [show ((k : MvPolynomial (Fin 1) ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        mul_comm, MvPolynomial.coeff_C_mul, h0, mul_zero]
    rw [hPc (k + 1) hd']
    push_cast; ring
  have hm' : (derivative P).natDegree = P.natDegree - 1 := deriv_nat_deg_eq_lem_14 P
  set m := P.natDegree with h_step_hyp_22828
  set r := resultant P (derivative P) m (m - 1) with h_step_hyp_22344
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant (m := m) (n := m - 1) P (derivative P)
    le_rfl hm'.le (Or.inl (by omega))
  obtain ⟨MatrixLinearRingNs4, h_step_hyp_2008⟩ := weighted_homog_exists_of_mvpoly_poly_lem_2 P (derivative P) β α δ (δ - α) m (m - 1) hPc h_coeff_hyp_16
  have h_ne_zero_hyp_1696 : (β : ℤ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hr0 : r ≠ 0 := by
    have hinj : Function.Injective (MvPolynomial.map (σ := Fin 1) (Int.castRingHom ℚ)) :=
      MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    set Q := MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) Ψ)
    have hQP : Q = P.map (MvPolynomial.map (Int.castRingHom ℚ)) := mvpoly_poly_eq_lem_644 _ _
    have h_step_hyp_33216 : Squarefree Q := matrix_linear_prop_lem_206 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
    have h_step_hyp_24324 : Q.natDegree = m := by rw [hQP]; exact natDegree_map_eq_of_injective hinj P
    have h_deriv_nat_deg_le_hyp_4 : (derivative Q).natDegree = m - 1 := by rw [deriv_nat_deg_eq_lem_14, h_step_hyp_24324]
    have coeff_ne_zero_of_val_lem := matrix_linear_ne_zero_of_prime_nat_deg_lem h_step_hyp_33216.ne_zero
      (fun h hh h1 hf hg => matrix_linear_not_of_deriv_prime_lem Q h_step_hyp_33216 h hh h1 hf hg)
    intro hr; apply coeff_ne_zero_of_val_lem
    have e : resultant Q (derivative Q) = MvPolynomial.map (Int.castRingHom ℚ) r := by
      rw [h_step_hyp_22344, ← resultant_map_map, ← Polynomial.derivative_map, ← hQP, h_step_hyp_24324, h_deriv_nat_deg_le_hyp_4]
    rw [e, hr, map_zero]
  obtain ⟨d0, core_arithmetic_exists_lem_828, h_step_hyp_30352⟩ := mvpoly_poly_coeff_exists_lem_44 r β MatrixLinearRingNs4 h_ne_zero_hyp_1696 h_step_hyp_2008
  have hc0 : r.coeff d0 ≠ 0 := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rwa [← h_step_hyp_30352 d hd]
  refine ⟨MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r, by rw [core_arithmetic_exists_lem_828]; exact hc0, ?_, ?_⟩
  · have hres : MvPolynomial.eval (fun _ : Fin 1 => (1 : ℤ)) r =
        resultant (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
          ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) := by
      rw [h_step_hyp_22344, resultant_map_map]
    have hδ1 : (1 : ℤ) ≤ δ := by exact_mod_cast (hm1.trans h_step_hyp_45270)
    have h_abs_hyp_144 : ∀ k, |(P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ H := by
      intro k
      rw [coeff_map]
      obtain ⟨d, hd, -⟩ := mvpoly_poly_coeff_exists_lem_44 (P.coeff k) β _ h_ne_zero_hyp_1696 (hPc k)
      rw [hd, h_step_hyp_50862, MvPolynomial.finSuccEquiv_coeff_coeff]
      exact hH _
    have h_abs_hyp_170 : ∀ k, |((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).coeff k| ≤ δ * H := by
      intro k
      rw [← Polynomial.derivative_map, coeff_derivative]
      by_cases hk : k + 1 ≤ m
      · rw [abs_mul]
        have h1 := h_abs_hyp_144 (k + 1)
        have h2 : |((k : ℤ) + 1)| ≤ δ := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast (hk.trans h_step_hyp_45270)
        calc _ ≤ H * δ := mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
          _ = δ * H := mul_comm _ _
      · rw [coeff_eq_zero_of_natDegree_lt, zero_mul, abs_zero]
        · positivity
        · calc (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))).natDegree ≤ m := natDegree_map_le
            _ < k + 1 := by omega
    have h_mem_hyp_3498 : H ≤ δ * H := by nlinarith
    have h_step_hyp_1538 : ∀ i j, AbsoluteValue.abs (sylvester (P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)))
        ((derivative P).map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ))) m (m - 1) i j) ≤ δ * H := by
      intro i j
      rw [AbsoluteValue.abs_apply]
      induction j using Fin.addCases with
      | left j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
        exacts [h_abs_hyp_170 _, by rw [abs_zero]; positivity]
      | right j =>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
        exacts [(h_abs_hyp_144 _).trans h_mem_hyp_3498, by rw [abs_zero]; positivity]
    have diff_det_eq_of_matrix_lem_6 := Matrix.det_le h_step_hyp_1538
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at diff_det_eq_of_matrix_lem_6
    rw [hres, resultant]
    have hN : m + (m - 1) ≤ 2 * δ := by omega
    have hfac : (((m + (m - 1)).factorial : ℕ) : ℤ) ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) := by
      have h1 := Nat.factorial_le_pow (m + (m - 1))
      have h2 : (m + (m - 1)) ^ (m + (m - 1)) ≤ (2 * δ) ^ (m + (m - 1)) := Nat.pow_le_pow_left hN _
      exact_mod_cast h1.trans h2
    calc _ ≤ (((m + (m - 1)).factorial : ℕ) : ℤ) * ((δ : ℤ) * H) ^ (m + (m - 1)) := diff_det_eq_of_matrix_lem_6
      _ ≤ (2 * (δ : ℤ)) ^ (m + (m - 1)) * ((δ : ℤ) * H) ^ (m + (m - 1)) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 * (δ : ℤ) ^ 2 * H) ^ (m + (m - 1)) := by rw [← mul_pow]; ring
      _ ≤ (2 * (δ : ℤ) ^ 2 * H) ^ (2 * δ) := pow_le_pow_right₀ (by nlinarith) hN
  · intro K _ φ hφ
    have h_norm_le_hyp_162 : MvPolynomial.map φ r ≠ 0 := by
      intro h0
      apply hφ
      have := congrArg (fun t : MvPolynomial (Fin 1) K => t.coeff d0) h0
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
      rw [core_arithmetic_exists_lem_828]; exact this
    have hPK : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) = P.map (MvPolynomial.map φ) :=
      mvpoly_poly_eq_lem_644 _ _
    have h_mvpoly_poly_eq_hyp_50 := congrArg (Polynomial.map (MvPolynomial.map (σ := Fin 1) φ)) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map, ← hPK] at h_mvpoly_poly_eq_hyp_50
    refine ⟨fun h0 => ?_, fun x hx => ?_⟩
    · rw [h0, map_zero, derivative_zero, zero_mul, zero_mul, add_zero] at h_mvpoly_poly_eq_hyp_50; exact h_norm_le_hyp_162 (Polynomial.C_eq_zero.mp h_mvpoly_poly_eq_hyp_50.symm)
    · have hx' : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣
          MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) := by
        have := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
        rwa [map_mul] at this
      obtain ⟨q, hq⟩ := hx'
      have core_arithmetic_eq_lem_3242 : MvPolynomial.finSuccEquiv K 1 x ∣ MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ) :=
        ⟨MvPolynomial.finSuccEquiv K 1 x * q, by rw [hq]; ring⟩
      have has_deriv_eq_lem_62 : MvPolynomial.finSuccEquiv K 1 x ∣
          derivative (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map φ Ψ)) := by
        rw [hq, mul_assoc, derivative_mul]
        exact dvd_add ((dvd_mul_right _ q).mul_left _) (dvd_mul_right _ _)
      have h_mvpoly_poly_hyp_58 : MvPolynomial.finSuccEquiv K 1 x ∣ C (MvPolynomial.map φ r) := by
        rw [← h_mvpoly_poly_eq_hyp_50]
        exact dvd_add (core_arithmetic_eq_lem_3242.mul_right _) (has_deriv_eq_lem_62.mul_right _)
      have := natDegree_le_of_dvd h_mvpoly_poly_hyp_58 (C_ne_zero.mpr h_norm_le_hyp_162)
      rw [natDegree_C, MvPolynomial.natDegree_finSuccEquiv] at this
      omega


theorem matrix_linear_dvd_of_prime_lem (p : ℕ) [Fact p.Prime] (z : ℤ) (h : Int.castRingHom (CoreArithmeticNs2718 p) z = 0) :
    (p : ℤ) ∣ z := by
  have h2 : algebraMap (ZMod p) (CoreArithmeticNs2718 p) (z : ZMod p) = 0 := by rw [map_intCast]; simpa using h
  rw [map_eq_zero_iff _ (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h2

theorem matrix_linear_ne_zero_lem_176 (h_step_hyp_57804 : IsMvpolyPolyDvdPred) : IsMvpolyPolyLogExistsPred10 := by
  intro a b δ Φ hD
  classical
  have h_step_hyp_7622 : Φ ≠ 0 := by rintro rfl; exact hD.polynomial_rings_prop_of_prime_lem_38.ne_zero (map_zero _)
  set Lint : ℤ := ∑ d ∈ Φ.support, |Φ.coeff d| with h_step_hyp_20352
  have hH : ∀ d, |Φ.coeff d| ≤ Lint := by
    intro d
    by_cases hd : d ∈ Φ.support
    · exact Finset.single_le_sum (f := fun d => |Φ.coeff d|) (fun _ _ => abs_nonneg _) hd
    · rw [show Φ.coeff d = 0 by by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h), abs_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h_le_hyp_13094 : 1 ≤ Lint := by
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp h_step_hyp_7622; exact le_trans (Int.one_le_abs hd) (hH d)
  have hLc : PolynomialRingsNs2010 Φ = (Lint : ℝ) := by simp [Arithmetic2.Roth.PolynomialRingsNs2010, h_step_hyp_20352, Int.cast_sum, Int.cast_abs]
  have polynomial_rings_eq_lem_496 : 0 < b := lt_of_lt_of_le hD.pos hD.le
  set matrix_linear_eq_lem_2540 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1 with h_step_hyp_14074
  set Ψ := MvPolynomial.rename matrix_linear_eq_lem_2540 Φ with hΨ
  have h_step_hyp_24306 : ∀ d : Fin 2 →₀ ℕ, Finsupp.mapDomain matrix_linear_eq_lem_2540 (Finsupp.mapDomain matrix_linear_eq_lem_2540 d) = d := by
    intro d
    rw [← Finsupp.mapDomain_comp]
    have coreArithmeticDef_2274 : (matrix_linear_eq_lem_2540 ∘ matrix_linear_eq_lem_2540 : Fin 2 → Fin 2) = id := by funext i; simp [h_step_hyp_14074]
    rw [coreArithmeticDef_2274, Finsupp.mapDomain_id]
  have h_coeff_hyp_24 : ∀ d, Ψ.coeff d = Φ.coeff (Finsupp.mapDomain matrix_linear_eq_lem_2540 d) := by
    intro d
    conv_lhs => rw [← h_step_hyp_24306 d]
    exact MvPolynomial.coeff_rename_mapDomain _ matrix_linear_eq_lem_2540.injective _ _
  have h_step_hyp_43888 : matrix_linear_eq_lem_2540 1 = 0 := by simp [h_step_hyp_14074]
  have h_step_hyp_16754 : matrix_linear_eq_lem_2540 0 = 1 := by simp [h_step_hyp_14074]
  have h_step_hyp_14154 : ∀ (d : Fin 2 →₀ ℕ) (i : Fin 2), (Finsupp.mapDomain matrix_linear_eq_lem_2540 d) (matrix_linear_eq_lem_2540 i) = d i := by
    intro d i
    first
      | exact Finsupp.mapDomain_apply (f := ⇑matrix_linear_eq_lem_2540) matrix_linear_eq_lem_2540.injective d i
      | exact Finsupp.mapDomain_apply matrix_linear_eq_lem_2540.injective d i
      | (rw [Finsupp.mapDomain_equiv_apply]; simp)
  have h_step_hyp_55034 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain matrix_linear_eq_lem_2540 d) 0 = d 1 := fun d => by rw [← h_step_hyp_43888]; exact h_step_hyp_14154 d 1
  have h_step_hyp_23410 : ∀ d : Fin 2 →₀ ℕ, (Finsupp.mapDomain matrix_linear_eq_lem_2540 d) 1 = d 0 := fun d => by rw [← h_step_hyp_16754]; exact h_step_hyp_14154 d 0
  have h_weighted_homog_hyp_16 : Ψ.IsWeightedHomogeneous (Arithmetic2.Roth.wt b a) δ := by
    intro d hd
    rw [h_coeff_hyp_24] at hd
    have h1 := hD.iso hd
    rw [witt_subspace_eq_lem_3140, h_step_hyp_55034, h_step_hyp_23410] at h1
    rw [witt_subspace_eq_lem_3140]
    linarith
  have h_coeff_abs_le_hyp_4 : ∀ d, |Ψ.coeff d| ≤ Lint := fun d => by rw [h_coeff_hyp_24]; exact hH _
  have h_step_hyp_23972 : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Ψ) := by
    rw [hΨ, MvPolynomial.map_rename]
    exact matrix_linear_prop_lem_206 (MvPolynomial.renameEquiv ℚ matrix_linear_eq_lem_2540).toRingEquiv hD.polynomial_rings_prop_of_prime_lem_38
  obtain ⟨c1, hc1, h_step_hyp_17248, h_ne_zero_hyp_1434⟩ := mvpoly_poly_deg_eq_zero_lem_4 a b δ Lint Φ hD.pos polynomial_rings_eq_lem_496 (by have := hD.matrix_linear_mem_of_mvpoly_poly_lem_134; omega)
    hD.iso hD.polynomial_rings_prop_of_prime_lem_38 hH
  obtain ⟨c2, norm_le_lem_26, h_le_hyp_1040, h_step_hyp_23424⟩ := mvpoly_poly_deg_eq_zero_lem_4 b a δ Lint Ψ polynomial_rings_eq_lem_496 hD.pos (by have := hD.matrix_linear_mem_of_mvpoly_poly_lem_134; omega)
    h_weighted_homog_hyp_16 h_step_hyp_23972 h_coeff_abs_le_hyp_4
  obtain ⟨e, he0, h_step_hyp_48370, h_le_hyp_2834⟩ : ∃ e : ℤ, e ≠ 0 ∧ |e| ≤ Lint ^ 2 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ e →
      ((a = 1 ∧ b = 1) ∨ (¬ (MvPolynomial.X 0 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p Φ ∧ ¬ (MvPolynomial.X 1 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p Φ)) := by
    by_cases hab : a = 1 ∧ b = 1
    · exact ⟨1, one_ne_zero, by rw [abs_one]; nlinarith, fun p _ _ => Or.inl hab⟩
    · obtain ⟨h_step_hyp_61424, hX1⟩ := hD.mvpoly_poly_ideal_eq_zero_lem_18.resolve_left hab
      have hex : ∀ i : Fin 2, ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ∣ Φ →
          ∃ d, Φ.coeff d ≠ 0 ∧ d i = 0 := by
        intro i hi
        by_contra hc
        push_neg at hc
        apply hi
        have := mvpoly_poly_dvd_lem_8 i 1 Φ fun d hd =>
          Nat.one_le_iff_ne_zero.mpr (hc d (MvPolynomial.mem_support_iff.mp hd))
        rwa [pow_one] at this
      have hnd : ∀ (p : ℕ) [Fact p.Prime] (i : Fin 2) (d : Fin 2 →₀ ℕ), d i = 0 → ¬ (p : ℤ) ∣ Φ.coeff d →
          ¬ (MvPolynomial.X i : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p Φ := by
        intro p _ i d hdi hp log_height_le_lem_26
        obtain ⟨q, hq⟩ := log_height_le_lem_26
        have h1 := congrArg (fun t : MatrixLinearNs1918 p => t.coeff d) hq
        simp only [MvPolynomial.coeff_X_mul'] at h1
        rw [if_neg (by simpa [Finsupp.mem_support_iff] using hdi)] at h1
        rw [mvpolyPolyMvpolyDef_204, MvPolynomial.coeff_map] at h1
        exact hp (matrix_linear_dvd_of_prime_lem p _ h1)
      obtain ⟨d0, core_arithmetic_exists_lem_828, h_step_hyp_5590⟩ := hex 0 h_step_hyp_61424
      obtain ⟨d1, core_arithmetic_eq_lem_3242, h_step_hyp_45624⟩ := hex 1 hX1
      refine ⟨Φ.coeff d0 * Φ.coeff d1, mul_ne_zero core_arithmetic_exists_lem_828 core_arithmetic_eq_lem_3242, ?_, fun p _ hp => Or.inr ⟨?_, ?_⟩⟩
      · rw [abs_mul, pow_two]
        exact mul_le_mul (hH d0) (hH d1) (abs_nonneg _) (by linarith)
      · exact hnd p 0 d0 h_step_hyp_5590 fun h => hp (dvd_mul_of_dvd_left h _)
      · exact hnd p 1 d1 h_step_hyp_45624 fun h => hp (dvd_mul_of_dvd_right h _)
  refine ⟨c1 * c2 * e, mul_ne_zero (mul_ne_zero hc1 norm_le_lem_26) he0, ?_, ?_⟩
  · have h_abs_le_hyp_62 : 3 ≤ δ := by have := hD.pos; have := hD.le; have := hD.matrix_linear_mem_of_mvpoly_poly_lem_134; omega
    have h_finrank_ne_zero_hyp_2 : c1 * c2 * e  ≠ 0 := mul_ne_zero (mul_ne_zero hc1 norm_le_lem_26) he0
    have hB0 : (0 : ℤ) ≤ 2 *    (δ : ℤ) ^ 2 * Lint := mul_nonneg (by positivity) (by linarith)
    have h_discr_abs_le_hyp_4 : |c1 * c2 *   e| ≤ (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℤ) ^ 2 * Lint) ^ (2 * δ) *
        Lint ^ 2 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul h_step_hyp_17248 h_le_hyp_1040 (abs_nonneg _) (pow_nonneg hB0 _)) h_step_hyp_48370 (abs_nonneg _)
        (mul_nonneg (pow_nonneg hB0 _) (pow_nonneg hB0 _))
    have hD1 : (1 : ℝ) ≤ |((c1  * c2 * e : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h_finrank_ne_zero_hyp_2
    have hLr : (1 : ℝ) ≤ Lint   := by exact_mod_cast h_le_hyp_13094
    have hδr : (3 : ℝ) ≤ δ :=   by exact_mod_cast h_abs_le_hyp_62
    have h_lt_hyp_178 : (0 : ℝ) < δ  := by linarith
    have h_lt_hyp_998 : (0 : ℝ) < Lint := by linarith
    have h_lt_hyp_1470 : (0 : ℝ) < 2  * (δ : ℝ) ^ 2 * Lint := mul_pos (mul_pos two_pos (pow_pos h_lt_hyp_178 2)) h_lt_hyp_998
    have hcast : |((c1 * c2     * e : ℤ) : ℝ)| ≤ (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (Lint : ℝ) ^ 2 := by
      rw [← Int.cast_abs]; exact_mod_cast h_discr_abs_le_hyp_4
    have h_log_le_hyp_1030 : Real.log (2  * (δ : ℝ) ^ 2 * Lint) = Real.log 2 + 2 * Real.log δ + Real.log Lint := by
      rw [Real.log_mul (mul_pos two_pos (pow_pos h_lt_hyp_178 2)).ne' h_lt_hyp_998.ne',
        Real.log_mul two_ne_zero (pow_pos h_lt_hyp_178 2).ne', Real.log_pow]
      push_cast; ring
    have h_log_le_hyp_386 : Real.log ((2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) * (2 * (δ : ℝ) ^ 2 * Lint) ^ (2 * δ) *
        (Lint : ℝ) ^ 2) = 4     * δ * (Real.log 2 + 2 * Real.log δ + Real.log Lint) + 2 * Real.log Lint := by
      rw [Real.log_mul (mul_pos (pow_pos h_lt_hyp_1470 _) (pow_pos h_lt_hyp_1470 _)).ne' (pow_pos h_lt_hyp_998 2).ne',
        Real.log_mul (pow_pos   h_lt_hyp_1470 _).ne' (pow_pos h_lt_hyp_1470 _).ne', Real.log_pow, Real.log_pow,
        h_log_le_hyp_1030]
      push_cast; ring
    have hmax : max 1 (PolynomialRingsNs2010 Φ) = (Lint : ℝ) := by rw [hLc]; exact max_eq_right hLr
    have h_irred_hyp_88 : max 1 |((c1  * c2 * e : ℤ) : ℝ)| = |((c1 * c2 * e : ℤ) : ℝ)| := max_eq_right hD1
    rw [artinGaloisDef, h_irred_hyp_88, hmax]
    have diff_on_diff_exists_lem_8 := Real.log_le_log (by linarith) hcast
    rw [h_log_le_hyp_386] at diff_on_diff_exists_lem_8
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
    have h_log_le_hyp_408 : Real.log δ ≤ δ - 1 := Real.log_le_sub_one_of_pos h_lt_hyp_178
    have h_step_hyp_45838 : 0 ≤ Real.log Lint := Real.log_nonneg hLr
    nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le h_lt_hyp_178.le, mul_le_mul_of_nonneg_left h_log_le_hyp_408 h_lt_hyp_178.le,
      mul_nonneg (by linarith   : (0 : ℝ) ≤ δ - 1) h_step_hyp_45838]
  · intro p h_step_hyp_43114 h_nat_deg_hyp _; haveI := h_step_hyp_43114
    have hp1 : ¬ (p : ℤ) ∣ c1 := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have hp2 : ¬ (p : ℤ) ∣ c2 := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    have hpe : ¬ (p : ℤ) ∣ e := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_right h _)
    obtain ⟨coeff_ne_zero_of_val_lem, h_step_hyp_57098⟩ := h_ne_zero_hyp_1434 (CoreArithmeticNs2718 p) (Int.castRingHom (CoreArithmeticNs2718 p)) fun h => hp1 (matrix_linear_dvd_of_prime_lem p _ h)
    obtain ⟨-, h_step_hyp_56404⟩ := h_step_hyp_23424 (CoreArithmeticNs2718 p) (Int.castRingHom (CoreArithmeticNs2718 p)) fun h => hp2 (matrix_linear_dvd_of_prime_lem p _ h)
    refine ⟨?_, h_le_hyp_2834 p hpe⟩
    intro x hx
    have hx0 : x * x ∣ MvPolynomial.map (Int.castRingHom (CoreArithmeticNs2718 p)) Φ := hx
    have h0 : x.degreeOf 0 = 0 := h_step_hyp_57098 x hx0
    have h1 : x.degreeOf 1 = 0 := by
      have hx' : MvPolynomial.rename matrix_linear_eq_lem_2540 x * MvPolynomial.rename matrix_linear_eq_lem_2540 x ∣
          MvPolynomial.map (Int.castRingHom (CoreArithmeticNs2718 p)) Ψ := by
        rw [hΨ, MvPolynomial.map_rename, ← map_mul]
        exact map_dvd (MvPolynomial.rename matrix_linear_eq_lem_2540) hx0
      have h2 := h_step_hyp_56404 _ hx'
      have h3 := MvPolynomial.degreeOf_rename_of_injective (p := x) matrix_linear_eq_lem_2540.injective 1
      rw [h_step_hyp_43888] at h3; rw [← h3]; exact h2
    have IsPolyCoeffNatDegLePred6 : ∀ i : Fin 2, x.degreeOf i = 0 := by intro i; fin_cases i; exacts [h0, h1]
    have hxC : x = MvPolynomial.C (x.coeff 0) := by
      ext d
      rw [MvPolynomial.coeff_C]
      split_ifs with hd
      · rw [hd]
      · by_contra hne'
        have hmem : d ∈ x.support := MvPolynomial.mem_support_iff.mpr hne'
        apply hd
        refine Finsupp.ext fun i => ?_
        have := MvPolynomial.monomial_le_degreeOf i hmem
        rw [IsPolyCoeffNatDegLePred6 i] at this
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    have hc : x.coeff 0 ≠ 0 := by
      intro h; rw [h, map_zero] at hxC
      rw [hxC, zero_mul, zero_dvd_iff] at hx0
      exact coeff_ne_zero_of_val_lem hx0
    rw [hxC]; exact (Ne.isUnit hc).map MvPolynomial.C

end Arithmetic2.Roth.WittSubspaceNs1056
