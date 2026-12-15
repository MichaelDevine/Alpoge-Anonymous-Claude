module
public import Proofs.WittSubspace.RothWittPrime20

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
namespace WittSubspaceNs82
open Polynomial

theorem matrix_linear_eq_lem_10244 (k : ℕ) (m : Fin 1 →₀ ℕ) : Finsupp.cons k m 1 = m 0 := Finsupp.cons_succ 0 k m

theorem matrix_linear_eq_lem_12284 (μ : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) μ = μ 0 + μ 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

theorem matrix_linear_eq_lem_1630 (k : ℕ) (m : Fin 1 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) (Finsupp.cons k m) = k + m 0 := by
  rw [matrix_linear_eq_lem_12284, Finsupp.cons_zero, matrix_linear_eq_lem_10244]

theorem mvpoly_poly_weighted_homog_eq_lem_18 (m : Fin 1 →₀ ℕ) : Finsupp.weight (fun _ : Fin 1 => (1 : ℤ)) m = (m 0 : ℤ) := by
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
    (hF : F.IsHomogeneous d) {k : ℕ} (hk : d < k) : (MvPolynomial.finSuccEquiv R 1 F).coeff k = 0 := by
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

theorem nat_deg_ne_zero_of_mvpoly_poly_lem {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (hsq : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d (d - 1) ≠ 0 := by
  have hQ : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) := mvpoly_poly_eq_lem_644 _ F
  have h_step_hyp_33216 : Squarefree ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact matrix_linear_prop_lem_206 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℚ) := by
    rw [coeff_map, mvpoly_poly_coeff_eq_lem_30 hF, coeff_eq_of_mvpoly_poly_lem_86 hF, MvPolynomial.map_C]
    rfl
  have IsPolyCoeffNatDegLePred6 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, coeff_eq_zero_of_mvpoly_poly_lem_44 hF hk, map_zero]
  have h_ne_zero_hyp_1492 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have h_step_hyp_3190 : ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm IsPolyCoeffNatDegLePred6 (le_natDegree_of_ne_zero h_ne_zero_hyp_1492)
  have h_mvpoly_poly_hyp_16 : (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [deriv_nat_deg_eq_lem_14, h_step_hyp_3190]
  intro h0
  apply matrix_linear_ne_zero_of_prime_nat_deg_lem (fun h => h_ne_zero_hyp_1492 (by rw [h, coeff_zero]))
    (matrix_linear_not_of_deriv_prime_lem _ h_step_hyp_33216)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← h_mvpoly_poly_hyp_16, ← h_step_hyp_3190] at this
  exact this

theorem polynomial_rings_ne_zero_lem_408 (p : ℕ) [Fact p.Prime] {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) :
    Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) c ≠ 0 := by
  have : CharP (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) p]
  exact hc

theorem mvpoly_poly_prop_lem_236 {K : Type*} [Field K] (ψ : ℤ →+* K) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (IsPolyCoeffNatDegLePred6 : ∀ k, d < k → P.coeff k = 0) (hlead : P.coeff d = MvPolynomial.C (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0))
    (ha : ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0) ≠ 0) (hr : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have h_le_hyp_1350 : MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [mvpoly_poly_eq_lem_644, hP]
  have hres : MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have h_step_hyp_19510 : (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have h_step_hyp_24324 : (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, IsPolyCoeffNatDegLePred6 k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at h_le_hyp_1350 hres h_step_hyp_19510 h_step_hyp_24324
  have h_deriv_nat_deg_le_hyp_4 : (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right h_step_hyp_24324 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) h_step_hyp_24324 h_deriv_nat_deg_le_hyp_4
    (Or.inl (by omega))
  have hr' : resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have h_step_hyp_61118 : MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    rw [← h_le_hyp_1350, ← map_mul]; exact map_dvd _ hx
  obtain ⟨h, hh⟩ := h_step_hyp_61118
  have h1 : MvPolynomial.finSuccEquiv K 1 x ∣ Q := ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2 : MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3 : MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4 : (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have core_arithmetic_eq_lem_23628 : (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)) := by
    rw [← h_step_hyp_19510]
    have h_eq_hyp_8490 : Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q := by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h_eq_hyp_8490 d
  have h7 : IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit core_arithmetic_eq_lem_23628 ((Ne.isUnit ha).map MvPolynomial.C)
  have h_dvd_hyp_98 : IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h_eq_hyp_32 := h_dvd_hyp_98.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h_eq_hyp_32

theorem det_eq_lem_258 {R : Type*} [CommRing R] (f g : R[X]) (m n : ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl

theorem mvpoly_poly_deriv_exists_lem_46 {R : Type*} [CommRing R] {D : ℤ} {P : (MvPolynomial (Fin 1) R)[X]}
    (hP : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) (D - k)) (m n : ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1 : R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := weighted_homog_det_prop_of_mvpoly_poly_lem (sylvester P (derivative P) m n) (fun _ => (1 : ℤ)) _
    (weighted_homog_eq_of_mvpoly_poly_lem_8 m n hP (weighted_homog_deriv_eq_of_mvpoly_poly_lem hP))
  rw [← det_eq_lem_258] at hW
  exact mvpoly_poly_coeff_exists_lem_44 _ _ hW

theorem supp_coeff_le_of_mvpoly_poly_lem_18 (F : MvPolynomial (Fin 2) ℤ) (μ : Fin 2 →₀ ℕ) : |(F.coeff μ : ℝ)| ≤ PolynomialRingsNs2010 F := by
  by_cases h : μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold PolynomialRingsNs2010
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_le_of_coeff_lem_6 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) (i j : Fin (m + n)) : |((sylvester f g m n i j : ℤ) : ℝ)| ≤ B := by
  induction j using Fin.addCases <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;> split_ifs <;>
    first | exact hf _ | exact hg _ | simpa using hB

theorem abs_le_of_coeff_lem_8 (f g : ℤ[X]) (m n : ℕ) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ k, |(f.coeff k : ℝ)| ≤ B)
    (hg : ∀ k, |(g.coeff k : ℝ)| ≤ B) :
    |((resultant f g m n : ℤ) : ℝ)| ≤ ((m + n).factorial : ℝ) * B ^ (m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using abs_le_of_coeff_lem_6 f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h

theorem abelian_heights_le_lem_230 {d N : ℕ} {A CoreArithmeticNs966 L : ℝ} (hd : 1 ≤ d) (hN : N ≤ 2 * d) (hA1 : 1 ≤ A) (h_le_hyp_11758 : A ≤ L)
    (val_fld_5610 : 1 ≤ CoreArithmeticNs966) (hC : CoreArithmeticNs966 ≤ (N.factorial : ℝ) * ((d : ℝ) * L) ^ N) :
    Real.log (A * CoreArithmeticNs966) ≤ (2 * (d : ℝ)) ^ 3 * (1 + Real.log L) := by
  have val_fld_5668 : 1 ≤ L := hA1.trans h_le_hyp_11758
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have log_le_fld_16 : (N : ℝ) ≤ 2 * d := by exact_mod_cast hN
  have h_log_abs_hyp_6 : 0 ≤ Real.log L := Real.log_nonneg val_fld_5668
  have h_log_le_hyp_836 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_le_hyp_1022 : 0 ≤ Real.log d := Real.log_nonneg core_arithmetic_eq_lem_3242
  have hfac : Real.log (N.factorial : ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have h_le_hyp_1950 : (0 : ℝ) < N := by exact_mod_cast hpos
      have h1 : (N.factorial : ℝ) ≤ (N  : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
      have h2 : Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos h_le_hyp_1950).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 h_le_hyp_1950.le)
  have h_lt_hyp_2276 : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have h_le_hyp_4022 : (0 : ℝ) < L := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by linarith
  have h_compact_hyp_6 : Real.log CoreArithmeticNs966 ≤ Real.log (N.factorial : ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul h_lt_hyp_2276.ne' (by positivity), Real.log_pow, Real.log_mul core_arithmetic_exists_lem_828.ne' h_le_hyp_4022.ne'] at this
    exact this
  have h_coeff_nat_deg_eq_hyp : Real.log A ≤ Real.log L := Real.log_le_log (by linarith) h_le_hyp_11758
  rw [Real.log_mul (by linarith : (0 : ℝ) < A).ne' (by linarith : (0 : ℝ) < CoreArithmeticNs966).ne']
  have e1 : (N : ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul log_le_fld_16 (by linarith) (by positivity) (by positivity)
  have e2 : (N : ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right log_le_fld_16 (by positivity)
  have has_deriv_eq_lem_62 : (d : ℝ) ≤ d ^ 2 := by nlinarith
  have h_poly_hyp_102 : (d : ℝ) ^ 2 ≤ d ^ 3 := by nlinarith
  have h_eq_hyp_7690 : 2 * (d : ℝ) + 1 ≤ 8 * d ^ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_7690 h_log_abs_hyp_6]

theorem norm_prod_le_lem {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} {P : (MvPolynomial (Fin 1) ℤ)[X]}
    (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d) (hhom : F.IsHomogeneous d) (ha : polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 ≠ 0)
    (m0 : Fin 1 →₀ ℕ)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : MvPolynomial.eval (fun _ => (1 : ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d : ℝ)) ^ 3 * (1 + Real.log (PolynomialRingsNs2010 F)) := by
  have h_eq_hyp_998 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvpoly_poly_weighted_homog_eq_lem_10 hhom k
  generalize hf : P.map (MvPolynomial.eval fun _ : Fin 1 => (1 : ℤ)) = f
  have hcf : (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d (d - 1) := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have h_le_hyp_4022 : 0 ≤ PolynomialRingsNs2010 F := by unfold PolynomialRingsNs2010; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfB : ∀ k, |((f.coeff k : ℤ) : ℝ)| ≤ PolynomialRingsNs2010 F := by
    intro k
    obtain ⟨m, hm, -⟩ := mvpoly_poly_coeff_exists_lem_44 (P.coeff k) _ (h_eq_hyp_998 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact supp_coeff_le_of_mvpoly_poly_lem_18 F _
  have core_arithmetic_eq_zero_lem_46 : ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, coeff_eq_zero_of_mvpoly_poly_lem_44 hhom hk, map_zero]
  have h_abs_hyp_160 : ∀ k, |(((derivative f).coeff k : ℤ) : ℝ)| ≤ d * PolynomialRingsNs2010 F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk : k + 1 ≤ d
    · have hk' : |(((k : ℤ) + 1 : ℤ) : ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ PolynomialRingsNs2010 F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) h_le_hyp_4022
        _ = d * PolynomialRingsNs2010 F := mul_comm _ _
    · rw [core_arithmetic_eq_zero_lem_46 (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022
  have hres := abs_le_of_coeff_lem_8 f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022)
    (fun k => (hfB k).trans (le_mul_of_one_le_left h_le_hyp_4022 core_arithmetic_eq_lem_3242)) h_abs_hyp_160
  rw [← hcf] at hres
  have hA1 : (1 : ℝ) ≤ |((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h_le_hyp_11758 : |((polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 : ℤ) : ℝ)| ≤ PolynomialRingsNs2010 F := by rw [coeff_eq_of_mvpoly_poly_lem_86 hhom]; exact supp_coeff_le_of_mvpoly_poly_lem_18 F _
  have val_fld_5610 : (1 : ℝ) ≤ |((c : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold artinGaloisDef
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 val_fld_5610)]
  exact abelian_heights_le_lem_230 hd (by omega) hA1 h_le_hyp_11758 val_fld_5610 hres

theorem mvpoly_poly_prop_lem_212 (p : ℕ) [Fact p.Prime] {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    {P : (MvPolynomial (Fin 1) ℤ)[X]} (hP : MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd : 1 ≤ d)
    (hhom : F.IsHomogeneous d) (m0 : Fin 1 →₀ ℕ) (hpa : ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0)
    (hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) F) := by
  refine mvpoly_poly_prop_lem_236 (K := PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact coeff_eq_zero_of_mvpoly_poly_lem_44 hhom hk)
    (by rw [← hP, mvpoly_poly_coeff_eq_lem_30 hhom, coeff_eq_of_mvpoly_poly_lem_86 hhom]) (polynomial_rings_ne_zero_lem_408 p hpa) ?_
  intro h
  apply polynomial_rings_ne_zero_lem_408 p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp

end WittSubspaceNs82

open Polynomial WittSubspaceNs82 in
theorem matrix_linear_eq_lem_8228 : IsMvpolyPolyLogExistsPred20 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩ : ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have h_eq_hyp_998 : ∀ k : ℕ, (P.coeff k).IsWeightedHomogeneous (fun _ : Fin 1 => (1 : ℤ)) ((d : ℤ) - k) := by
    intro k; rw [← hP]; exact mvpoly_poly_weighted_homog_eq_lem_10 hhom k
  have hr0 := nat_deg_ne_zero_of_mvpoly_poly_lem hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, matrix_linear_eq_of_mvpoly_poly_lem_12, huniq⟩ := mvpoly_poly_deriv_exists_lem_46 h_eq_hyp_998 d (d - 1)
  have hc : (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    norm_prod_le_lem hP hd hhom ha m0 matrix_linear_eq_of_mvpoly_poly_lem_12 hc, ?_⟩
  intro p _ h_nat_deg_hyp
  have hpa : ¬ (p : ℤ) ∣ polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 := fun h => h_nat_deg_hyp (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => h_nat_deg_hyp (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, mvpoly_poly_prop_lem_212 p hP hd hhom m0 hpa hpc⟩

end Arithmetic2.Roth
