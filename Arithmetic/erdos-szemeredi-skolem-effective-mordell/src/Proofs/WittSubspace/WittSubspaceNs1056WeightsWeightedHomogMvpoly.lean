module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
import Proofs.WittSubspace.WittSubspaceNs1048IdealEq354

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem weighted_homog_prop_of_mvpoly_poly_lem_40 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem weighted_homog_prop_of_mvpoly_poly_lem_14 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem weighted_homog_sum_mem_of_mvpoly_poly_lem_4 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem weighted_homog_prop_of_mvpoly_poly_lem_84 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem weighted_homog_prop_of_mvpoly_poly_lem_70 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem weighted_homog_prop_of_mvpoly_poly_lem_92 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem weighted_homog_prop_of_mvpoly_poly_lem_64 {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem weighted_homog_deriv_prop_of_mvpoly_poly_lem {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem weighted_homog_prop_of_mvpoly_poly_lem_80 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem witt_subspace_eq_lem_640 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (Arithmetic2.Roth.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, Arithmetic2.Roth.wt]
private theorem weighted_homog_prop_of_mvpoly_poly_lem_72 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvpolyPolySuppDef_86 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    weighted_homog_prop_of_mvpoly_poly_lem_84 (weighted_homog_prop_of_mvpoly_poly_lem_80 p h) (by simpa using h.pow p)
  unfold mvpolyPolySuppDef_86
  exact weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem weighted_homog_prop_lem_14 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (mvpolyPolyDef_976 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic2.Roth.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [Arithmetic2.Roth.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (Arithmetic2.Roth.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (Arithmetic2.Roth.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [Arithmetic2.Roth.wt]
  rw [mvpolyPolyDef_976]
  exact weighted_homog_prop_of_mvpoly_poly_lem_84 h1 h2
private theorem witt_subspace_eq_lem_540 (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem witt_subspace_eq_of_coprime_lem_4 {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have absDef_164 : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨absDef_164, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, absDef_164] at e
  nlinarith [e]
private theorem mvpoly_poly_eq_lem_2034 {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem witt_subspace_dvd_of_mvpoly_poly_lem_8 {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with val_fld_4140
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, val_fld_4140, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases core_arithmetic_eq_zero_lem_46 : f = 0
  · rw [core_arithmetic_eq_zero_lem_46]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => core_arithmetic_eq_zero_lem_46 (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← witt_subspace_eq_lem_640, ← witt_subspace_eq_lem_640, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have core_arithmetic_exists_lem_630 : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := witt_subspace_eq_of_coprime_lem_4 hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [mvpoly_poly_eq_lem_2034, e, map_mul, map_pow]
      ring
    rw [key]
    exact Dvd.dvd.mul_left (sub_dvd_pow_sub_pow _ _ _) _
  set κ : K := ∑ m ∈ f.support, f.coeff m * lam ^ (m 0 / b)
  have hsum : h' ∣ f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) := by
    have hT : C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) = ∑ m ∈ f.support, T m := by
      simp only [T, κ, map_sum, Finset.sum_mul]
    rw [show f - C κ * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b))) =
        ∑ m ∈ f.support, (monomial m (f.coeff m) - T m) by
      rw [hT, Finset.sum_sub_distrib, support_sum_monomial_coeff]]
    exact Finset.dvd_sum core_arithmetic_exists_lem_630
  have h_step_hyp_22656 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, val_fld_4140, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, h_step_hyp_22656, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at matrix_linear_eq_of_mvpoly_poly_lem_12
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 matrix_linear_eq_of_mvpoly_poly_lem_12 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem mvpoly_poly_prime_prop_lem {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have h_step_hyp_42908 : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd h_step_hyp_42908).resolve_left hX
    refine mvpoly_poly_prime_prop_lem hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem coeff_nat_deg_mem_of_poly_lem {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with h_step_hyp_45322
  have ht : t * φ u = -(φ v) := div_mul_cancel₀ _ hu'
  have hom : Polynomial.eval₂ φ t (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X]
    rw [mul_comm, ht]; ring
  have h1 : Polynomial.eval₂ φ t F = φ (c 0) := by
    rw [hF, Polynomial.eval₂_finsetSum, Finset.sum_range_succ']
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_pow, hom]
  have h2 : Polynomial.eval₂ φ t F = ∑ k ∈ Finset.range (F.natDegree + 1), φ (F.coeff k) * t ^ k :=
    Polynomial.eval₂_eq_sum_range _ _
  apply hφ
  rw [map_mul, map_pow, ← h1, h2, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ F.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have deriv_coeff_nat_deg_le_lem_6 : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [deriv_coeff_nat_deg_le_lem_6, ← ht]
  ring

section h_step_hyp_34754
variable {p : ℕ} [Fact p.Prime]

private theorem weighted_homog_coeff_sum_mem_lem {a b E N abs_lt_lem_228 : ℕ} {u v : MatrixLinearNs1918 p} {Q : ArtinGaloisNs444 p} (hQ : IsWeightedHomogCoeffEqZeroPred p a b E Q)
    (hu : u.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) abs_lt_lem_228)
    (core_arithmetic_eq_lem_15176 : v.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (abs_lt_lem_228 + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (Arithmetic2.Roth.wt a b) (E + N * abs_lt_lem_228) := by
  refine weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun k hk => ?_
  have h_le_hyp_13218 : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact weighted_homog_prop_of_mvpoly_poly_lem_14 (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine weighted_homog_prop_of_mvpoly_poly_lem_40
    (((hQ k).1.mul ((weighted_homog_prop_of_mvpoly_poly_lem_70 core_arithmetic_eq_lem_15176).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * abs_lt_lem_228 ≤ N * abs_lt_lem_228 := Nat.mul_le_mul_right abs_lt_lem_228 h_le_hyp_13218
  zify [hE, h_le_hyp_13218, h1]
  ring
private theorem weighted_homog_deriv_exists_lem {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : MatrixLinearNs1918 p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (weighted_homog_deriv_prop_of_mvpoly_poly_lem h 0)
private theorem deriv_eq_of_abs_lem_4 (h : MatrixLinearNs1918 p) : ∀ (m : ℕ) (F : MatrixLinearNs1918 p),
    h ∣ (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[m] (h ^ m * F) -
      (m.factorial : MatrixLinearNs1918 p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := deriv_eq_of_abs_lem_4 h m (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : MatrixLinearNs1918 p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : MatrixLinearNs1918 p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : MatrixLinearNs1918 p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem poly_deriv_eq_lem_96 (b : ℕ) (f : MatrixLinearNs1918 p) : mvpolyPolyDerivDef_70 p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [mvpolyPolyDerivDef_70, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem poly_deriv_eq_lem_36 (b n : ℕ) (f : MatrixLinearNs1918 p) :
    (mvpolyPolyDerivDef_70 p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, poly_deriv_eq_lem_96, ih]
private theorem witt_subspace_eq_lem_2372 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b n : ℕ) (f g : ArtinGaloisNs444 p) :
    (mvpolyPolyDerivDef_70 p b)^[n] (f + g) = (mvpolyPolyDerivDef_70 p b)^[n] f + (mvpolyPolyDerivDef_70 p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (h_step_hyp_27522 p 0 b 0 f g).2.2.2, ih]
private theorem poly_eq_lem_202 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b m : ℕ) (h r : MatrixLinearNs1918 p) (om : ArtinGaloisNs444 p)
    (hom : mvpolyPolyDerivDef_70 p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : ArtinGaloisNs444 p)
    (hf : ∃ A B : ArtinGaloisNs444 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : ArtinGaloisNs444 p, mvpolyPolyDerivDef_70 p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : ArtinGaloisNs444 p, mvpolyPolyDerivDef_70 p b (f * g) = mvpolyPolyDerivDef_70 p b f * g + f * mvpolyPolyDerivDef_70 p b g :=
    fun f g => (h_step_hyp_27522 p 0 b 0 f g).2.2.1
  have matrix_linear_le_lem_250 : ∀ f g : ArtinGaloisNs444 p, mvpolyPolyDerivDef_70 p b (f + g) = mvpolyPolyDerivDef_70 p b f + mvpolyPolyDerivDef_70 p b g :=
    fun f g => (h_step_hyp_27522 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : MatrixLinearNs1918 p) * pderiv 0 h) * A + Polynomial.C h * mvpolyPolyDerivDef_70 p b A +
      Polynomial.C (h ^ t * r) * B, mvpolyPolyDerivDef_70 p b B, ?_⟩
  rw [matrix_linear_le_lem_250, hmul, hmul, poly_deriv_eq_lem_96, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem poly_eq_lem_304 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b : ℕ) (h r : MatrixLinearNs1918 p) (om : ArtinGaloisNs444 p)
    (hom : mvpolyPolyDerivDef_70 p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : ArtinGaloisNs444 p, (∃ A B : ArtinGaloisNs444 p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : ArtinGaloisNs444 p, (mvpolyPolyDerivDef_70 p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (poly_eq_lem_202 h_step_hyp_27522 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem witt_subspace_eq_zero_of_poly_lem (ε : ArtinGaloisNs444 p →+* CoreArithmeticNs2718 p) (z : Fin 2 → CoreArithmeticNs2718 p) (h : MatrixLinearNs1918 p) (om : ArtinGaloisNs444 p)
    (h_le_hyp_14570 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : ArtinGaloisNs444 p)
    (hf : ∃ A B : ArtinGaloisNs444 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, h_le_hyp_14570, hom, map_pow, hh]
  simp
private theorem poly_abs_eq_zero_lem_4 (h_step_hyp_27522 : IsPrimeNatDegLePred) (b : ℕ) (ε : ArtinGaloisNs444 p →+* CoreArithmeticNs2718 p) (z : Fin 2 → CoreArithmeticNs2718 p)
    (h_le_hyp_14570 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : MatrixLinearNs1918 p) (Q : ArtinGaloisNs444 p), (∀ j < m, ε ((mvpolyPolyDerivDef_70 p b)^[j] Q) = 0) →
      ε ((mvpolyPolyDerivDef_70 p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((mvpolyPolyDerivDef_70 p b)^[m] Q)
  | 0, c, Q, _ => by simp [h_le_hyp_14570]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (h_step_hyp_27522 p 0 b 0 _ _).2.2.1, poly_deriv_eq_lem_96,
      witt_subspace_eq_lem_2372 h_step_hyp_27522, map_add,
      poly_abs_eq_zero_lem_4 h_step_hyp_27522 b ε z h_le_hyp_14570 m _ Q (fun j hj => hQ j (by omega)),
      poly_abs_eq_zero_lem_4 h_step_hyp_27522 b ε z h_le_hyp_14570 m c (mvpolyPolyDerivDef_70 p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_440 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem witt_subspace_eq_of_mvpoly_poly_lem_138 {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem witt_coeff_eq_of_mvpoly_poly_lem_4 (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) ((wittMvpolyPolyDef_52 p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (CoreArithmeticNs2718 p)).coeff j := by
  have h1 : ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) ((wittMvpolyPolyDef_52 p Ψ).coeff j) =
      (WittVector.map (ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 →+* CoreArithmeticNs2718 p) (wittMvpolyPolyDef_52 p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 →+* CoreArithmeticNs2718 p) (wittMvpolyPolyDef_52 p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (CoreArithmeticNs2718 p)) := by
    rw [wittMvpolyPolyDef_52, polynomial_rings_eq_of_mvpoly_poly_lem_440, witt_subspace_eq_of_mvpoly_poly_lem_138, polynomial_rings_eq_of_mvpoly_poly_lem_440, polynomial_rings_eq_of_mvpoly_poly_lem_440]
    congr 2
    funext i
    exact witt_eq_lem_228 (K := CoreArithmeticNs2718 p) (dep := wittPrimeDef_4) (wittDef_82 p (CoreArithmeticNs2718 p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end h_step_hyp_34754

theorem witt_subspace_prop_lem_22 (h_step_hyp_16278 : IsPolyPrimeEqPred2) (h_step_hyp_26398 : IsMvpolyPolyWeightedHomogEqPred) (h_step_hyp_43056 : IsMvpolyPolyPrimeEqPred12) (h_step_hyp_27522 : IsPrimeNatDegLePred) (h_step_hyp_7112 : IsMvpolyPolyWeightedHomogExistsPred32)
    (h_step_hyp_57300 : IsPrimeEqPred130) : IsPrimeCoprimeNeZeroPred6 := by
  intro p _ a b E i x Q ha hb hab h_lt_hyp_1898 hx hQ hip hind hnot
  have : CharP (CoreArithmeticNs2718 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (CoreArithmeticNs2718 p)).injective p
  have hp : p.Prime := Fact.out
  have h_step_hyp_50392 : (b : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_ne_zero_hyp_1380 : ((x 0 : ℤ) : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_ne_zero_hyp_1748 : ((x 1 : ℤ) : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (CoreArithmeticNs2718 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_step_hyp_29950 : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) =
      C (((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : CoreArithmeticNs2718 p) ^ b) * X 1 ^ a := by
    simp [mvpolyPolyMvpolyDef_204, mvpolyPolyDef_976]
  have hpd : pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) = C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_step_hyp_29950, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a ≠ 0 := mul_ne_zero h_step_hyp_50392 (pow_ne_zero _ h_ne_zero_hyp_1748)
  have hX : ¬ (X 0 : MatrixLinearNs1918 p) ∣ mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → CoreArithmeticNs2718 p)) he
    rw [h_step_hyp_29950] at h
    simp [zero_pow hb.ne', h_ne_zero_hyp_1380] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → CoreArithmeticNs2718 p, z = fun j => ((x j : ℤ) : CoreArithmeticNs2718 p) := ⟨_, rfl⟩
  have h_step_hyp_34180 : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [h_step_hyp_29950, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : ArtinGaloisNs444 p →+* CoreArithmeticNs2718 p, ∀ f, artin_galois_mem_of_mvpoly_poly_lem_22 p a b x f = ε f :=
    ⟨(ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4 →+* CoreArithmeticNs2718 p).comp (IsCoreArithmeticEqPred10 p a b), fun _ => rfl⟩
  have h_le_hyp_14570 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact h_step_hyp_16278 p a b x f
  have h_step_hyp_22656 : eval z (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) = 0 := by
    rw [h_step_hyp_34180]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_log_norm_hyp_2 := weighted_homog_prop_lem_14 a b x
  have h_step_hyp_27242 : eval x (mvpolyPolyDef_976 a b x) = 0 := by
    simp only [mvpolyPolyDef_976, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_step_hyp_7450 : ε (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) = 0 := by
    rw [← hε]
    show ev (CoreArithmeticNs2718 p) wittPrimeDef_4 (wittDef_82 p (CoreArithmeticNs2718 p) x) (IsCoreArithmeticEqPred10 p a b (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x))) = 0
    rw [(h_step_hyp_26398 p a b (a * b) (mvpolyPolyDef_976 a b x) h_log_norm_hyp_2).1]
    simp only [map_sub, map_mul, map_pow]
    rw [witt_coeff_eq_of_mvpoly_poly_lem_4 x _ 1 (by norm_num), witt_coeff_eq_of_mvpoly_poly_lem_4 x _ 0 (by norm_num), h_step_hyp_27242]
    simp [hp.ne_zero]
  have h_step_hyp_20870 : mvpolyPolyDerivDef_70 p b (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x)) = Polynomial.C (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ (p - 1) *
      -(C (b : CoreArithmeticNs2718 p) * X 1 ^ p * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)))) := by
    rw [(h_step_hyp_7112 p a b 0 (mvpolyPolyDef_976 a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, log_height_le_lem_26, heq⟩ := hind
  obtain ⟨g, hg⟩ := log_height_le_lem_26 0
  have hg' : c 0 = mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ i * g) +
      mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have log_height_finrank_log_le_lem_8 : eval z s ≠ 0 := by
    intro h0
    have hdvd : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ∣ s := by
      rw [h_step_hyp_34180]
      exact witt_subspace_dvd_of_mvpoly_poly_lem_8 hb hab z (by rw [hz]; exact h_ne_zero_hyp_1380) (by rw [hz]; exact h_ne_zero_hyp_1748) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [h_step_hyp_22656] at hu
    exact not_isUnit_zero hu
  have h_mem_hyp_1406 : ∀ m < i, ε ((mvpolyPolyDerivDef_70 p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := poly_eq_lem_304 h_step_hyp_27522 b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) _ _ h_step_hyp_20870 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine witt_subspace_eq_zero_of_poly_lem ε z _ _ h_le_hyp_14570 h_step_hyp_22656 h_step_hyp_7450 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ m < i, ε ((mvpolyPolyDerivDef_70 p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m h_eq_hyp_7134 =>
      intro hm
      have h1 := poly_abs_eq_zero_lem_4 h_step_hyp_27522 b ε z h_le_hyp_14570 m s Q (fun j hj => h_eq_hyp_7134 j hj (by omega))
      rw [h_mem_hyp_1406 m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left log_height_finrank_log_le_lem_8
  have zmodDef_48 : ε ((mvpolyPolyDerivDef_70 p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * g) := by
    rw [hsplit, witt_subspace_eq_lem_2372 h_step_hyp_27522, map_add, poly_deriv_eq_lem_36, h_le_hyp_14570]
    have hB0 : ε ((mvpolyPolyDerivDef_70 p b)^[i] (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := poly_eq_lem_304 h_step_hyp_27522 b (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) _ _ h_step_hyp_20870 i
        (p - i - 1 + 1) (by omega)
        (mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact witt_subspace_eq_zero_of_poly_lem ε z _ _ h_le_hyp_14570 h_step_hyp_22656 h_step_hyp_7450 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := deriv_eq_of_abs_lem_4 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_step_hyp_22656, zero_mul, zero_add]
  have htop := poly_abs_eq_zero_lem_4 h_step_hyp_27522 b ε z h_le_hyp_14570 i s Q polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [hε]
  intro h0
  rw [h0, mul_zero, zmodDef_48] at htop
  obtain ⟨u, hu⟩ : ∃ u : MatrixLinearNs1918 p, u = pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : MatrixLinearNs1918 p, v = C (b : CoreArithmeticNs2718 p) * X 1 ^ p * mvpolyPolyMvpolyDef_56 p (mvpolyPolyDef_976 a b x) := ⟨_, rfl⟩
  have h_step_hyp_45970 : mvpolyPolyDerivDef_54 p b (mvpolyPolyDef_976 a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, core_arithmetic_eq_lem_15176]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p • ((b - 1) • Arithmetic2.Roth.wt a b 0)) := by
    rw [hu, hpd]
    exact (weighted_homog_prop_of_mvpoly_poly_lem_92
      ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (Arithmetic2.Roth.wt a b) (p • ((b - 1) • Arithmetic2.Roth.wt a b 0) + p * (a + b)) := by
    rw [core_arithmetic_eq_lem_15176]
    refine weighted_homog_prop_of_mvpoly_poly_lem_40 ((weighted_homog_prop_of_mvpoly_poly_lem_92
      ((isWeightedHomogeneous_X (CoreArithmeticNs2718 p) (Arithmetic2.Roth.wt a b) 1).pow p) _).mul
      (weighted_homog_prop_of_mvpoly_poly_lem_64 _ (weighted_homog_prop_of_mvpoly_poly_lem_72 p h_log_norm_hyp_2))) ?_
    exact witt_subspace_eq_lem_540 p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have matrix_linear_eq_lem_5150 := coeff_nat_deg_mem_of_poly_lem u v hu0 (Polynomial.C s * Q) n c (by rw [heq, h_step_hyp_45970])
  rw [← hN] at matrix_linear_eq_lem_5150
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← matrix_linear_eq_lem_5150, hg']
    ring
  have h_eq_hyp_838 := hs.mul (weighted_homog_coeff_sum_mem_lem (N := N) hQ huw hvw)
  rw [hG] at h_eq_hyp_838
  obtain ⟨e', h_step_hyp_10708⟩ := weighted_homog_deriv_exists_lem i h_eq_hyp_838
  obtain ⟨t, ht⟩ := deriv_eq_of_abs_lem_4 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) i (u ^ N * g)
  have h_step_hyp_10432 : eval z ((⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[i]
      (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_step_hyp_22656, zero_mul, zero_add,
      show (i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * (u ^ N * g) =
        (i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ∣ (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[i]
      (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ^ i * (u ^ N * g)) := by
    rw [h_step_hyp_34180]
    rw [h_step_hyp_34180] at h_step_hyp_10432 h_step_hyp_10708
    exact witt_subspace_dvd_of_mvpoly_poly_lem_8 hb hab z (by rw [hz]; exact h_ne_zero_hyp_1380) (by rw [hz]; exact h_ne_zero_hyp_1748) h_step_hyp_10708 h_step_hyp_10432
  have h_eq_hyp_1326 : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ∣ (i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have h_step_hyp_22504 : (i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : CoreArithmeticNs2718 p) * ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * u ^ N =
        (C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) * X 0 ^ (b - 1) : MatrixLinearNs1918 p) ^ k =
        C (((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : MatrixLinearNs1918 p) * pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * (u ^ N * g)
        = (i.factorial : MatrixLinearNs1918 p) * (pderiv 0 (mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : MatrixLinearNs1918 p) * (C (((b : CoreArithmeticNs2718 p) * ((x 1 : ℤ) : CoreArithmeticNs2718 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [h_step_hyp_22504] at h_eq_hyp_1326
  have hfac : (i.factorial : CoreArithmeticNs2718 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (CoreArithmeticNs2718 p) p, hp.dvd_factorial]
    omega
  have h_step_hyp_50456 : mvpolyPolyMvpolyDef_204 p (mvpolyPolyDef_976 a b x) ∣ g := by
    have h1 := mvpoly_poly_prime_prop_lem hX _ h_eq_hyp_1326
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ h_step_hyp_50456
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end Arithmetic2.Roth.WittSubspaceNs1056
