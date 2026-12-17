module
public import Proofs.MvPolynomial.MvpolyPolyDet
import Proofs.WittVector.WittMvpolyLinearMapEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section Weights
variable {k : Type*} [CommRing k] {w : Fin 2 → ℕ}

private theorem of_mvpoly_lem_162 {φ : MvPolynomial (Fin 2) k} {n n' : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (e : n = n') : φ.IsWeightedHomogeneous w n' := e ▸ h

private theorem of_mvpoly_lem_63 {φ : MvPolynomial (Fin 2) k} (hφ : φ = 0) (n : ℕ) :
    φ.IsWeightedHomogeneous w n := by
  subst hφ
  intro d hd
  simp at hd

private theorem sum_mem_of_mvpoly_finset_lem_13 {ι : Type*} (s : Finset ι) (φ : ι → MvPolynomial (Fin 2) k)
    {n : ℕ} (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w n) : (∑ i ∈ s, φ i).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sum_mem _ fun i hi => (mem_weightedHomogeneousSubmodule k w n (φ i)).2 (h i hi))
private theorem of_mvpoly_lem_384 {φ ψ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) (hψ : ψ.IsWeightedHomogeneous w n) :
    (φ - ψ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ)
      ((mem_weightedHomogeneousSubmodule k w n ψ).2 hψ))
private theorem of_mvpoly_lem_328 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (hφ : φ.IsWeightedHomogeneous w n) : (-φ).IsWeightedHomogeneous w n :=
  (mem_weightedHomogeneousSubmodule k w n _).1
    (Submodule.neg_mem _ ((mem_weightedHomogeneousSubmodule k w n φ).2 hφ))
private theorem of_mvpoly_lem_427 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (r : k) : (C r * φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_C_mul] at hd
  exact h (right_ne_zero_of_mul hd)
private theorem of_mvpoly_ring_hom_lem_24 {k' : Type*} [CommRing k'] (f : k →+* k')
    {φ : MvPolynomial (Fin 2) k} {n : ℕ} (h : φ.IsWeightedHomogeneous w n) :
    (map f φ).IsWeightedHomogeneous w n := by
  intro d hd
  rw [coeff_map] at hd
  exact h fun h0 => hd (by rw [h0, map_zero])
private theorem mvpoly_lem_149 {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) : (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h2 := h (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega
private theorem of_mvpoly_lem_365 (q : ℕ) {φ : MvPolynomial (Fin 2) k} {n : ℕ}
    (h : φ.IsWeightedHomogeneous w n) : (expand q φ).IsWeightedHomogeneous w (q * n) := by
  rw [φ.as_sum, map_sum]
  refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun d hd => ?_
  rw [expand_monomial]
  have hdn : Finsupp.weight w d = n := h (mem_support_iff.1 hd)
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [map_nsmul, hdn, smul_eq_mul]

end Weights
private theorem finsupp_eq_lem_31 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (aux_sym_5167.AuxNs191.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, aux_sym_5167.AuxNs191.wt]
private theorem of_mvpoly_lem_334 (p : ℕ) {w : Fin 2 → ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {δ : ℕ}
    (h : Φ.IsWeightedHomogeneous w δ) : (mvpolyCoeffSumDef_31 p Φ).IsWeightedHomogeneous w (p * δ) := by
  have hD : (expand p Φ - Φ ^ p).IsWeightedHomogeneous w (p * δ) :=
    of_mvpoly_lem_384 (of_mvpoly_lem_365 p h) (by simpa using h.pow p)
  unfold mvpolyCoeffSumDef_31
  exact sum_mem_of_mvpoly_finset_lem_13 _ _ fun d hd =>
    isWeightedHomogeneous_monomial _ _ _ (hD (mem_support_iff.1 hd))
private theorem aux_lem_15582 (a b : ℕ) (x : Fin 2 → ℤ) :
    IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_7392 a b x) (a * b) := by
  have h1 : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (C (x 1 ^ a) * X 0 ^ b : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) (x 1 ^ a)).mul
      ((isWeightedHomogeneous_X ℤ (aux_sym_5167.AuxNs191.wt a b) (0 : Fin 2)).pow b)
    convert this using 1
    simp [aux_sym_5167.AuxNs191.wt, mul_comm]
  have h2 : IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (C (x 0 ^ b) * X 1 ^ a : MvPolynomial (Fin 2) ℤ) (a * b) := by
    have := (isWeightedHomogeneous_C (aux_sym_5167.AuxNs191.wt a b) (x 0 ^ b)).mul
      ((isWeightedHomogeneous_X ℤ (aux_sym_5167.AuxNs191.wt a b) (1 : Fin 2)).pow a)
    convert this using 1
    simp [aux_sym_5167.AuxNs191.wt]
  rw [aux_sym_7392]
  exact of_mvpoly_lem_384 h1 h2
private theorem aux_eq_lem_2767 (p a b : ℕ) (hb : 0 < b) :
    p • b + p * (a * b) = p • ((b - 1) • a) + p * (a + b) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [smul_eq_mul, Nat.add_sub_cancel]
  ring
private theorem eq_of_coprime_lem_4 {a b m0 m1 n0 n1 : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (e : m0 * a + m1 * b = n0 * a + n1 * b) :
    m0 % b = n0 % b ∧ m1 + a * (m0 / b) = n1 + a * (n0 / b) := by
  have aux_sym_3024 : m0 % b = n0 % b := by
    have h1 : a * m0 % b = a * n0 % b := by
      have : (m0 * a + m1 * b) % b = (n0 * a + n1 * b) % b := by rw [e]
      rwa [mul_comm m0, mul_comm n0, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at this
    exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hab) h1
  refine ⟨aux_sym_3024, Nat.eq_of_mul_eq_mul_left hb ?_⟩
  have h1 := Nat.mod_add_div m0 b
  have h2 := Nat.mod_add_div n0 b
  rw [← h1, ← h2, aux_sym_3024] at e
  nlinarith [e]
private theorem aux_lem_25735 {R : Type*} [CommSemiring R] (m : Fin 2 →₀ ℕ) (c : R) :
    monomial m c = C c * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]
private theorem of_mvpoly_coprime_lem {K : Type*} [Field K] {a b N : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (z : Fin 2 → K) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) N) (hz : eval z f = 0) :
    C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a ∣ f := by
  set lam : K := z 0 ^ b / z 1 ^ a with aux_sym_6910
  have hza : z 1 ^ a ≠ 0 := pow_ne_zero _ h1
  have hl : C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a =
      C (z 1 ^ a) * (X 0 ^ b - C lam * X 1 ^ a : MvPolynomial (Fin 2) K) := by
    rw [mul_sub, ← mul_assoc, ← C_mul, aux_sym_6910, mul_div_cancel₀ _ hza]
  rw [hl, (IsUnit.map C (Ne.isUnit hza)).mul_left_dvd]
  set h' : MvPolynomial (Fin 2) K := X 0 ^ b - C lam * X 1 ^ a with hh'
  by_cases aux_sym_706 : f = 0
  · rw [aux_sym_706]; exact dvd_zero _
  obtain ⟨m₀, hm₀⟩ : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => aux_sym_706 (support_eq_empty.1 h)
  let T : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) K := fun m =>
    C (f.coeff m * lam ^ (m 0 / b)) * (X 0 ^ (m₀ 0 % b) * X 1 ^ (m₀ 1 + a * (m₀ 0 / b)))
  have hw : ∀ m ∈ f.support, m 0 * a + m 1 * b = m₀ 0 * a + m₀ 1 * b := fun m hm => by
    rw [← finsupp_eq_lem_31, ← finsupp_eq_lem_31, hf (mem_support_iff.1 hm), hf (mem_support_iff.1 hm₀)]
  have aux_sym_5024 : ∀ m ∈ f.support, h' ∣ monomial m (f.coeff m) - T m := by
    intro m hm
    obtain ⟨e1, e2⟩ := eq_of_coprime_lem_4 hb hab (hw m hm)
    have e : (X 0 ^ m 0 : MvPolynomial (Fin 2) K) = X 0 ^ (m 0 % b) * (X 0 ^ b) ^ (m 0 / b) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    have key : monomial m (f.coeff m) - T m = C (f.coeff m) * X 0 ^ (m 0 % b) * X 1 ^ m 1 *
        ((X 0 ^ b) ^ (m 0 / b) - (C lam * X 1 ^ a) ^ (m 0 / b)) := by
      simp only [T, ← e1, ← e2]
      rw [aux_lem_25735, e, map_mul, map_pow]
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
    exact Finset.dvd_sum aux_sym_5024
  have h_step_20032 : eval z h' = 0 := by
    simp only [hh', map_sub, map_mul, map_pow, eval_X, eval_C, aux_sym_6910, div_mul_cancel₀ _ hza, sub_self]
  obtain ⟨t, ht⟩ := hsum
  have aux_sym_398 := congrArg (eval z) ht
  simp only [map_sub, map_mul, map_pow, hz, h_step_20032, zero_mul, zero_sub, neg_eq_zero, eval_C, eval_X] at aux_sym_398
  have hκ : κ = 0 := by
    rcases mul_eq_zero.1 aux_sym_398 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 h0
      · exact absurd (pow_eq_zero_iff'.1 h).1 h1
  rw [hκ, C_0, zero_mul, sub_zero] at ht
  exact ⟨t, ht⟩
private theorem mvpoly_prime_lem {K : Type*} [Field K] {h y : MvPolynomial (Fin 2) K}
    (hX : ¬ X 0 ∣ h) : ∀ e : ℕ, h ∣ X 0 ^ e * y → h ∣ y
  | 0, hd => by simpa using hd
  | e + 1, ⟨t, ht⟩ => by
    have hp : Prime (X 0 : MvPolynomial (Fin 2) K) := by
      have hq := Polynomial.prime_X (R := MvPolynomial (Fin 1) K)
      rw [← finSuccEquiv_X_zero (R := K) (n := 1)] at hq
      exact (MulEquiv.prime_iff (finSuccEquiv K 1).toMulEquiv).mp hq
    have h_step_37899 : X 0 ∣ h * t := ⟨X 0 ^ e * y, by rw [← ht]; ring⟩
    obtain ⟨t', rfl⟩ := (hp.dvd_or_dvd h_step_37899).resolve_left hX
    refine mvpoly_prime_lem hX e ⟨t', mul_left_cancel₀ hp.ne_zero ?_⟩
    linear_combination ht

private theorem poly_finset_mem_lem_2 {R : Type*} [CommRing R] [IsDomain R] (u v : R) (hu : u ≠ 0)
    (F : Polynomial R) (n : ℕ) (c : ℕ → R)
    (hF : F = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j) :
    u ^ F.natDegree * c 0 =
      ∑ k ∈ Finset.range (F.natDegree + 1), F.coeff k * (-v) ^ k * u ^ (F.natDegree - k) := by
  have hφ : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  set φ := algebraMap R (FractionRing R)
  have hu' : φ u ≠ 0 := (map_ne_zero_iff _ hφ).2 hu
  set t : FractionRing R := -(φ v) / φ u with h_step_40009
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
  have aux_sym_5406 : φ u ^ F.natDegree = φ u ^ (F.natDegree - k) * φ u ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  simp only [map_mul, map_pow, map_neg]
  rw [aux_sym_5406, ← ht]
  ring

section h_step_30626
variable {p : ℕ} [Fact p.Prime]

private theorem finset_coeff_mem_lem_2 {a b E N aux_sym_4892 : ℕ} {u v : aux_sym_7579 p} {Q : aux_sym_1448 p} (hQ : coeffDef_16 p a b E Q)
    (hu : u.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) aux_sym_4892)
    (aux_sym_6589 : v.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (aux_sym_4892 + p * (a + b))) :
    (∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k)).IsWeightedHomogeneous
      (aux_sym_5167.AuxNs191.wt a b) (E + N * aux_sym_4892) := by
  refine sum_mem_of_mvpoly_finset_lem_13 _ _ fun k hk => ?_
  have h_step_47642 : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  by_cases hE : p * (a + b) * k ≤ E
  swap
  · exact of_mvpoly_lem_63 (by rw [(hQ k).2 (not_le.mp hE)]; simp) _
  refine of_mvpoly_lem_162
    (((hQ k).1.mul ((of_mvpoly_lem_328 aux_sym_6589).pow k)).mul (hu.pow (N - k))) ?_
  simp only [smul_eq_mul]
  have h1 : k * aux_sym_4892 ≤ N * aux_sym_4892 := Nat.mul_le_mul_right aux_sym_4892 h_step_47642
  zify [hE, h_step_47642, h1]
  ring
private theorem derivation_mvpoly_exists_lem {w : Fin 2 → ℕ} (n : ℕ) :
    ∀ {φ : aux_sym_7579 p} {e : ℕ}, φ.IsWeightedHomogeneous w e →
      ∃ e', ((⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n] φ).IsWeightedHomogeneous w e' := by
  induction n with
  | zero => exact fun h => ⟨_, h⟩
  | succ n ih =>
    intro φ e h
    rw [Function.iterate_succ_apply]
    exact ih (mvpoly_lem_149 h 0)
private theorem derivation_mvpoly_lem_4 (h : aux_sym_7579 p) : ∀ (m : ℕ) (F : aux_sym_7579 p),
    h ∣ (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[m] (h ^ m * F) -
      (m.factorial : aux_sym_7579 p) * pderiv 0 h ^ m * F
  | 0, F => by simp
  | m + 1, F => by
    have key : pderiv 0 (h ^ (m + 1) * F) =
        h ^ m * (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h * F + h * pderiv 0 F) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      ring
    rw [Function.iterate_succ_apply, key]
    have ih := derivation_mvpoly_lem_4 h m (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h * F + h * pderiv 0 F)
    have e : (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h * F + h * pderiv 0 F)) -
        ((m + 1).factorial : aux_sym_7579 p) * pderiv 0 h ^ (m + 1) * F =
        ((⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[m]
          (h ^ m * (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h * F + h * pderiv 0 F)) -
          (m.factorial : aux_sym_7579 p) * pderiv 0 h ^ m * (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h * F + h * pderiv 0 F)) +
        h * ((m.factorial : aux_sym_7579 p) * pderiv 0 h ^ m * pderiv 0 F) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    exact dvd_add ih (dvd_mul_right _ _)

private theorem mvpoly_poly_eq_lem_78 (b : ℕ) (f : aux_sym_7579 p) : mvpolyPolySumDef_10 p b (Polynomial.C f) = Polynomial.C (pderiv 0 f) := by
  rw [mvpolyPolySumDef_10, Polynomial.sum_C_index (by simp), Polynomial.derivative_C, mul_zero, sub_zero,
    Polynomial.monomial_zero_left]
private theorem derivation_mvpoly_lem_3 (b n : ℕ) (f : aux_sym_7579 p) :
    (mvpolyPolySumDef_10 p b)^[n] (Polynomial.C f) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, mvpoly_poly_eq_lem_78, ih]
private theorem aux_eq_lem_11001 (h_step_24345 : polyPrimeDef_10) (b n : ℕ) (f g : aux_sym_1448 p) :
    (mvpolyPolySumDef_10 p b)^[n] (f + g) = (mvpolyPolySumDef_10 p b)^[n] f + (mvpolyPolySumDef_10 p b)^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      (h_step_24345 p 0 b 0 f g).2.2.2, ih]
private theorem poly_eq_lem_120 (h_step_24345 : polyPrimeDef_10) (b m : ℕ) (h r : aux_sym_7579 p) (om : aux_sym_1448 p)
    (hom : mvpolyPolySumDef_10 p b om = Polynomial.C (h ^ (p - 1) * r)) (hm : m + 1 ≤ p) (f : aux_sym_1448 p)
    (hf : ∃ A B : aux_sym_1448 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) :
    ∃ A B : aux_sym_1448 p, mvpolyPolySumDef_10 p b f = Polynomial.C (h ^ m) * A + om * B := by
  obtain ⟨A, B, rfl⟩ := hf
  have hmul : ∀ f g : aux_sym_1448 p, mvpolyPolySumDef_10 p b (f * g) = mvpolyPolySumDef_10 p b f * g + f * mvpolyPolySumDef_10 p b g :=
    fun f g => (h_step_24345 p 0 b 0 f g).2.2.1
  have aux_sym_1264 : ∀ f g : aux_sym_1448 p, mvpolyPolySumDef_10 p b (f + g) = mvpolyPolySumDef_10 p b f + mvpolyPolySumDef_10 p b g :=
    fun f g => (h_step_24345 p 0 b 0 f g).2.2.2
  obtain ⟨t, ht⟩ : ∃ t, p - 1 = m + t := ⟨p - 1 - m, by omega⟩
  refine ⟨Polynomial.C (((m + 1 : ℕ) : aux_sym_7579 p) * pderiv 0 h) * A + Polynomial.C h * mvpolyPolySumDef_10 p b A +
      Polynomial.C (h ^ t * r) * B, mvpolyPolySumDef_10 p b B, ?_⟩
  rw [aux_sym_1264, hmul, hmul, mvpoly_poly_eq_lem_78, hom, ht, Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, map_mul, map_pow, map_natCast, pow_add]
  ring
private theorem poly_le_lem_169 (h_step_24345 : polyPrimeDef_10) (b : ℕ) (h r : aux_sym_7579 p) (om : aux_sym_1448 p)
    (hom : mvpolyPolySumDef_10 p b om = Polynomial.C (h ^ (p - 1) * r)) (n : ℕ) :
    ∀ (m : ℕ), m + n ≤ p → ∀ f : aux_sym_1448 p, (∃ A B : aux_sym_1448 p, f = Polynomial.C (h ^ (m + n)) * A + om * B) →
      ∃ A B : aux_sym_1448 p, (mvpolyPolySumDef_10 p b)^[n] f = Polynomial.C (h ^ m) * A + om * B := by
  induction n with
  | zero => exact fun m _ f hf => hf
  | succ n ih =>
    intro m hmn f hf
    rw [Function.iterate_succ_apply]
    refine ih m (by omega) _ (poly_eq_lem_120 h_step_24345 b (m + n) h r om hom (by omega) f ?_)
    rwa [show m + n + 1 = m + (n + 1) by omega]
private theorem eq_zero_of_poly_ring_hom_lem_2 (ε : aux_sym_1448 p →+* aux_sym_7328 p) (z : Fin 2 → aux_sym_7328 p) (h : aux_sym_7579 p) (om : aux_sym_1448 p)
    (h_step_52735 : ∀ f, ε (Polynomial.C f) = eval z f) (hh : eval z h = 0) (hom : ε om = 0) (m : ℕ) (f : aux_sym_1448 p)
    (hf : ∃ A B : aux_sym_1448 p, f = Polynomial.C (h ^ (m + 1)) * A + om * B) : ε f = 0 := by
  obtain ⟨A, B, rfl⟩ := hf
  rw [map_add, map_mul, map_mul, h_step_52735, hom, map_pow, hh]
  simp
private theorem poly_eval_eq_zero_of_ring_hom_lem_2 (h_step_24345 : polyPrimeDef_10) (b : ℕ) (ε : aux_sym_1448 p →+* aux_sym_7328 p) (z : Fin 2 → aux_sym_7328 p)
    (h_step_52735 : ∀ f, ε (Polynomial.C f) = eval z f) :
    ∀ (m : ℕ) (c : aux_sym_7579 p) (Q : aux_sym_1448 p), (∀ j < m, ε ((mvpolyPolySumDef_10 p b)^[j] Q) = 0) →
      ε ((mvpolyPolySumDef_10 p b)^[m] (Polynomial.C c * Q)) = eval z c * ε ((mvpolyPolySumDef_10 p b)^[m] Q)
  | 0, c, Q, _ => by simp [h_step_52735]
  | m + 1, c, Q, hQ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (h_step_24345 p 0 b 0 _ _).2.2.1, mvpoly_poly_eq_lem_78,
      aux_eq_lem_11001 h_step_24345, map_add,
      poly_eval_eq_zero_of_ring_hom_lem_2 h_step_24345 b ε z h_step_52735 m _ Q (fun j hj => hQ j (by omega)),
      poly_eval_eq_zero_of_ring_hom_lem_2 h_step_24345 b ε z h_step_52735 m c (mvpolyPolySumDef_10 p b Q)
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hQ (j + 1) (by omega)),
      hQ m (by omega), mul_zero, zero_add]

private theorem aeval_eq_of_mvpoly_ring_hom_lem_11 {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g : Fin 2 → A)
    (Ψ : MvPolynomial (Fin 2) ℤ) : f (aeval g Ψ) = aeval (fun i => f (g i)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem aeval_eval_eq_of_mvpoly_lem_21 {B : Type*} [CommRing B] (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ((eval x Ψ : ℤ) : B) = aeval (fun i => (x i : B)) Ψ := by
  induction Ψ using MvPolynomial.induction_on
  · simp
  · simp_all
  · simp_all
private theorem witt_coeff_of_mvpoly_lem_7 (x : Fin 2 → ℤ) (Ψ : MvPolynomial (Fin 2) ℤ) (j : ℕ) (hj : j < 2) :
    ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) ((wittMvpolyPrimeDef_39 p Ψ).coeff j) =
      ((eval x Ψ : ℤ) : WittVector p (aux_sym_7328 p)).coeff j := by
  have h1 : ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) ((wittMvpolyPrimeDef_39 p Ψ).coeff j) =
      (WittVector.map (ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) : AuxStruct4 (aux_sym_7328 p) aux_decl_560 →+* aux_sym_7328 p) (wittMvpolyPrimeDef_39 p Ψ)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  have h2 : WittVector.truncate 2
      (WittVector.map (ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) : AuxStruct4 (aux_sym_7328 p) aux_decl_560 →+* aux_sym_7328 p) (wittMvpolyPrimeDef_39 p Ψ)) =
      WittVector.truncate 2 ((eval x Ψ : ℤ) : WittVector p (aux_sym_7328 p)) := by
    rw [wittMvpolyPrimeDef_39, aeval_eq_of_mvpoly_ring_hom_lem_11, aeval_eval_eq_of_mvpoly_lem_21, aeval_eq_of_mvpoly_ring_hom_lem_11, aeval_eq_of_mvpoly_ring_hom_lem_11]
    congr 2
    funext i
    exact witt_lem_63 (K := aux_sym_7328 p) (dep := aux_decl_560) (wittDef_21 p (aux_sym_7328 p) x) i
  rw [h1, ← WittVector.coeff_truncate _ (⟨j, hj⟩ : Fin 2), h2, WittVector.coeff_truncate]

end h_step_30626

theorem aux_lem_869 (h_step_14339 : polyPrimeEvalDef_6) (h_step_23347 : mvpolyPrimeCoeffDef_3) (h_step_38021 : mvpolyPrimeCoeffDef_11) (h_step_24345 : polyPrimeDef_10) (h_step_6227 : mvpolyPolyZmodDef_3)
    (h_step_50710 : primeDef_186) : primeCoprimeDef_8 := by
  intro p _ a b E i x Q ha hb hab h_step_45953 hx hQ hip hind hnot
  have : CharP (aux_sym_7328 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_7328 p)).injective p
  have hp : p.Prime := Fact.out
  have h_step_44602 : (b : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (aux_sym_7328 p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have h_step_38497 : ((x 0 : ℤ) : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
    exact fun h => hx (h.mul_right (x 1))
  have h_step_46933 : ((x 1 : ℤ) : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (aux_sym_7328 p) p]
    exact fun h => hx (h.mul_left (x 0))
  have h_step_26440 : mvpolyDef_159 p (aux_sym_7392 a b x) =
      C (((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : aux_sym_7328 p) ^ b) * X 1 ^ a := by
    simp [mvpolyDef_159, aux_sym_7392]
  have hpd : pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) = C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ (b - 1) := by
    rw [h_step_26440, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a ≠ 0 := mul_ne_zero h_step_44602 (pow_ne_zero _ h_step_46933)
  have hX : ¬ (X 0 : aux_sym_7579 p) ∣ mvpolyDef_159 p (aux_sym_7392 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → aux_sym_7328 p)) he
    rw [h_step_26440] at h
    simp [zero_pow hb.ne', h_step_38497] at h
  obtain ⟨z, hz⟩ : ∃ z : Fin 2 → aux_sym_7328 p, z = fun j => ((x j : ℤ) : aux_sym_7328 p) := ⟨_, rfl⟩
  have h_step_30136 : mvpolyDef_159 p (aux_sym_7392 a b x) = C (z 1 ^ a) * X 0 ^ b - C (z 0 ^ b) * X 1 ^ a := by
    rw [h_step_26440, hz]
  obtain ⟨ε, hε⟩ : ∃ ε : aux_sym_1448 p →+* aux_sym_7328 p, ∀ f, aux_decl_613 p a b x f = ε f :=
    ⟨(ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) : AuxStruct4 (aux_sym_7328 p) aux_decl_560 →+* aux_sym_7328 p).comp (aux_sym_240 p a b), fun _ => rfl⟩
  have h_step_52735 : ∀ f, ε (Polynomial.C f) = eval z f := fun f => by
    rw [← hε, hz]; exact h_step_14339 p a b x f
  have h_step_20032 : eval z (mvpolyDef_159 p (aux_sym_7392 a b x)) = 0 := by
    rw [h_step_30136]; simp only [map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_step_26775 := aux_lem_15582 a b x
  have h_step_24089 : eval x (aux_sym_7392 a b x) = 0 := by
    simp only [aux_sym_7392, map_sub, map_mul, map_pow, eval_C, eval_X]; ring
  have h_step_6535 : ε (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) = 0 := by
    rw [← hε]
    show ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) (aux_sym_240 p a b (mvpolyPolyDef_21 p b (aux_sym_7392 a b x))) = 0
    rw [(h_step_23347 p a b (a * b) (aux_sym_7392 a b x) h_step_26775).1]
    simp only [map_sub, map_mul, map_pow]
    rw [witt_coeff_of_mvpoly_lem_7 x _ 1 (by norm_num), witt_coeff_of_mvpoly_lem_7 x _ 0 (by norm_num), h_step_24089]
    simp [hp.ne_zero]
  have h_step_18465 : mvpolyPolySumDef_10 p b (mvpolyPolyDef_21 p b (aux_sym_7392 a b x)) = Polynomial.C (mvpolyDef_159 p (aux_sym_7392 a b x) ^ (p - 1) *
      -(C (b : aux_sym_7328 p) * X 1 ^ p * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)))) := by
    rw [(h_step_6227 p a b 0 (aux_sym_7392 a b x)).1, ← map_neg]
    congr 1
    ring
  obtain ⟨s, w, n, c, hs, hrel, aux_sym_2075, heq⟩ := hind
  obtain ⟨g, hg⟩ := aux_sym_2075 0
  have hg' : c 0 = mvpolyDef_159 p (aux_sym_7392 a b x) ^ i * g := by simpa using hg
  have hsplit : Polynomial.C s * Q = Polynomial.C (mvpolyDef_159 p (aux_sym_7392 a b x) ^ i * g) +
      mvpolyPolyDef_21 p b (aux_sym_7392 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDef_21 p b (aux_sym_7392 a b x) ^ j := by
    rw [heq, Finset.sum_range_succ', hg', Finset.mul_sum, add_comm, pow_zero, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
  have aux_sym_2965 : eval z s ≠ 0 := by
    intro h0
    have hdvd : mvpolyDef_159 p (aux_sym_7392 a b x) ∣ s := by
      rw [h_step_30136]
      exact of_mvpoly_coprime_lem hb hab z (by rw [hz]; exact h_step_38497) (by rw [hz]; exact h_step_46933) hs h0
    have hu := (hrel hdvd dvd_rfl).map (eval z)
    rw [h_step_20032] at hu
    exact not_isUnit_zero hu
  have h_step_17180 : ∀ m < i, ε ((mvpolyPolySumDef_10 p b)^[m] (Polynomial.C s * Q)) = 0 := by
    intro m hm
    obtain ⟨A, B', hAB⟩ := poly_le_lem_169 h_step_24345 b (mvpolyDef_159 p (aux_sym_7392 a b x)) _ _ h_step_18465 m (i - m)
      (by omega) (Polynomial.C s * Q)
      ⟨Polynomial.C g, _, by rw [hsplit, show i - m + m = i by omega, map_mul]⟩
    refine eq_zero_of_poly_ring_hom_lem_2 ε z _ _ h_step_52735 h_step_20032 h_step_6535 (i - m - 1) _ ⟨A, B', ?_⟩
    rw [hAB, show i - m - 1 + 1 = i - m by omega]
  have aux_sym_8976 : ∀ m < i, ε ((mvpolyPolySumDef_10 p b)^[m] Q) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m h_step_41044 =>
      intro hm
      have h1 := poly_eval_eq_zero_of_ring_hom_lem_2 h_step_24345 b ε z h_step_52735 m s Q (fun j hj => h_step_41044 j hj (by omega))
      rw [h_step_17180 m hm] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left aux_sym_2965
  have aux_sym_1515 : ε ((mvpolyPolySumDef_10 p b)^[i] (Polynomial.C s * Q)) =
      eval z ((i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * g) := by
    rw [hsplit, aux_eq_lem_11001 h_step_24345, map_add, derivation_mvpoly_lem_3, h_step_52735]
    have hB0 : ε ((mvpolyPolySumDef_10 p b)^[i] (mvpolyPolyDef_21 p b (aux_sym_7392 a b x) *
        ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDef_21 p b (aux_sym_7392 a b x) ^ j)) = 0 := by
      obtain ⟨A, B', hAB⟩ := poly_le_lem_169 h_step_24345 b (mvpolyDef_159 p (aux_sym_7392 a b x)) _ _ h_step_18465 i
        (p - i - 1 + 1) (by omega)
        (mvpolyPolyDef_21 p b (aux_sym_7392 a b x) * ∑ j ∈ Finset.range n, Polynomial.C (c (j + 1)) * mvpolyPolyDef_21 p b (aux_sym_7392 a b x) ^ j)
        ⟨0, _, by rw [mul_zero, zero_add]⟩
      exact eq_zero_of_poly_ring_hom_lem_2 ε z _ _ h_step_52735 h_step_20032 h_step_6535 _ _ ⟨A, B', hAB⟩
    rw [hB0, add_zero]
    obtain ⟨t, ht⟩ := derivation_mvpoly_lem_4 (mvpolyDef_159 p (aux_sym_7392 a b x)) i g
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_step_20032, zero_mul, zero_add]
  have htop := poly_eval_eq_zero_of_ring_hom_lem_2 h_step_24345 b ε z h_step_52735 i s Q aux_sym_8976
  rw [hε]
  intro h0
  rw [h0, mul_zero, aux_sym_1515] at htop
  obtain ⟨u, hu⟩ : ∃ u : aux_sym_7579 p, u = pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ p := ⟨_, rfl⟩
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : aux_sym_7579 p, v = C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p (aux_sym_7392 a b x) := ⟨_, rfl⟩
  have h_step_40581 : mvpolyPolyDef_21 p b (aux_sym_7392 a b x) = Polynomial.C u * Polynomial.X + Polynomial.C v := by
    rw [hu, aux_sym_6589]; rfl
  have hu0 : u ≠ 0 := by
    rw [hu, hpd]
    exact pow_ne_zero _ (mul_ne_zero (fun h0 => hc (C_eq_zero.1 h0)) (pow_ne_zero _ (X_ne_zero _)))
  have huw : u.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p • ((b - 1) • aux_sym_5167.AuxNs191.wt a b 0)) := by
    rw [hu, hpd]
    exact (of_mvpoly_lem_427
      ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 0).pow (b - 1)) _).pow p
  have hvw : v.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (p • ((b - 1) • aux_sym_5167.AuxNs191.wt a b 0) + p * (a + b)) := by
    rw [aux_sym_6589]
    refine of_mvpoly_lem_162 ((of_mvpoly_lem_427
      ((isWeightedHomogeneous_X (aux_sym_7328 p) (aux_sym_5167.AuxNs191.wt a b) 1).pow p) _).mul
      (of_mvpoly_ring_hom_lem_24 _ (of_mvpoly_lem_334 p h_step_26775))) ?_
    exact aux_eq_lem_2767 p a b hb
  obtain ⟨N, hN⟩ : ∃ N, N = (Polynomial.C s * Q).natDegree := ⟨_, rfl⟩
  have aux_sym_4200 := poly_finset_mem_lem_2 u v hu0 (Polynomial.C s * Q) n c (by rw [heq, h_step_40581])
  rw [← hN] at aux_sym_4200
  have hG : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
      mvpolyDef_159 p (aux_sym_7392 a b x) ^ i * (u ^ N * g) := by
    have e1 : s * ∑ k ∈ Finset.range (N + 1), Q.coeff k * (-v) ^ k * u ^ (N - k) =
        ∑ k ∈ Finset.range (N + 1), (Polynomial.C s * Q).coeff k * (-v) ^ k * u ^ (N - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
    rw [e1, ← aux_sym_4200, hg']
    ring
  have h_step_4985 := hs.mul (finset_coeff_mem_lem_2 (N := N) hQ huw hvw)
  rw [hG] at h_step_4985
  obtain ⟨e', h_step_9403⟩ := derivation_mvpoly_exists_lem i h_step_4985
  obtain ⟨t, ht⟩ := derivation_mvpoly_lem_4 (mvpolyDef_159 p (aux_sym_7392 a b x)) i (u ^ N * g)
  have h_step_9177 : eval z ((⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[i]
      (mvpolyDef_159 p (aux_sym_7392 a b x) ^ i * (u ^ N * g))) = 0 := by
    rw [eq_add_of_sub_eq ht, map_add, map_mul, h_step_20032, zero_mul, zero_add,
      show (i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * (u ^ N * g) =
        (i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * g * u ^ N by ring,
      map_mul, htop, zero_mul]
  have hF : mvpolyDef_159 p (aux_sym_7392 a b x) ∣ (⇑(pderiv 0 : Derivation (aux_sym_7328 p) (aux_sym_7579 p) (aux_sym_7579 p)))^[i]
      (mvpolyDef_159 p (aux_sym_7392 a b x) ^ i * (u ^ N * g)) := by
    rw [h_step_30136]
    rw [h_step_30136] at h_step_9177 h_step_9403
    exact of_mvpoly_coprime_lem hb hab z (by rw [hz]; exact h_step_38497) (by rw [hz]; exact h_step_46933) h_step_9403 h_step_9177
  have h_step_7688 : mvpolyDef_159 p (aux_sym_7392 a b x) ∣ (i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * (u ^ N * g) := by
    have := dvd_sub hF ⟨t, ht⟩
    rwa [sub_sub_cancel] at this
  have h_step_19888 : (i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * (u ^ N * g) =
      X 0 ^ ((b - 1) * (i + p * N)) *
        (C ((i.factorial : aux_sym_7328 p) * ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) ^ (i + p * N)) * g) := by
    obtain ⟨k, hk⟩ : ∃ k, k = i + p * N := ⟨_, rfl⟩
    have e1 : pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * u ^ N =
        (C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ (b - 1)) ^ k := by
      rw [hu, hpd, ← pow_mul, ← pow_add, hk]
    have e2 : (C ((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) * X 0 ^ (b - 1) : aux_sym_7579 p) ^ k =
        C (((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k) := by
      rw [mul_pow, ← map_pow, ← pow_mul]
    rw [← hk, map_mul, map_natCast]
    calc (i.factorial : aux_sym_7579 p) * pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * (u ^ N * g)
        = (i.factorial : aux_sym_7579 p) * (pderiv 0 (mvpolyDef_159 p (aux_sym_7392 a b x)) ^ i * u ^ N) * g := by ring
      _ = (i.factorial : aux_sym_7579 p) * (C (((b : aux_sym_7328 p) * ((x 1 : ℤ) : aux_sym_7328 p) ^ a) ^ k) * X 0 ^ ((b - 1) * k)) * g := by
        rw [e1, e2]
      _ = _ := by ring
  rw [h_step_19888] at h_step_7688
  have hfac : (i.factorial : aux_sym_7328 p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (aux_sym_7328 p) p, hp.dvd_factorial]
    omega
  have h_step_44652 : mvpolyDef_159 p (aux_sym_7392 a b x) ∣ g := by
    have h1 := mvpoly_prime_lem hX _ h_step_7688
    exact (IsUnit.dvd_mul_left ((Ne.isUnit (mul_ne_zero hfac (pow_ne_zero _ hc))).map C)).1 h1
  apply hnot
  refine ⟨s, w, n, c, hs, hrel, fun j => ?_, heq⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [Nat.mul_zero, Nat.sub_zero, pow_succ, hg']
    exact mul_dvd_mul_left _ h_step_44652
  · have hpj : p ≤ p * j := Nat.le_mul_of_pos_right p hj
    rw [show i + 1 - p * j = 0 by omega, pow_zero]
    exact one_dvd _

end aux_sym_5167.AuxNs191.aux_sym_9507
