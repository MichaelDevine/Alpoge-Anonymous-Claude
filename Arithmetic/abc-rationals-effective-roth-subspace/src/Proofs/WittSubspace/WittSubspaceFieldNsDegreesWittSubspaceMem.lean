import Proofs.ArtinGalois.WittSubspaceFieldNsWittMatrix28
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ} {K : Type} [Field K] {ω : σ → ℝ}

private theorem witt_subspace_mem_lem_354 (l : σ) {b : ℝ} (hb : ω l ≤ b) :
    IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (X l) ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω b := by
  have e : IsPolynomialRingsExistsPred102 p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : ConvexMeasureNs106 fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [IsPolynomialRingsExistsPred102, aeval_X, ← X_pow_eq_monomial]
    simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
    first
      | (rw [dif_pos (Nat.succ_pos m)]; first | rfl | simp)
      | rfl
      | simp
  rw [e]
  refine supp_iff_lem_50.2 fun x hx => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
  refine le_trans (le_of_eq ?_) hb
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (WittSubspaceNs372.polynomial_rings_eq_lem_1690 (p := p) (ω := ω) _ _).trans ?_
  show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l
  rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
  field_simp

private theorem witt_subspace_mem_of_prime_lem_20 : (1 : CoreArithmeticNs16 K fun _ : σ => m + 1) ∈ IsSubmoduleAbsLePred p
    (fun _ : σ => m + 1) K ω 0 := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [deg_ne_lem]

private theorem artin_galois_mem_lem_1154 {Q : CoreArithmeticNs16 K fun _ : σ => m + 1} {a : ℝ}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω a)
    (n : ℕ) : Q ^ n ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact witt_subspace_mem_of_prime_lem_20
  | succ n ih =>
    rw [pow_succ]
    have h := witt_subspace_mem_lem_190 ih hQ
    have e : (n : ℝ) * a + a = ((n + 1 : ℕ) : ℝ) * a := by push_cast; ring
    rwa [e] at h

private theorem sum_prod_mem_lem_222 {ι : Type} (s : Finset ι) (f : ι → CoreArithmeticNs16 K fun _ : σ => m + 1)
    (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (a i)) :
    ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p (fun _ : σ => m + 1) K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact witt_subspace_mem_of_prime_lem_20
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact witt_subspace_mem_lem_190 (h i (Finset.mem_insert_self i s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end degrees

private theorem prod_mem_of_prime_sum_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m d : ℕ} {ι : Type}
    (ω : ι × Fin d → ℝ) (u v : ι) (T κ : ℕ) {b : ℝ}
    (hb : ∑ i : Fin d, ((T : ℝ) * ω (u, i) + κ * ω (v, i)) ≤ b) :
    IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => m + 1) K (∏ i : Fin d, X (u, i) ^ T * X (v, i) ^ κ) ∈
      IsSubmoduleAbsLePred p (fun _ : ι × Fin d => m + 1) K ω b := by
  rw [map_prod]
  have h := sum_prod_mem_lem_222 (p := p) (K := K) (m := m) (ω := ω) Finset.univ
    (fun i : Fin d => IsPolynomialRingsExistsPred102 p (fun _ : ι × Fin d => m + 1) K (X (u, i) ^ T * X (v, i) ^ κ))
    (fun i => (T : ℝ) * ω (u, i) + κ * ω (v, i)) fun i _ => by
      rw [map_mul, map_pow, map_pow]
      exact witt_subspace_mem_lem_190 (artin_galois_mem_lem_1154 (witt_subspace_mem_lem_354 _ le_rfl) T)
          (artin_galois_mem_lem_1154 (witt_subspace_mem_lem_354 _ le_rfl) κ)
  exact supp_iff_lem_50.2 fun x hx => (supp_iff_lem_50.1 h x hx).trans hb

section matrix_linear_le_lem_2140
variable (N q d t u : ℕ)

theorem witt_subspace_le_of_abs_lem_8 : ∀ j, IsAbsPropPred36 d (coreArithmeticDef_2502 N q d t) (absDef_54 N q d t u) j = absDef_60 N q d t u j
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by
    rw [IsAbsPropPred36, absDef_60, witt_subspace_le_of_abs_lem_8 (j + 1)]
    rfl

theorem witt_subspace_le_lem_1200 : 1 ≤ polynomialRingsDef_92 N q d t u := by
  unfold polynomialRingsDef_92
  exact Nat.one_le_pow _ _ (by omega)

private theorem witt_subspace_le_lem_1320 (hd : 1 ≤ d) :
    N * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t ∧ d * N ≤ kappa11 N q d t ∧ 1 ≤ kappa9 N q t + kappa8 N q := by
  have hs : 1 ≤ kappa8 N q := by unfold kappa8; omega
  refine ⟨?_, ?_, by omega⟩
  swap
  · have a2 : d * N ≤ d * N ^ 2 := Nat.mul_le_mul_left d (Nat.le_self_pow (by norm_num) N)
    have a3 : d * N ^ 2 * 1 ≤ d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) :=
        Nat.mul_le_mul_left _ (by omega)
    have e : d * N ^ 2 * (2 * (kappa9 N q t + kappa8 N q)) =
        2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    unfold kappa11
    omega
  unfold kappa11
  have h1 : N ≤ 2 * d * N ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  have := Nat.mul_le_mul_right (kappa9 N q t + kappa8 N q) h1
  omega

theorem witt_subspace_le_lem_944 (hd : 1 ≤ d) (c : Fin d → Fin N → ℝ) (h' : ℝ)
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) (hh : 0 ≤ h') (x : MatrixLinearNs966 N q d) :
    0 ≤ absSumDef_10 N q d t c h' x := by
  obtain ⟨hA, h_sum_le_hyp_20, hls⟩ := witt_subspace_le_lem_1320 N q d t hd
  have hA' : (N : ℝ) * (kappa9 N q t + kappa8 N q) ≤ kappa11 N q d t := by exact_mod_cast hA
  have h_step_hyp_22484 : (d : ℝ) * N ≤ kappa11 N q d t := by exact_mod_cast h_sum_le_hyp_20
  have h_le_hyp_1380 : (1 : ℝ) ≤ kappa9 N q t + kappa8 N q := by exact_mod_cast hls
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have val_fld_4070 : (0 : ℝ) ≤ N := by positivity
  have he : (0 : ℝ) ≤ 1 / (2 * coreArithmeticDef_430 N q d t) := by positivity
  have hl : (0 : ℝ) ≤ kappa9 N q t := by positivity
  have hs : (0 : ℝ) ≤ kappa8 N q := by positivity
  rcases x with _ | _ | ⟨ρ, i, b⟩ | ρ | _ | _ | _ | k
  · simp only [absSumDef_10]; norm_num
  · simp only [absSumDef_10]; positivity
  · simp only [absSumDef_10]
    have h1 := (hc ρ i).1
    have h2 : (2 * d * N : ℝ) ≤ 2 * kappa11 N q d t := by nlinarith
    linarith
  · simp only [absSumDef_10]
    have hsum : ∑ i, c ρ i ≤ N := by
      calc ∑ i, c ρ i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hc ρ i).2
        _ = N := by simp
    have h1 : (kappa9 N q t : ℝ) * ∑ i, c ρ i ≤ kappa9 N q t * N := mul_le_mul_of_nonneg_left hsum hl
    nlinarith
  · simp only [absSumDef_10]; positivity
  · simp only [absSumDef_10]; positivity
  · simp only [absSumDef_10]; positivity
  · fin_cases k <;> simp [absSumDef_10] <;> positivity

end matrix_linear_le_lem_2140

theorem witt_subspace_eq_of_witt_matrix_lem_6 (hR : IsWittMatrixPrimeLePred2) (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) (R : Type)
    [CommRing R]
    (σ : Fin d → (R →+* WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (val_fld_3768 : Fin d → Fin q)
    (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N) (i : Fin d) :
    IsPolynomialRingsExistsPred102 p (fun _ : MatrixLinearNs966 N q d × Fin d => coreArithmeticDef_1244 N q t + 1) (MatrixLinearNs370.AlgClosureLoc6 p)
            (X (MatrixLinearNs966.coreArithmeticDef_32, i) * X (MatrixLinearNs966.a, i) + X (MatrixLinearNs966.absDef_12, i) * X (MatrixLinearNs966.mvpoly_poly_eq_lem_10, i) - C (M₀ : MatrixLinearNs370.AlgClosureLoc6 p)) ∈
      submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) (coreArithmeticDef_1244 N q t + 1) (polynomialRingsDef_92 N q d t u)
        (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) := by
  have h := hR N q d t u p R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) i
      (witt_subspace_le_lem_1200 N q d t u)
  have hx : mvpolyPolyMatrixDef_64 N q d t R B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (.inr (.inr (.inr (.inr 3)))) =
      X MatrixLinearNs966.coreArithmeticDef_32 * X MatrixLinearNs966.a + X MatrixLinearNs966.absDef_12 * X MatrixLinearNs966.mvpoly_poly_eq_lem_10 - C (M₀ : R) := rfl
  rw [hx] at h
  simpa only [map_sub, map_add, map_mul, rename_X, map_X, rename_C, map_C, RingHom.coe_comp,
      Function.comp_apply,
    map_intCast] using h

theorem witt_subspace_eq_lem_2568 : IsArtinGaloisEqPred722 := by
  intro hS hC h_step_hyp_52294 hR N q d t u hN hd p _ hp R _ σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ h_step_hyp_38906 hj hM h_step_hyp_8892 diff_det_eq_of_matrix_lem_6 c h' hc hh
  obtain ⟨h, δ, h_step_hyp_2276, hF⟩ := hS N q d t u hN hd p hp R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ h_step_hyp_38906 hj hM h_step_hyp_8892 diff_det_eq_of_matrix_lem_6 c
      h' hc hh
  obtain ⟨h_le_hyp_916, hk⟩ := h_step_hyp_52294 N q d t u hN hd
  have hwa : absSumDef_10 N q d t c h' MatrixLinearNs966.a = (1 + 1 / (4 * d)) * h' := rfl
  have hwc : absSumDef_10 N q d t c h' MatrixLinearNs966.mvpoly_poly_eq_lem_10 = (1 + 1 / (4 * d)) * h' := rfl
  have h_step_hyp_16480 : absSumDef_10 N q d t c h' MatrixLinearNs966.IsSuppAbsLePred =
      (2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t := rfl
  have h_step_hyp_20044 : absSumDef_10 N q d t c h' MatrixLinearNs966.g = N := rfl
  obtain ⟨ex, hex⟩ := hC p (MatrixLinearNs966 N q d) (MatrixLinearStruct120 N q d) d (coreArithmeticDef_1244 N q t) (polynomialRingsDef_92 N q d t u)
    (artinGaloisDef_836 N q d t u) (coreArithmeticDef_2502 N q d t) (d * (coreArithmeticDef_2268 N q d t + coreArithmeticDef_2502 N q d t))
    (wittMatrixDef_28 p N q d t σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ (coreArithmeticDef_1244 N q t + 1)) absDef_234 (absSumDef_10 N q d t c h')
        (IsAbsLePred74 N q d t u h')
    (absDef_64 N q d t u) (absDef_54 N q d t u) MatrixLinearNs966.a MatrixLinearNs966.mvpoly_poly_eq_lem_10 MatrixLinearNs966.coreArithmeticDef_32 MatrixLinearNs966.absDef_12 M₀ (primeDef_78 p N q d t)
    (d * (coreArithmeticDef_2268 N q d t * ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) +
      coreArithmeticDef_2502 N q d t * N)) h δ hd (by simp [MatrixLinearNs966.a, MatrixLinearNs966.mvpoly_poly_eq_lem_10, MatrixLinearNs966.mvpoly_poly_eq_lem]) h_step_hyp_8892
    (witt_subspace_le_lem_944 N q d t hd c h' hc hh)
    (fun j hj1 _ => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine ⟨rfl, rfl, ?_⟩
      rw [hwa, hwc, max_self, witt_subspace_le_of_abs_lem_8]
      exact le_rfl)
    (by rw [witt_subspace_le_of_abs_lem_8]; exact h_le_hyp_916) hk
    (fun i => witt_subspace_eq_of_witt_matrix_lem_6 hR p N q d t u R σ B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ i) h_step_hyp_2276
    (prod_mem_of_prime_sum_lem _ _ _ _ _ (by
      simp only [Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      push_cast
      exact le_rfl))
    (prod_mem_of_prime_sum_lem _ _ _ _ _ (by
      simp only [h_step_hyp_16480, h_step_hyp_20044, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_rfl))
    hF
  refine ⟨ex, ?_⟩
  rw [Finset.prod_mul_distrib, map_mul]
  exact hex

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
