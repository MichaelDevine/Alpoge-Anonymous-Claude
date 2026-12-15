import Mathlib
import Proofs.MatrixLinear.HProd94
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.H.MatrixLinearNs182

open Metric Finset

noncomputable section

variable {n : ℕ}

abbrev MvpolyPolyStruct214 (S₀ : Finset (Fin n)) (E : ℕ) : Type := S₀ → Fin (E + 1)

def WittSubspaceNs70 (S₀ : Finset (Fin n)) (E : ℕ) : ℕ := Fintype.card (MvpolyPolyStruct214 S₀ E)

def diffOnDiffProdDef (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (WittSubspaceNs70 S₀ E)) (q : ℂ) : ℂ :=
  ∏ s : S₀, P.φ s q ^ (((Fintype.equivFin (MvpolyPolyStruct214 S₀ E)).symm k s : ℕ))

theorem diff_on_diff_prop_lem (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (WittSubspaceNs70 S₀ E)) :
    DifferentiableOn ℂ (diffOnDiffProdDef P S₀ E k) (ball 0 1) := by
  unfold diffOnDiffProdDef
  exact DifferentiableOn.fun_finsetProd (fun s _ => (P.diff s).pow _)

theorem prod_eq_lem_356 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun q => ∏ s : S₀, P.φ s q ^ d s) =
      diffOnDiffProdDef P S₀ E (Fintype.equivFin (MvpolyPolyStruct214 S₀ E) (fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩)) := by
  funext q
  simp [diffOnDiffProdDef]

theorem mvpoly_poly_sum_eq_lem_30 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (WittSubspaceNs70 S₀ E) → ℂ, ∀ q, MvPolynomial.eval (fun s : S₀ => P.φ s q) Q =
      ∑ k, w k * diffOnDiffProdDef P S₀ E k q := by
  have hmem : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) ∈
      Submodule.span ℂ (Set.range (diffOnDiffProdDef P S₀ E)) := by
    have h : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun q => ∏ s : S₀, P.φ s q ^ d s) := by
      funext q
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [prod_eq_lem_356 P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun q => ?_⟩
  have h := congrFun hc q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

def polynomial_rings_eq_lem_4016 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (integrable_deriv_eq_of_cont_lem : Fin (n * E + 1) × Fin (WittSubspaceNs70 S₀ E))
    (u : ℂ) : ℂ :=
  u ^ (integrable_deriv_eq_of_cont_lem.1 : ℕ) * diffOnDiffProdDef P S₀ E integrable_deriv_eq_of_cont_lem.2 (complexAnalyticDef_42 u)

theorem matrix_linear_eq_lem_6920 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun u => ∏ s : S₀, P.β u s ^ d s) ∈ Submodule.span ℂ (Set.range (polynomial_rings_eq_lem_4016 P S₀ E)) := by
  classical
  have h : (fun u => ∏ s : S₀, P.β u s ^ d s) =
      ∑ p ∈ Fintype.piFinset (fun s : S₀ => Finset.range (d s + 1)),
        (∏ s : S₀, ((P.e s : ℂ) ^ (p s) * ((d s).choose (p s) : ℂ))) •
          (fun u => u ^ (∑ s, p s) * ∏ s : S₀, P.φ s (complexAnalyticDef_42 u) ^ (d s - p s)) := by
    funext u
    simp only [ArtinGaloisNs1844.β, add_pow, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    ring
  rw [h]
  refine Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  have hp' : ∀ s, p s ≤ d s := fun s => by
    have := Fintype.mem_piFinset.1 hp s
    simp only [Finset.mem_range] at this
    omega
  have hsum : ∑ s, p s ≤ n * E := by
    calc ∑ s, p s ≤ ∑ _s : S₀, E := Finset.sum_le_sum (fun s _ => (hp' s).trans (hd s))
      _ = S₀.card * E := by simp
      _ ≤ n * E := by
        apply Nat.mul_le_mul_right
        simpa using S₀.card_le_univ
  refine ⟨(⟨∑ s, p s, Nat.lt_succ_of_le hsum⟩,
    Fintype.equivFin (MvpolyPolyStruct214 S₀ E) (fun s => ⟨d s - p s, by have := hd s; omega⟩)), ?_⟩
  funext u
  simp [polynomial_rings_eq_lem_4016, diffOnDiffProdDef]

theorem mvpoly_poly_eq_lem_1414 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (n * E + 1) → Fin (WittSubspaceNs70 S₀ E) → ℂ, ∀ u,
      MvPolynomial.eval (fun s : S₀ => P.β u s) Q = PolynomialRingsNs360.A.sumDef_542 (diffOnDiffProdDef P S₀ E) w u := by
  have hmem : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) ∈
      Submodule.span ℂ (Set.range (polynomial_rings_eq_lem_4016 P S₀ E)) := by
    have h : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun u => ∏ s : S₀, P.β u s ^ d s) := by
      funext u
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (matrix_linear_eq_lem_6920 P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨fun i k => c (i, k), fun u => ?_⟩
  have h := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [polynomial_rings_eq_lem_4016, PolynomialRingsNs360.A.sumDef_542, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem mvpoly_poly_exists_lem_144 (P : ArtinGaloisNs1844 n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (Q : MvPolynomial S₀ ℂ)
    (hQ : Q ≠ 0) : ∃ u ∈ MatrixLinearNs4, MvPolynomial.eval (fun s : S₀ => P.β u s) Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (hI Q h)

theorem matrix_linear_lt_lem_274 {u : ℂ} (hu : u ∈ MatrixLinearNs4) : complexAnalyticDef_42 u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, exp_norm_eq_lem_42]
  have : 0 < u.im := hu
  have h : -2 * Real.pi * u.im < 0 := by nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 h
    _ = 1 := Real.exp_zero

theorem matrix_linear_le_lem_64 {u : ℂ} (hu : u ∈ R) : complexAnalyticDef_42 u ∈ closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff, exp_norm_eq_lem_42]
  have h1 : 1 ≤ u.im := hu.2.2
  have h2 : Real.exp (-2 * Real.pi * u.im) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := Real.add_one_le_exp (2 * Real.pi)
  have h4 : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.pi_gt_three
  have core_arithmetic_eq_lem_23628 := Real.exp_pos (-(2 * Real.pi))
  nlinarith

theorem supp_coeff_eq_zero_of_mvpoly_poly_lem (P : ArtinGaloisNs1844 n) (k : Fin n) (h : ∃ w : ℂ, ∀ u ∈ MatrixLinearNs4, P.β u k = w) : P.e k = 0 := by
  obtain ⟨w, hw⟩ := h
  by_contra coeff_ne_zero_of_val_lem
  have he : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 coeff_ne_zero_of_val_lem
  have hB : 0 ≤ P.B := (norm_nonneg _).trans (P.bound k 0 (by simp))
  set t : ℝ := ‖w‖ + P.B + 1 with ht
  have h_lt_hyp_462 : 0 < t := by positivity
  have hu : ((t : ℂ) * Complex.I) ∈ MatrixLinearNs4 := by
    show 0 < ((t : ℂ) * Complex.I).im
    simpa using h_lt_hyp_462
  have hb := P.bound k _ (matrix_linear_lt_lem_274 hu)
  have hw' := hw _ hu
  simp only [ArtinGaloisNs1844.β] at hw'
  have h1 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ = (P.e k : ℝ) * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos h_lt_hyp_462, mul_one]
  have h2 : (P.e k : ℂ) * ((t : ℂ) * Complex.I) = w - P.φ k (complexAnalyticDef_42 ((t : ℂ) * Complex.I)) := by
    rw [← hw']; ring
  have h3 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ ≤ ‖w‖ + P.B := by
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
  rw [h1] at h3
  nlinarith

theorem card_le_lem_820 (A : Finset ℂ) (hA : (A : Set ℂ) ⊆ R) (hs : ∀ u ∈ A, ∀ v ∈ A, complexAnalyticDef_42 u = complexAnalyticDef_42 v) :
    A.card ≤ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨u0, hu0⟩
  · simp [h]
  have hsub : A ⊆ {u0 - 1, u0, u0 + 1} := by
    intro v core_arithmetic_eq_lem_15176
    have he := hs v core_arithmetic_eq_lem_15176 u0 hu0
    unfold complexAnalyticDef_42 at he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (v - u0 - m) = 0 := by linear_combination hm
    have h3 : v = u0 + m := by
      have := (mul_eq_zero.1 h2).resolve_left hI
      linear_combination this
    have core_arithmetic_eq_of_has_deriv_lem_2 : v.re = u0.re + m := by rw [h3]; simp
    have hv' := hA core_arithmetic_eq_lem_15176
    have hu' := hA hu0
    simp only [R, Set.mem_ofPred_eq] at hv' hu'
    have hm1 : (m : ℝ) ≤ 1 := by linarith
    have matrix_linear_eq_zero_lem_508 : (-1 : ℝ) ≤ m := by linarith
    have h_le_hyp_4530 : m ≤ 1 := by exact_mod_cast hm1
    have h_eq_hyp_7292 : -1 ≤ m := by exact_mod_cast matrix_linear_eq_zero_lem_508
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp [h3] <;> ring_nf <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem matrix_linear_mem_lem_942 (ideal_zmod_eventually_lem : Fin 8) (d : ℕ) :
    ∀ β ∈ IsMatrixLinearEqZeroPred6 {ideal_zmod_eventually_lem} d, ∀ β' ∈ IsMatrixLinearEqZeroPred6 {ideal_zmod_eventually_lem} d, β = β' := by
  have key : ∀ γ ∈ IsMatrixLinearEqZeroPred6 {ideal_zmod_eventually_lem} d, γ = Pi.single ideal_zmod_eventually_lem d := by
    intro γ hγ
    simp only [IsMatrixLinearEqZeroPred6, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_singleton] at hγ
    funext j
    by_cases hj : j = ideal_zmod_eventually_lem
    · subst hj
      rw [← hγ.1, Finset.sum_eq_single j (fun b _ hb => hγ.2 b hb) (by simp)]
      simp
    · rw [hγ.2 j hj]
      simp [hj]
  intro β hβ β' hβ'
  rw [key β hβ, key β' hβ']

theorem log_le_lem_30 (T a : ℝ) (hT : 1 ≤ T) (ha : 0 < a) : Real.log T ^ 2 ≤ (2 / a) ^ 2 * T ^ a := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ T) (by linarith : 0 < a / 2)
  have h0 := Real.log_nonneg hT
  have h1 : Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (T ^ (a / 2)) ^ 2 = T ^ a := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
    ring_nf
  calc Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := h1
    _ = (2 / a) ^ 2 * (T ^ (a / 2)) ^ 2 := by field_simp
    _ = (2 / a) ^ 2 * T ^ a := by rw [h2]

open scoped Classical in
theorem card_le_lem_964 (MatrixLinearNs1282 : Finset ℂ) (m : ℕ) (W : Fin m → Set ℂ) (hcov : ∀ u ∈ MatrixLinearNs1282, ∃ j, u ∈ W j)
    (B : ℝ) (hB : ∀ j, ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) ≤ B) : (MatrixLinearNs1282.card : ℝ) ≤ m * B := by
  have hsub : MatrixLinearNs1282 ⊆ Finset.univ.biUnion (fun j => MatrixLinearNs1282.filter (fun u => u ∈ W j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨j, hu, hj⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (MatrixLinearNs1282.card : ℝ) ≤ ∑ j, ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) := by exact_mod_cast h1
  calc (MatrixLinearNs1282.card : ℝ) ≤ ∑ j, ((MatrixLinearNs1282.filter (fun u => u ∈ W j)).card : ℝ) := h2
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum (fun j _ => hB j)
    _ = m * B := by simp

theorem ncard_le_of_card_lem_4 (A : Set ℂ) (B : ℝ) (h : ∀ MatrixLinearNs1282 : Finset ℂ, (MatrixLinearNs1282 : Set ℂ) ⊆ A → (MatrixLinearNs1282.card : ℝ) ≤ B) :
    A.Finite ∧ (A.ncard : ℝ) ≤ B := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := h t ht
    rw [hc] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  refine ⟨hfin, ?_⟩
  have h1 := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card A hfin]

def IsZmodLePred10 (P : ArtinGaloisNs1844 n) {S₀ : Finset (Fin n)} {witt_subspace_eq_lem_2366 : ℕ} (d : ℕ)
    (Q : CardStruct152 witt_subspace_eq_lem_2366 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) :
    (J' : CardStruct152 witt_subspace_eq_lem_2366) → ℂ → MatrixLinearStruct356 J'.1 d → ℂ :=
  fun J' u α => MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α.1)

end

end PolynomialRingsNs360.H.MatrixLinearNs182
