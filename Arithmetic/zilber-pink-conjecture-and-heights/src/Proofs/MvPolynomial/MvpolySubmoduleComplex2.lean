import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs602

open Metric Finset

noncomputable section

variable {n : ℕ}

abbrev aux_sym_6202 (S₀ : Finset (Fin n)) (E : ℕ) : Type := S₀ → Fin (E + 1)

def aux_sym_349 (S₀ : Finset (Fin n)) (E : ℕ) : ℕ := Fintype.card (aux_sym_6202 S₀ E)

def aux_sym_10862 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (aux_sym_349 S₀ E)) (q : ℂ) : ℂ :=
  ∏ s : S₀, P.φ s q ^ (((Fintype.equivFin (aux_sym_6202 S₀ E)).symm k s : ℕ))

theorem complex_deriv_of_finset_lem (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (aux_sym_349 S₀ E)) :
    DifferentiableOn ℂ (aux_sym_10862 P S₀ E k) (ball 0 1) := by
  unfold aux_sym_10862
  exact DifferentiableOn.fun_finsetProd (fun s _ => (P.diff s).pow _)

theorem prod_of_finset_lem_5 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun q => ∏ s : S₀, P.φ s q ^ d s) =
      aux_sym_10862 P S₀ E (Fintype.equivFin (aux_sym_6202 S₀ E) (fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩)) := by
  funext q
  simp [aux_sym_10862]

theorem mvpoly_complex_exists_of_finset_lem (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (aux_sym_349 S₀ E) → ℂ, ∀ q, MvPolynomial.eval (fun s : S₀ => P.φ s q) Q =
      ∑ k, w k * aux_sym_10862 P S₀ E k q := by
  have hmem : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) ∈
      Submodule.span ℂ (Set.range (aux_sym_10862 P S₀ E)) := by
    have h : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun q => ∏ s : S₀, P.φ s q ^ d s) := by
      funext q
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [prod_of_finset_lem_5 P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun q => ?_⟩
  have h := congrFun hc q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

def aux_sym_6110 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (aux_sym_10199 : Fin (n * E + 1) × Fin (aux_sym_349 S₀ E))
    (u : ℂ) : ℂ :=
  u ^ (aux_sym_10199.1 : ℕ) * aux_sym_10862 P S₀ E aux_sym_10199.2 (aux_sym_2758 u)

theorem aux_mem_lem_1332 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun u => ∏ s : S₀, P.β u s ^ d s) ∈ Submodule.span ℂ (Set.range (aux_sym_6110 P S₀ E)) := by
  classical
  have h : (fun u => ∏ s : S₀, P.β u s ^ d s) =
      ∑ p ∈ Fintype.piFinset (fun s : S₀ => Finset.range (d s + 1)),
        (∏ s : S₀, ((P.e s : ℂ) ^ (p s) * ((d s).choose (p s) : ℂ))) •
          (fun u => u ^ (∑ s, p s) * ∏ s : S₀, P.φ s (aux_sym_2758 u) ^ (d s - p s)) := by
    funext u
    simp only [AuxStruct203.β, add_pow, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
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
    Fintype.equivFin (aux_sym_6202 S₀ E) (fun s => ⟨d s - p s, by have := hd s; omega⟩)), ?_⟩
  funext u
  simp [aux_sym_6110, aux_sym_10862]

theorem mvpoly_complex_eq_of_finset_lem (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (n * E + 1) → Fin (aux_sym_349 S₀ E) → ℂ, ∀ u,
      MvPolynomial.eval (fun s : S₀ => P.β u s) Q = aux_sym_1422.A.complexSumDef_57 (aux_sym_10862 P S₀ E) w u := by
  have hmem : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) ∈
      Submodule.span ℂ (Set.range (aux_sym_6110 P S₀ E)) := by
    have h : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun u => ∏ s : S₀, P.β u s ^ d s) := by
      funext u
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (aux_mem_lem_1332 P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨fun i k => c (i, k), fun u => ?_⟩
  have h := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [aux_sym_6110, aux_sym_1422.A.complexSumDef_57, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem mvpoly_eval_ne_zero_of_complex_lem_5 (P : AuxStruct203 n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (Q : MvPolynomial S₀ ℂ)
    (hQ : Q ≠ 0) : ∃ u ∈ AuxNs14, MvPolynomial.eval (fun s : S₀ => P.β u s) Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (hI Q h)

theorem complex_dist_mem_lem_7 {u : ℂ} (hu : u ∈ AuxNs14) : aux_sym_2758 u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_eq_lem_101]
  have : 0 < u.im := hu
  have h : -2 * Real.pi * u.im < 0 := by nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 h
    _ = 1 := Real.exp_zero

theorem complex_dist_mem_lem_3 {u : ℂ} (hu : u ∈ R) : aux_sym_2758 u ∈ closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff, norm_eq_lem_101]
  have h1 : 1 ≤ u.im := hu.2.2
  have h2 : Real.exp (-2 * Real.pi * u.im) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := Real.add_one_le_exp (2 * Real.pi)
  have h4 : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.pi_gt_three
  have aux_sym_10106 := Real.exp_pos (-(2 * Real.pi))
  nlinarith

theorem aux_sym_3256 (P : AuxStruct203 n) (k : Fin n) (h : ∃ w : ℂ, ∀ u ∈ AuxNs14, P.β u k = w) : P.e k = 0 := by
  obtain ⟨w, hw⟩ := h
  by_contra aux_sym_8036
  have he : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 aux_sym_8036
  have hB : 0 ≤ P.B := (norm_nonneg _).trans (P.bound k 0 (by simp))
  set t : ℝ := ‖w‖ + P.B + 1 with ht
  have h_step_12154 : 0 < t := by positivity
  have hu : ((t : ℂ) * Complex.I) ∈ AuxNs14 := by
    show 0 < ((t : ℂ) * Complex.I).im
    simpa using h_step_12154
  have hb := P.bound k _ (complex_dist_mem_lem_7 hu)
  have hw' := hw _ hu
  simp only [AuxStruct203.β] at hw'
  have h1 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ = (P.e k : ℝ) * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos h_step_12154, mul_one]
  have h2 : (P.e k : ℂ) * ((t : ℂ) * Complex.I) = w - P.φ k (aux_sym_2758 ((t : ℂ) * Complex.I)) := by
    rw [← hw']; ring
  have h3 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ ≤ ‖w‖ + P.B := by
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
  rw [h1] at h3
  nlinarith

theorem card_le_of_complex_finset_lem_4 (A : Finset ℂ) (hA : (A : Set ℂ) ⊆ R) (hs : ∀ u ∈ A, ∀ v ∈ A, aux_sym_2758 u = aux_sym_2758 v) :
    A.card ≤ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨u0, hu0⟩
  · simp [h]
  have hsub : A ⊆ {u0 - 1, u0, u0 + 1} := by
    intro v aux_sym_6589
    have he := hs v aux_sym_6589 u0 hu0
    unfold aux_sym_2758 at he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (v - u0 - m) = 0 := by linear_combination hm
    have h3 : v = u0 + m := by
      have := (mul_eq_zero.1 h2).resolve_left hI
      linear_combination this
    have aux_sym_8919 : v.re = u0.re + m := by rw [h3]; simp
    have hv' := hA aux_sym_6589
    have hu' := hA hu0
    simp only [R, Set.mem_ofPred_eq] at hv' hu'
    have hm1 : (m : ℝ) ≤ 1 := by linarith
    have aux_sym_3668 : (-1 : ℝ) ≤ m := by linarith
    have h_step_16459 : m ≤ 1 := by exact_mod_cast hm1
    have h_step_41796 : -1 ≤ m := by exact_mod_cast aux_sym_3668
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp [h3] <;> ring_nf <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem aux_eq_lem_5654 (aux_sym_3336 : Fin 8) (d : ℕ) :
    ∀ β ∈ finsetDef_62 {aux_sym_3336} d, ∀ β' ∈ finsetDef_62 {aux_sym_3336} d, β = β' := by
  have key : ∀ γ ∈ finsetDef_62 {aux_sym_3336} d, γ = Pi.single aux_sym_3336 d := by
    intro γ hγ
    simp only [finsetDef_62, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_singleton] at hγ
    funext j
    by_cases hj : j = aux_sym_3336
    · subst hj
      rw [← hγ.1, Finset.sum_eq_single j (fun b _ hb => hγ.2 b hb) (by simp)]
      simp
    · rw [hγ.2 j hj]
      simp [hj]
  intro β hβ β' hβ'
  rw [key β hβ, key β' hβ']

theorem aux_sym_469 (T a : ℝ) (hT : 1 ≤ T) (ha : 0 < a) : Real.log T ^ 2 ≤ (2 / a) ^ 2 * T ^ a := by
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
theorem card_le_of_finset_lem_51 (aux_sym_4990 : Finset ℂ) (m : ℕ) (W : Fin m → Set ℂ) (hcov : ∀ u ∈ aux_sym_4990, ∃ j, u ∈ W j)
    (B : ℝ) (hB : ∀ j, ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) ≤ B) : (aux_sym_4990.card : ℝ) ≤ m * B := by
  have hsub : aux_sym_4990 ⊆ Finset.univ.biUnion (fun j => aux_sym_4990.filter (fun u => u ∈ W j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨j, hu, hj⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (aux_sym_4990.card : ℝ) ≤ ∑ j, ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) := by exact_mod_cast h1
  calc (aux_sym_4990.card : ℝ) ≤ ∑ j, ((aux_sym_4990.filter (fun u => u ∈ W j)).card : ℝ) := h2
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum (fun j _ => hB j)
    _ = m * B := by simp

theorem le_of_complex_finset_lem (A : Set ℂ) (B : ℝ) (h : ∀ aux_sym_4990 : Finset ℂ, (aux_sym_4990 : Set ℂ) ⊆ A → (aux_sym_4990.card : ℝ) ≤ B) :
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

def aux_sym_5078 (P : AuxStruct203 n) {S₀ : Finset (Fin n)} {aux_sym_7331 : ℕ} (d : ℕ)
    (Q : finsetCardDef_90 aux_sym_7331 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) :
    (J' : finsetCardDef_90 aux_sym_7331) → ℂ → finsetDef_436 J'.1 d → ℂ :=
  fun J' u α => MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α.1)

end

end aux_sym_1422.H.AuxNs602
