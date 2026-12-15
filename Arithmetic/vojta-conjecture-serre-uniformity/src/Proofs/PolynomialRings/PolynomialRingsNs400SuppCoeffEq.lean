import Proofs.PolynomialRings.PolynomialRingsNs400SuppCoeffSum
import Proofs.ArtinGalois.PlaneModelMvpolyPolySupp

noncomputable section
namespace Arithmetic2.IntegralPoints.PolynomialRingsNs400
open NumberField Polynomial PlaneModel

variable {K : Type} [Field K] [NumberField K]

theorem supp_coeff_eq_zero_lem_2 (r : 𝓞 K) : IsMvpolyPolySuppLePred4 (C (C r)) = house (r : K) := by
  rw [supp_coeff_sum_mem_lem_2]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem polynomial_rings_le_lem_374 : IsMvpolyPolySuppLePred4 (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [IsMvpolyPolySuppLePred4, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem sum_le_lem_250 : IsMvpolyPolySuppLePred4 (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [supp_coeff_sum_mem_lem_2]
  simp [house]

theorem sum_le_of_mvpoly_poly_lem_44 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    IsMvpolyPolySuppLePred4 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred4 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsMvpolyPolySuppLePred4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans (by linarith)

theorem polynomial_rings_le_lem_1916 {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : IsMvpolyPolySuppLePred4 P ≤ B) (n : ℕ) :
    IsMvpolyPolySuppLePred4 (P ^ n) ≤ B ^ n :=
  (polynomial_rings_le_of_mvpoly_poly_lem_54 P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem artin_galois_eq_lem_10410 (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem card_supp_le_of_mvpoly_poly_lem_40 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ mvpolyPolyDef_182 ∈ G.support, mvpolyPolyDef_182 0 ≤ δ ∧ mvpolyPolyDef_182 1 ≤ δ := by
    intro mvpolyPolyDef_182 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun mvpolyPolyDef_182 ↦ (mvpolyPolyDef_182 0, mvpolyPolyDef_182 1)) ?_ ?_
        · intro mvpolyPolyDef_182 hmo
          have := hle mvpolyPolyDef_182 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem exp_le_of_mvpoly_poly_lem_6 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (h_le_hyp_2556 : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (val_fld_2826 : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((suppCoeffSumDef_4 G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      IsMvpolyPolySuppLePred4 (wittSubspaceDef_454 G₀ N ((suppCoeffSumDef_4 G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with h_step_hyp_8568
  set a : 𝓞 K := (suppCoeffSumDef_4 G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans h_le_hyp_2556
  have hD1 : 1 ≤ D := by rw [h_step_hyp_8568]; linarith
  have h_le_hyp_5028 : (κ : ℝ) ≤ D := by
    rw [h_step_hyp_8568]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans h_le_hyp_2556
    linarith
  have h_norm_le_hyp_60 : (δ : ℝ) ≤ D := by rw [h_step_hyp_8568]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [h_step_hyp_8568]; exact_mod_cast card_supp_le_of_mvpoly_poly_lem_40 G₀ (hG.trans h_le_hyp_2556)
  have h_step_hyp_15138 : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have h_le_hyp_2940 : 1 ≤ E * D ^ (δ + 2) := by nlinarith [h_step_hyp_15138 (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have val_fld_2436 : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have h_step_hyp_40508 : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, suppCoeffSumDef_4, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_lt_hyp_1910 : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have h_abs_hyp_36 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := witt_subspace_le_of_mvpoly_poly_lem_20 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using artin_galois_eq_lem_10410 (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_5028 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum h_abs_hyp_36
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨h_lt_hyp_1910.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, IsMvpolyPolySuppLePred4 (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [supp_coeff_eq_zero_lem_2]; exact hE d
  have hA : IsMvpolyPolySuppLePred4 (C (C a)) ≤ E * D ^ (δ + 2) := by rw [supp_coeff_eq_zero_lem_2]; exact h_lt_hyp_1910
  have hκs : IsMvpolyPolySuppLePred4 (C (C (κ : 𝓞 K))) ≤ D := by rw [supp_coeff_eq_zero_lem_2, artin_galois_eq_lem_10410]; exact h_le_hyp_5028
  have h_step_hyp_54052 : ∀ r : 𝓞 K, IsMvpolyPolySuppLePred4 (C (C r * X)) ≤ IsMvpolyPolySuppLePred4 (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
    nlinarith [sum_le_lem_250 (K := K), mvpoly_poly_supp_le_lem_44 (C (C r))]
  have h_step_hyp_32406 : IsMvpolyPolySuppLePred4 (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
    nlinarith [polynomial_rings_le_lem_374 (K := K), mvpoly_poly_supp_le_lem_44 (C (C (κ : 𝓞 K)))]
  have matrixLinearDef_1242 : IsMvpolyPolySuppLePred4 (matrix_linear_prop_of_mvpoly_poly_lem_16 a κ) ≤ B := by
    rw [matrix_linear_prop_of_mvpoly_poly_lem_16]
    refine (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
    have h1 := (h_step_hyp_54052 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, IsMvpolyPolySuppLePred4 ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using polynomial_rings_le_lem_1916 le_rfl polynomial_rings_le_lem_374 n
  have htail : ∀ p, IsMvpolyPolySuppLePred4 (computable_eq_lem_18 a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (polynomial_rings_le_lem_1916 hB1 matrixLinearDef_1242 i)
                    (polynomial_rings_le_lem_1916 hB1 (h_step_hyp_32406.trans h_step_hyp_40508) _) (mvpoly_poly_supp_le_lem_44 _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_abs_hyp_36 : ∀ d ∈ G₀.support, IsMvpolyPolySuppLePred4 (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := witt_subspace_le_of_mvpoly_poly_lem_20 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (mvpoly_poly_supp_le_lem_44 _)).trans ?_
      rw [mul_one]
      refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _) (mvpoly_poly_supp_le_lem_44 _)).trans ?_
      have h1 := polynomial_rings_le_lem_1916 hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := polynomial_rings_le_lem_1916 hB1 matrixLinearDef_1242 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc IsMvpolyPolySuppLePred4 (C (C (G₀.coeff d))) * IsMvpolyPolySuppLePred4 (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            IsMvpolyPolySuppLePred4 (matrix_linear_prop_of_mvpoly_poly_lem_16 a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (mvpoly_poly_supp_le_lem_44 _) (by linarith)) h2 (mvpoly_poly_supp_le_lem_44 _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (mvpoly_poly_supp_le_lem_44 _)).trans ?_
      rw [mul_one]
      refine (polynomial_rings_le_of_mvpoly_poly_lem_82 _ _).trans ?_
      have core_arithmetic_exists_lem_828 : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc IsMvpolyPolySuppLePred4 (C (C (G₀.coeff d) * X)) * IsMvpolyPolySuppLePred4 (computable_eq_lem_18 a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((h_step_hyp_54052 _).trans (hc d)) ((htail _).trans ?_) (mvpoly_poly_supp_le_lem_44 _) (by linarith)
            exact mul_le_mul core_arithmetic_exists_lem_828 (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : IsMvpolyPolySuppLePred4 (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (sum_le_of_mvpoly_poly_lem_44 _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum h_abs_hyp_36
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_norm_le_hyp_60 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [h_le_hyp_2940]
      _ = B ^ (2 * δ + 1) := by ring
  rw [wittSubspaceDef_454]
  refine (polynomial_rings_le_of_mvpoly_poly_lem_38 _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right val_fld_2436 (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end Arithmetic2.IntegralPoints.PolynomialRingsNs400
