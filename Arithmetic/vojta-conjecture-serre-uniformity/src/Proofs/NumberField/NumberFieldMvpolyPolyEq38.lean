import Proofs.MvPolynomial.MvpolyPolyRingHom67
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly41

noncomputable section
namespace aux_sym_5167.AuxNs4750.AuxNs1290
open NumberField Polynomial AuxNs5932

variable {K : Type} [Field K] [NumberField K]

theorem aux_sym_8925 (r : 𝓞 K) : coeffSumDef_2 (C (C r)) = house (r : K) := by
  rw [coeff_sum_eq_lem_5]
  by_cases h : r = 0
  · subst h
    simp [house]
  · rw [support_C h, Finset.sum_singleton, coeff_C_zero]

theorem aux_le_lem_2030 : coeffSumDef_2 (X : (𝓞 K)[X][X]) ≤ 1 := by
  have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
  rw [coeffSumDef_2, support_X, Finset.sum_singleton, coeff_X_one, ← C_1, support_C one_ne_zero, Finset.sum_singleton,
    coeff_C_zero]
  simp [h1]

theorem aux_le_lem_1664 : coeffSumDef_2 (C X : (𝓞 K)[X][X]) ≤ 1 := by
  rw [coeff_sum_eq_lem_5]
  simp [house]

theorem aux_sym_7141 {ι : Type*} (s : Finset ι) (F : ι → (𝓞 K)[X][X]) :
    coeffSumDef_2 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffSumDef_2 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSumDef_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (aux_le_lem_2549 _ _).trans (by linarith)

theorem aux_le_lem_10491 {P : (𝓞 K)[X][X]} {B : ℝ} (hB : 1 ≤ B) (h : coeffSumDef_2 P ≤ B) (n : ℕ) :
    coeffSumDef_2 (P ^ n) ≤ B ^ n :=
  (aux_le_lem_3822 P n).trans (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hB h) n)

theorem aux_eq_lem_16394 (n : ℕ) : house (((n : 𝓞 K) : K)) = n := by
  simpa using house_intCast (K := K) (n : ℤ)

theorem card_le_of_mvpoly_lem_14 {R : Type*} [CommSemiring R] (G : MvPolynomial (Fin 2) R) {δ : ℕ}
    (hδ : G.totalDegree ≤ δ) : G.support.card ≤ (δ + 1) ^ 2 := by
  have hle : ∀ aux_sym_1403 ∈ G.support, aux_sym_1403 0 ≤ δ ∧ aux_sym_1403 1 ≤ δ := by
    intro aux_sym_1403 hmo
    have h := (MvPolynomial.le_totalDegree hmo).trans hδ
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    omega
  calc G.support.card ≤ (Finset.range (δ + 1) ×ˢ Finset.range (δ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun aux_sym_1403 ↦ (aux_sym_1403 0, aux_sym_1403 1)) ?_ ?_
        · intro aux_sym_1403 hmo
          have := hle aux_sym_1403 hmo
          simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
          omega
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          ext i
          fin_cases i
          exacts [hab.1, hab.2]
    _ = (δ + 1) ^ 2 := by simp [sq]

theorem le_of_mvpoly_coeff_lem_11 (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ N κ : ℕ} (hN : 1 ≤ N) (h_step_9379 : N ≤ δ)
    (hG : G₀.totalDegree ≤ N) (hκ : κ ≤ N) {E : ℝ} (aux_sym_4735 : 1 ≤ E) (hE : ∀ d, house ((G₀.coeff d : 𝓞 K) : K) ≤ E) :
    house (((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K) : 𝓞 K) : K) ≤ 2 * E * ((δ : ℝ) + 1) ^ (δ + 2) ∧
      coeffSumDef_2 (aux_sym_4519 G₀ N ((mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K)) κ) ≤ (2 * E * ((δ : ℝ) + 1) ^ (δ + 2)) ^ (2 * δ + 2) := by
  set D : ℝ := (δ : ℝ) + 1 with h_step_7547
  set a : 𝓞 K := (mvpolyPolyCoeffDef_13 G₀ N).eval (κ : 𝓞 K) with ha
  set B : ℝ := 2 * E * D ^ (δ + 2) with hB
  have hδ1 : (1 : ℝ) ≤ δ := by exact_mod_cast hN.trans h_step_9379
  have hD1 : 1 ≤ D := by rw [h_step_7547]; linarith
  have h_step_18082 : (κ : ℝ) ≤ D := by
    rw [h_step_7547]
    have : (κ : ℝ) ≤ δ := by exact_mod_cast hκ.trans h_step_9379
    linarith
  have h_step_17996 : (δ : ℝ) ≤ D := by rw [h_step_7547]; linarith
  have hS : (G₀.support.card : ℝ) ≤ D ^ 2 := by
    rw [h_step_7547]; exact_mod_cast card_le_of_mvpoly_lem_14 G₀ (hG.trans h_step_9379)
  have h_step_13365 : ∀ n, 1 ≤ D ^ n := fun n ↦ one_le_pow₀ hD1
  have h_step_10826 : 1 ≤ E * D ^ (δ + 2) := by nlinarith [h_step_13365 (δ + 2)]
  have hB1 : 1 ≤ B := by rw [hB]; nlinarith
  have aux_sym_4104 : 2 ≤ B := by rw [hB]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have h_step_35767 : D ≤ B := by
    have h := pow_le_pow_right₀ hD1 (show 1 ≤ δ + 2 by omega)
    rw [pow_one] at h
    rw [hB]; nlinarith
  have haK : ((a : 𝓞 K) : K) = ∑ d ∈ G₀.support,
      (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0) := by
    rw [ha, mvpolyPolyCoeffDef_13, eval_finset_sum]
    change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have h_step_46259 : house ((a : 𝓞 K) : K) ≤ E * D ^ (δ + 2) := by
    rw [haK]
    refine (house_sum_le_sum_house _ _).trans ?_
    have h_step_12338 : ∀ d ∈ G₀.support, house (if d 0 + d 1 = N then ((G₀.coeff d : 𝓞 K) : K) * (κ : K) ^ d 0 else 0)
        ≤ E * D ^ δ := fun d hd ↦ by
      have hs := aux_le_lem_2215 hG hd
      split_ifs
      · refine (house_mul_le _ _).trans ?_
        refine mul_le_mul (hE d) ((house_pow_le _ _).trans ?_) (house_nonneg _) (by linarith)
        have hk : house (κ : K) = κ := by simpa using aux_eq_lem_16394 (K := K) κ
        rw [hk]
        calc (κ : ℝ) ^ d 0 ≤ D ^ d 0 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_18082 _
          _ ≤ D ^ δ := pow_le_pow_right₀ hD1 (by omega)
      · simp only [house, map_zero, norm_zero]
        positivity
    calc _ ≤ ∑ d ∈ G₀.support, E * D ^ δ := Finset.sum_le_sum h_step_12338
      _ = G₀.support.card * (E * D ^ δ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D ^ δ) := mul_le_mul_of_nonneg_right hS (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
      _ = E * D ^ (δ + 2) := by ring
  refine ⟨h_step_46259.trans (by rw [hB]; linarith), ?_⟩
  have hc : ∀ d, coeffSumDef_2 (C (C (G₀.coeff d))) ≤ E := fun d ↦ by rw [aux_sym_8925]; exact hE d
  have hA : coeffSumDef_2 (C (C a)) ≤ E * D ^ (δ + 2) := by rw [aux_sym_8925]; exact h_step_46259
  have hκs : coeffSumDef_2 (C (C (κ : 𝓞 K))) ≤ D := by rw [aux_sym_8925, aux_eq_lem_16394]; exact h_step_18082
  have h_step_47830 : ∀ r : 𝓞 K, coeffSumDef_2 (C (C r * X)) ≤ coeffSumDef_2 (C (C r)) := fun r ↦ by
    rw [map_mul]
    refine (aux_le_lem_5221 _ _).trans ?_
    nlinarith [aux_le_lem_1664 (K := K), aux_le_lem_2046 (C (C r))]
  have h_step_28563 : coeffSumDef_2 (C (C (κ : 𝓞 K)) * X) ≤ D := by
    refine (aux_le_lem_5221 _ _).trans ?_
    nlinarith [aux_le_lem_2030 (K := K), aux_le_lem_2046 (C (C (κ : 𝓞 K)))]
  have aux_sym_8385 : coeffSumDef_2 (aux_sym_378 a κ) ≤ B := by
    rw [aux_sym_378]
    refine (aux_le_lem_2549 _ _).trans ?_
    have h1 := (h_step_47830 a).trans hA
    have h2 : D ≤ E * D ^ (δ + 2) := by nlinarith [pow_le_pow_right₀ hD1 (by omega : 1 ≤ δ + 2), pow_one D]
    rw [hB]; linarith
  have hX1 : ∀ n, coeffSumDef_2 ((X : (𝓞 K)[X][X]) ^ n) ≤ 1 := fun n ↦ by
    simpa using aux_le_lem_10491 le_rfl aux_le_lem_2030 n
  have htail : ∀ p, coeffSumDef_2 (aux_decl_195 a κ p) ≤ p * B ^ (p - 1) := fun p ↦ by
    refine (aux_sym_7141 _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range p, B ^ (p - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [Finset.mem_range] at hi
            refine (aux_le_lem_5221 _ _).trans ?_
            calc _ ≤ B ^ i * B ^ (p - 1 - i) := mul_le_mul (aux_le_lem_10491 hB1 aux_sym_8385 i)
                    (aux_le_lem_10491 hB1 (h_step_28563.trans h_step_35767) _) (aux_le_lem_2046 _)
                    (by positivity)
              _ = B ^ (p - 1) := by rw [← pow_add]; congr 1; omega
      _ = p * B ^ (p - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h_step_12338 : ∀ d ∈ G₀.support, coeffSumDef_2 (term G₀ N a κ d) ≤ E * δ * B ^ (2 * δ) := fun d hd ↦ by
    have hs := aux_le_lem_2215 hG hd
    unfold term
    split_ifs with h
    · rw [map_mul, map_pow, map_mul, map_pow]
      refine (aux_le_lem_5221 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (aux_le_lem_2046 _)).trans ?_
      rw [mul_one]
      refine (aux_le_lem_5221 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (aux_le_lem_5221 _ _) (aux_le_lem_2046 _)).trans ?_
      have h1 := aux_le_lem_10491 hB1 (hA.trans (by rw [hB]; linarith)) (N - 1 - (d 0 + d 1))
      have h2 := aux_le_lem_10491 hB1 aux_sym_8385 (d 0)
      have h4 : 0 ≤ B ^ (2 * δ) := pow_nonneg hB0 _
      calc coeffSumDef_2 (C (C (G₀.coeff d))) * coeffSumDef_2 (C (C a) ^ (N - 1 - (d 0 + d 1))) *
            coeffSumDef_2 (aux_sym_378 a κ ^ d 0) ≤ E * B ^ (N - 1 - (d 0 + d 1)) * B ^ d 0 :=
            mul_le_mul (mul_le_mul (hc d) h1 (aux_le_lem_2046 _) (by linarith)) h2 (aux_le_lem_2046 _)
              (mul_nonneg (by linarith) (pow_nonneg hB0 _))
        _ = E * B ^ (N - 1 - (d 0 + d 1) + d 0) := by rw [pow_add]; ring
        _ ≤ E * B ^ (2 * δ) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) (by linarith)
        _ = E * 1 * B ^ (2 * δ) := by ring
        _ ≤ E * δ * B ^ (2 * δ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ1 (by linarith)) h4
    · refine (aux_le_lem_5221 _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (hX1 _) (aux_le_lem_2046 _)).trans ?_
      rw [mul_one]
      refine (aux_le_lem_5221 _ _).trans ?_
      have aux_sym_6653 : (d 0 : ℝ) ≤ δ := by exact_mod_cast (show d 0 ≤ δ by omega)
      calc coeffSumDef_2 (C (C (G₀.coeff d) * X)) * coeffSumDef_2 (aux_decl_195 a κ (d 0)) ≤ E * (δ * B ^ (2 * δ)) := by
            refine mul_le_mul ((h_step_47830 _).trans (hc d)) ((htail _).trans ?_) (aux_le_lem_2046 _) (by linarith)
            exact mul_le_mul aux_sym_6653 (pow_le_pow_right₀ hB1 (by omega)) (pow_nonneg hB0 _) (by linarith)
        _ = E * δ * B ^ (2 * δ) := by ring
  have hsum : coeffSumDef_2 (∑ d ∈ G₀.support, term G₀ N a κ d) ≤ B ^ (2 * δ + 1) := by
    refine (aux_sym_7141 _ _).trans ?_
    calc _ ≤ ∑ d ∈ G₀.support, E * δ * B ^ (2 * δ) := Finset.sum_le_sum h_step_12338
      _ = G₀.support.card * (E * δ * B ^ (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (E * D * B ^ (2 * δ)) := mul_le_mul hS (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h_step_17996 (by linarith)) (pow_nonneg hB0 _)) (mul_nonneg (mul_nonneg (by linarith)
            (by linarith)) (pow_nonneg hB0 _)) (pow_nonneg (by linarith) _)
      _ = (E * D ^ 3) * B ^ (2 * δ) := by ring
      _ ≤ B * B ^ (2 * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB0 _)
          have h3 : D ^ 3 ≤ D ^ (δ + 2) := pow_le_pow_right₀ hD1 (by omega)
          have h5 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ E)
          rw [hB]; nlinarith [h_step_10826]
      _ = B ^ (2 * δ + 1) := by ring
  rw [aux_sym_4519]
  refine (aux_le_lem_2549 _ _).trans ?_
  have h1 := hX1 N
  have h2 : 1 ≤ B ^ (2 * δ + 1) := one_le_pow₀ hB1
  calc _ ≤ B ^ (2 * δ + 1) + B ^ (2 * δ + 1) := by linarith
    _ = 2 * B ^ (2 * δ + 1) := by ring
    _ ≤ B * B ^ (2 * δ + 1) := mul_le_mul_of_nonneg_right aux_sym_4104 (pow_nonneg hB0 _)
    _ = B ^ (2 * δ + 2) := by ring

end aux_sym_5167.AuxNs4750.AuxNs1290
