module
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open Matrix Complex Arithmetic2.AbelianHeights Arithmetic2.PolynomialRingsNs260

variable {g : ℕ}

abbrev CombinatoricsGraphStruct28 (g M : ℕ) : Type :=
  CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M

abbrev CombinatoricsGraphStruct12 (g : ℕ) : Type := Fin 2 × (Fin g → Fin 2) × (Fin g → Fin 2)

private theorem combinatorics_graph_eq_lem_1586 {M : ℕ} (hM : 0 < M) (m : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * m / M) = exp (2 * Real.pi * I / M) ^ n := by
  have hk : (((m % M).toNat : ℕ) : ℤ) = m % M := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hm : ((m : ℤ) : ℂ) = (((m % M).toNat : ℕ) : ℂ) + M * ((m / M : ℤ) : ℂ) := by
    have h := Int.emod_add_mul_ediv m M
    rw [← hk] at h
    exact_mod_cast h.symm
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * I * m / M =
      ((m % M).toNat : ℂ) * (2 * Real.pi * I / M) + ((m / M : ℤ) : ℂ) * (2 * Real.pi * I) := by
    rw [hm]
    field_simp
  refine ⟨(m % M).toNat, ?_⟩
  rw [h, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def matrixDef_534 : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, 0; 0, 0, 1, 1; 0, 1, 0, 1; 0, 1, 1, 0]

private theorem sum_ne_zero_lem_16 (k m : Fin 4) : matrixDef_762 k m = 1 / 2 - (matrixDef_534 k m : ℝ) := by
  fin_cases k <;> fin_cases m <;> norm_num [matrixDef_762, matrixDef_534]

private theorem sum_eq_lem_1436 {K : Type*} [Field K] [CharZero K] (k : Fin 4) (t : Fin 4 → Fin 4 → K)
    (ht : ∀ k m, t k m = 1 / 2 - (matrixDef_534 k m : K)) {M H : K} (hH : H ≠ 0) (hM : M = 2 * H)
    (x : Fin 4 → K) (s e : K) (hs : ∑ m, x m = s + s) :
    ∑ m, t k m * (x m / M) + e / 2 = (s - ∑ m, (matrixDef_534 k m : K) * x m + e * H) / M := by
  subst hM
  simp only [ht, Fin.sum_univ_four] at hs ⊢
  field_simp
  linear_combination hs

private theorem matrix_exists_of_sum_lem_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (a b : Fin 4 → Fin g → ℤ)
    (ha : ∀ j, Even (∑ i, a i j)) (hb : ∀ j, Even (∑ i, b i j)) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CoreArithmeticNs3768 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ (α β : Fin g → Fin 2) (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
        (z : Fin 4 → Fin g → ℂ),
        (2 : ℂ) ^ g * sumDef_108 (fun i j => (a i j : ℝ) / M) β *
            matrixDef_304 S τ (sumDef_470 (fun i j => (a i j : ℝ) / M) α)
              (sumDef_56 (fun i j => z i j + (b i j : ℂ) / M) β) =
          l α β * ∏ k, matrixDef_900 (S k) M τ (fun j => ∑ i, (matrixDef_762 k i : ℂ) * z i j) (q α β k) := by
  obtain ⟨H, hH⟩ := h2
  have h_ne_zero_hyp_280 : H ≠ 0 := by
    rintro rfl
    omega
  have ha' : ∀ j, ∃ r, ∑ i, a i j = r + r := ha
  have hb' : ∀ j, ∃ r, ∑ i, b i j = r + r := hb
  choose polynomialRingsDef_692 hsa using ha'
  choose artin_galois_le_lem_2234 finrank_le_lem_260 using hb'
  obtain ⟨a', ha'⟩ : ∃ a' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ α k j,
      a' α k j = polynomialRingsDef_692 j - ∑ m, matrixDef_534 k m * a m j + ((α j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : (Fin g → Fin 2) → Fin 4 → Fin g → ℤ, ∀ β k j,
      b' β k j = artin_galois_le_lem_2234 j - ∑ m, matrixDef_534 k m * b m j + ((β j : ℕ) : ℤ) * H := ⟨_, fun _ _ _ => rfl⟩
  have h_step_hyp_26672 : ∀ (α β : Fin g → Fin 2) (k : Fin 4), ∃ (c : CoreArithmeticNs3768 g M) (n : ℕ),
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ),
        matrixSumMatrixDef_30 s τ (fun j => (a' α k j : ℝ) / M) (fun j => w j + (b' β k j : ℂ) / M) =
          exp (2 * Real.pi * I / M) ^ n * matrixDef_900 s M τ w c := fun α β k => by
    obtain ⟨c, n, -, h⟩ := matrix_exists_lem_310 hM (a' α k) (b' β k)
    exact ⟨c, n, h⟩
  choose q n hq using h_step_hyp_26672
  have hMr : (M : ℝ) = 2 * H := by exact_mod_cast hH
  have h_ne_zero_hyp_806 : (M : ℂ) = 2 * H := by exact_mod_cast hH
  have h_ne_zero_hyp_174 : (H : ℝ) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_280
  have h_ne_zero_hyp_124 : (H : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_280
  have hshift : ∀ α, sumDef_470 (fun i j => (a i j : ℝ) / M) α = fun k j => (a' α k j : ℝ) / M := by
    intro α
    funext k j
    have h := sum_eq_lem_1436 k matrixDef_762 sum_ne_zero_lem_16 h_ne_zero_hyp_174 hMr (fun m => (a m j : ℝ)) (polynomialRingsDef_692 j)
      ((α j : ℕ) : ℝ) (by exact_mod_cast hsa j)
    simp only [sumDef_470]
    rw [h, ha']
    push_cast
    ring
  have h_step_hyp_24144 : ∀ (z : Fin 4 → Fin g → ℂ) β, sumDef_56 (fun i j => z i j + (b i j : ℂ) / M) β =
      fun k j => (∑ i, (matrixDef_762 k i : ℂ) * z i j) + (b' β k j : ℂ) / M := by
    intro z β
    funext k j
    have ht : ∀ k m, (matrixDef_762 k m : ℂ) = 1 / 2 - (matrixDef_534 k m : ℂ) := fun k m => by
      rw [sum_ne_zero_lem_16]
      push_cast
      ring
    have h := sum_eq_lem_1436 k (fun k m => (matrixDef_762 k m : ℂ)) ht h_ne_zero_hyp_124 h_ne_zero_hyp_806 (fun m => (b m j : ℂ)) (artin_galois_le_lem_2234 j)
      ((β j : ℕ) : ℂ) (by exact_mod_cast finrank_le_lem_260 j)
    simp only [sumDef_56, mul_add, Finset.sum_add_distrib]
    rw [add_assoc, h, hb']
    push_cast
    ring
  refine ⟨q, fun α β => exp (-(2 * Real.pi * I * ∑ j, ((β j : ℕ) : ℂ) * (((a 0 j : ℝ) / M : ℝ) : ℂ))) *
    ∏ k, exp (2 * Real.pi * I / M) ^ n α β k, fun α β => ?_, fun α β S τ z => ?_⟩
  · obtain ⟨m, hm⟩ := combinatorics_graph_eq_lem_1586 hM (-∑ j, ((β j : ℕ) : ℤ) * a 0 j)
    refine ⟨m + ∑ k, n α β k, ?_⟩
    dsimp only
    rw [pow_add, ← hm, Finset.prod_pow_eq_pow_sum]
    congr 2
    push_cast
    simp only [mul_div_assoc', ← Finset.sum_div]
    ring
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ k, matrixSumMatrixDef_30 (S k) τ (fun j => (a' α k j : ℝ) / M)
      (fun j => (∑ i, (matrixDef_762 k i : ℂ) * z i j) + (b' β k j : ℂ) / M) =
      (∏ k, exp (2 * Real.pi * I / M) ^ n α β k) *
        ∏ k, matrixDef_900 (S k) M τ (fun j => ∑ i, (matrixDef_762 k i : ℂ) * z i j) (q α β k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => hq α β k _ _ _
  rw [hshift, h_step_hyp_24144]
  simp only [matrixDef_304, sumDef_108]
  rw [mvpoly_poly_tot_deg_le_lem_206, mul_inv_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  ring

private theorem sum_prod_eq_of_matrix_lem_20 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (e : Fin 4 → CoreArithmeticNs3768 g M)
    (he : ∀ j, Even (∑ i, ((e i).1 j : ℕ)) ∧ Even (∑ i, ((e i).2 j : ℕ))) :
    ∃ (q : (Fin g → Fin 2) → (Fin g → Fin 2) → Fin 4 → CoreArithmeticNs3768 g M)
      (l : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ), (∀ α β, ∃ m : ℕ, l α β = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z w : Fin 4 → Fin g → ℂ,
        (∀ k, w k = fun j => ∑ i, (matrixDef_762 k i : ℂ) * z i j) →
        (2 : ℂ) ^ g * ∏ i, matrixDef_900 0 M τ (z i) (e i) =
            ∑ α, ∑ β, l α β * ∏ k, matrixDef_900 0 M τ (w k) (q α β k) ∧
        ∀ (i : Fin 4) (j : Fin g),
          (2 : ℂ) ^ g * ∏ m, matrixDef_900 ((Pi.single i {j} : Fin 4 → Multiset (Fin g)) m) M τ (z m) (e m) =
            ∑ α, ∑ β, l α β * ∑ k, (matrixDef_762 i k : ℂ) *
              ∏ m, matrixDef_900 ((Pi.single k {j} : Fin 4 → Multiset (Fin g)) m) M τ (w m) (q α β m) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ f : Fin 4 → ℕ, Even (∑ i, f i) → Even (∑ i, (f i : ℤ)) := fun f h => by
    have h' := (Int.even_coe_nat _).2 h
    push_cast at h'
    exact h'
  obtain ⟨q, l, hl, h⟩ := matrix_exists_of_sum_lem_2 hM h2 (fun i j => ((e i).1 j : ℕ)) (fun i j => ((e i).2 j : ℕ))
    (fun j => matrix_linear_eq_of_mvpoly_poly_lem_12 _ (he j).1) (fun j => matrix_linear_eq_of_mvpoly_poly_lem_12 _ (he j).2)
  have hP : ∀ (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin 4 → Fin g → ℂ),
      ∏ i, matrixDef_900 (S i) M τ (z i) (e i) = matrixDef_304 S τ (fun i j => ((((e i).1 j : ℕ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((((e i).2 j : ℕ) : ℤ) : ℂ) / M) := fun S τ z => by
    simp only [matrixDef_304, matrixDef_900, Int.cast_natCast]
  refine ⟨q, l, hl, fun τ hτ z w hw => ⟨?_, fun i j => ?_⟩⟩
  · rw [show ∏ i, matrixDef_900 0 M τ (z i) (e i) = matrixDef_304 0 τ _ _ from hP 0 τ z, combinatorics_graph_prop_of_matrix_sum_lem_8 hτ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [hw]
    linear_combination h α β 0 τ z
  · rw [hP, sum_prop_of_matrix_lem_16 hτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hw]
    linear_combination (matrixDef_762 i k : ℂ) * h α β (Pi.single k {j}) τ z

theorem matrix_card_exists_lem_6 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) :
    ∃ (c' : CoreArithmeticNs3768 g M) (n : ℕ), ∀ (S : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
      (z : Fin g → ℂ),
        matrixDef_900 S M τ (-z) c = (-1) ^ S.card * exp (2 * Real.pi * I / M) ^ n * matrixDef_900 S M τ z c' := by
  obtain ⟨c', n, -, h⟩ := matrix_exists_lem_310 hM (fun j => -((c.1 j : ℕ) : ℤ))
    (fun j => -((c.2 j : ℕ) : ℤ))
  refine ⟨c', n, fun S τ z => ?_⟩
  rw [mul_assoc, ← h, ← card_eq_of_matrix_lem_22]
  unfold matrixDef_900
  congr 1 <;> funext j <;> simp <;> ring

private theorem matrix_sum_eq_lem_6 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CoreArithmeticNs3768 g M}
    (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ (q : CombinatoricsGraphStruct12 g → CombinatoricsGraphStruct28 g M) (n : CombinatoricsGraphStruct12 g → ℕ), ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (z : Fin g → ℂ) (j : Fin g),
        (2 : ℂ) ^ g * matrixDef_900 0 M τ 0 c * matrixDef_900 0 M τ 0 d *
            (matrixDef_900 0 M τ z b * matrixDef_900 {j} M τ z a - matrixDef_900 0 M τ z a * matrixDef_900 {j} M τ z b) =
          ∑ p, exp (2 * Real.pi * I / M) ^ n p * matrixDef_900 0 M τ z (q p).1 * matrixDef_900 0 M τ z (q p).2.1 *
            matrixDef_900 0 M τ 0 (q p).2.2.1 * matrixDef_900 {j} M τ 0 (q p).2.2.2 := by
  obtain ⟨q, l, hl, hR⟩ := sum_prod_eq_of_matrix_lem_20 hM h2 ![a, b, c, d] fun j => by
    simpa [Fin.sum_univ_four] using h j
  choose n hn using hl
  refine ⟨fun p => if p.1 = 0 then (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 3, q p.2.1 p.2.2 2)
    else (q p.2.1 p.2.2 0, q p.2.1 p.2.2 1, q p.2.1 p.2.2 2, q p.2.1 p.2.2 3), fun p => n p.2.1 p.2.2,
    fun τ hτ z j => ?_⟩
  have hw : ∀ k, (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) k =
      fun i => ∑ m, (matrixDef_762 k m : ℂ) * (![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m i := by
    intro k
    fin_cases k <;> funext i <;> simp [matrixDef_762, Fin.sum_univ_four] <;> ring
  have h1 := (hR τ hτ ![z, z, 0, 0] ![z, z, 0, 0] hw).2
  obtain ⟨F, hF⟩ : ∃ F : CombinatoricsGraphStruct28 g M → ℂ,
      ∀ x, F x = matrixDef_900 0 M τ z x.1 * matrixDef_900 0 M τ z x.2.1 * matrixDef_900 0 M τ 0 x.2.2.1 *
        matrixDef_900 {j} M τ 0 x.2.2.2 := ⟨_, fun _ => rfl⟩
  calc _ = (2 : ℂ) ^ g * ∏ m, matrixDef_900 ((Pi.single 0 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) -
        (2 : ℂ) ^ g * ∏ m, matrixDef_900 ((Pi.single 1 {j} : Fin 4 → Multiset (Fin g)) m) M τ
          ((![z, z, 0, 0] : Fin 4 → Fin g → ℂ) m) (![a, b, c, d] m) := by
        simp [Fin.prod_univ_four, Pi.single_apply]
        ring
    _ = ∑ α, ∑ β, (l α β * F (q α β 0, q α β 1, q α β 3, q α β 2) +
          l α β * F (q α β 0, q α β 1, q α β 2, q α β 3)) := by
        rw [h1 0 j, h1 1 j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp [Fin.sum_univ_four, Fin.prod_univ_four, Pi.single_apply, matrixDef_762, hF]
        ring
    _ = _ := by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [hF, hn]
        simp
        ring

private theorem matrix_linear_eq_lem_13468 (F : combinatoricsGraphDef_64 g) :
    injDef_124 g F = algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_602 g F) := rfl

private theorem matrix_linear_eq_lem_4520 (M : ℕ) (j : Fin g) (a : CoreArithmeticNs3768 g M) :
    coreArithmeticDef_2636 j (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_348 M a)) =
      algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g) (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 a) := by
  rw [matrix_linear_eq_zero_lem_1430, combinatoricsGraphDef_348, Derivation.leibniz,
    combinatorics_graph_eq_zero_lem_430, combinatorics_graph_eq_lem_4576, smul_zero, add_zero, smul_eq_mul, Multiset.cons_zero]

private theorem matrix_linear_eq_lem_4836 {f f' : combinatoricsGraphDef_514 g} (h : ∀ x, MatrixLinearNs2920.value_2 x f = MatrixLinearNs2920.value_2 x f') :
    f = f' := Subtype.ext (funext h)

private theorem matrix_linear_eq_lem_8680 (x : absDef_116 g) (s : Multiset (Fin g)) (M : ℕ) (r : ℂ)
    (c : CoreArithmeticNs3768 g M) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_94 s M r c) =
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) (r • fun j => x.1 (.inr (some j))) c := rfl

private theorem matrix_linear_eq_lem_12470 (x : absDef_116 g) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_156 g) = x.1 (.inr none) := rfl

private theorem matrix_linear_eq_lem_684 (x : absDef_116 g) :
    MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g)) = x.1 (.inl none) := rfl

private theorem matrix_linear_eq_lem_2168 (x : absDef_116 g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CoreArithmeticNs3768 g M) : MatrixLinearNs2920.value_2 x (combinatoricsGraphDef_602 g (combinatoricsGraphDef_456 s M c)) =
      matrixDef_900 s M (matrixDef_182 fun t => x.1 (.inl t)) 0 c := rfl

theorem combinatorics_graph_prop_of_matrix_sum_lem_4 {ι : Type} [Fintype ι] {M : ℕ} {a b c d : CoreArithmeticNs3768 g M} (q : ι → CombinatoricsGraphStruct28 g M) (l : ι → ℂ)
    (hl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ (z : Fin g → ℂ) (j : Fin g),
      (2 : ℂ) ^ g * matrixDef_900 0 M τ 0 c * matrixDef_900 0 M τ 0 d *
          (matrixDef_900 0 M τ z b * matrixDef_900 {j} M τ z a - matrixDef_900 0 M τ z a * matrixDef_900 {j} M τ z b) =
        ∑ x : ι, l x * matrixDef_900 0 M τ z (q x).1 * matrixDef_900 0 M τ z (q x).2.1 *
          matrixDef_900 0 M τ 0 (q x).2.2.1 * matrixDef_900 {j} M τ 0 (q x).2.2.2) (j : Fin g) :
    (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
        (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M a) -
          coreArithmeticDef_2682 M a * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M b)) =
      ∑ x : ι, algebraMap ℂ (CoreArithmeticStruct348 g) (l x) * coreArithmeticDef_2682 M (q x).1 * coreArithmeticDef_2682 M (q x).2.1 *
        injDef_124 g (matrixSumMatrixDef_10 M (q x).2.2.1) * coreArithmeticDef_194 M (q x).2.2.2 j := by
  have hA :
      (2 : combinatoricsGraphDef_514 g) ^ g * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M c) * combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M d) *
          (combinatoricsGraphDef_348 M b * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 a) -
            combinatoricsGraphDef_348 M a * (combinatoricsGraphDef_156 g * combinatoricsGraphDef_94 {j} M 1 b)) =
        ∑ x : ι, algebraMap ℂ (combinatoricsGraphDef_514 g) (l x) * combinatoricsGraphDef_348 M (q x).1 * combinatoricsGraphDef_348 M (q x).2.1 *
          combinatoricsGraphDef_602 g (matrixSumMatrixDef_10 M (q x).2.2.1) * combinatoricsGraphDef_602 g (combinatoricsGraphDef_670 g * combinatoricsGraphDef_456 {j} M (q x).2.2.2) := by
    refine matrix_linear_eq_lem_4836 fun x => ?_
    have h := congrArg (fun t => x.1 (.inr none) ^ 2 * x.1 (.inl none) ^ 2 * t)
      (hl _ x.2 (fun j => x.1 (.inr (some j))) j)
    simp only [Finset.mul_sum] at h
    simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat, AlgHom.commutes, Algebra.algebraMap_self_apply,
      combinatoricsGraphDef_348, matrixSumMatrixDef_10, matrix_linear_eq_lem_8680, matrix_linear_eq_lem_12470, matrix_linear_eq_lem_684,
      matrix_linear_eq_lem_2168, one_smul]
    convert h using 1
    · ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  have h := congrArg (algebraMap (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)) hA
  simp only [map_mul, map_sub, map_sum, map_pow, map_ofNat,
    ← IsScalarTower.algebraMap_apply ℂ (combinatoricsGraphDef_514 g) (CoreArithmeticStruct348 g)] at h
  simp only [coreArithmeticDef_2682, matrix_linear_eq_lem_4520, coreArithmeticDef_194, matrix_linear_eq_lem_13468, map_mul]
  linear_combination h

theorem sum_eq_lem_608 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {a b c d : CoreArithmeticNs3768 g M}
    (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ (q : CombinatoricsGraphStruct12 g → CombinatoricsGraphStruct28 g M) (n : CombinatoricsGraphStruct12 g → ℕ), ∀ j : Fin g,
      (2 : CoreArithmeticStruct348 g) ^ g * injDef_124 g (matrixSumMatrixDef_10 M c) * injDef_124 g (matrixSumMatrixDef_10 M d) *
          (coreArithmeticDef_2682 M b * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M a) -
            coreArithmeticDef_2682 M a * coreArithmeticDef_2636 j (coreArithmeticDef_2682 M b)) =
        ∑ p, algebraMap ℂ (CoreArithmeticStruct348 g) (exp (2 * Real.pi * I / M) ^ n p) * coreArithmeticDef_2682 M (q p).1 *
          coreArithmeticDef_2682 M (q p).2.1 * injDef_124 g (matrixSumMatrixDef_10 M (q p).2.2.1) * coreArithmeticDef_194 M (q p).2.2.2 j := by
  obtain ⟨q, n, hrel⟩ := matrix_sum_eq_lem_6 hM h2 h
  exact ⟨q, n, combinatorics_graph_prop_of_matrix_sum_lem_4 q _ hrel⟩

theorem matrix_det_eq_lem_86 {M : ℕ} (c : ℕ) (E : Fin g → CoreArithmeticNs3768 g M) :
    coreArithmeticDef_1162 g c * (Matrix.of fun i j => coreArithmeticDef_194 M (E i) j).det = c * injDef_124 g (matrixDetDef_70 M E) := by
  symm
  have hm : (Matrix.of fun i j => coreArithmeticDef_194 M (E i) j) =
      (injDef_124 g).mapMatrix (combinatoricsGraphDef_670 g • Matrix.of fun i j => combinatoricsGraphDef_456 {j} M (E i)) := by
    ext i j
    rfl
  rw [coreArithmeticDef_1162, matrixDetDef_70, hm, ← AlgHom.map_det, det_smul, Fintype.card_fin, mul_assoc, ← map_mul]
  congr 2
  ring

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
