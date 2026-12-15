module
public import Proofs.WittSubspace.MatrixLinearNs2836MatrixStruct28
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEq316
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1904CombinatoricsGraphStruct28
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open MvPolynomial Matrix Complex Arithmetic2.V.EffectiveForm

variable {g : ℕ}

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

private theorem sum_prop_lem_22 (ε n : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hn : Even (∑ i, n i)) :
    Even (∑ i, ε i * n i) := by
  have e : ∑ i, ε i * n i = ∑ i, n i - ∑ i, (1 - ε i) * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h : ∀ i, Even ((1 - ε i) * n i) := fun i => by
    rcases hε i with h | h
    · simp [h]
    · exact ⟨n i, by rw [h]; ring⟩
  have h4 : Even (∑ i, (1 - ε i) * n i) := by
    rw [Fin.sum_univ_four]
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  rw [e]
  exact hn.sub h4

private theorem sum_prop_lem_62 {M : ℕ} {a b c d : CoreArithmeticNs3768 g M} (h : IsCombinatoricsGraphMemPred6 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → CoreArithmeticNs3768 g M) i).1 j : ℕ) : ℤ)) := by
  have := (h j).1.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem sum_prop_lem_16 {M : ℕ} {a b c d : CoreArithmeticNs3768 g M} (h : IsCombinatoricsGraphMemPred6 a b c d) (j : Fin g) :
    Even (∑ i, ((((![a, b, c, d] : Fin 4 → CoreArithmeticNs3768 g M) i).2 j : ℕ) : ℤ)) := by
  have := (h j).2.natCast (α := ℤ)
  simpa [Fin.sum_univ_four] using this

private theorem card_eq_of_matrix_lem_4 {M : ℕ} (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : CoreArithmeticNs3768 g M) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (z : Fin g → ℂ) :
    matrixSumMatrixDef_30 s τ (fun j => ((ε * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun j => z j + ((ε * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      (ε : ℂ) ^ s.card * matrixDef_900 s M τ ((ε : ℂ) • z) c := by
  rcases hε with rfl | rfl
  · simp [matrixDef_900]
  · have e1 : (fun j => ((-1 * ((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) = -fun j => ((c.1 j : ℕ) : ℝ) / M := by
      funext j
      simp only [Pi.neg_apply]
      push_cast
      ring
    have e2 : (fun j => z j + ((-1 * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
        -fun j => (((-1 : ℤ) : ℂ) • z) j + ((c.2 j : ℕ) : ℂ) / M := by
      funext j
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e1, e2, card_eq_of_matrix_lem_22, matrixDef_900, Int.cast_neg, Int.cast_one]

private theorem card_prod_eq_of_matrix_lem {M : ℕ} (S : Fin 4 → Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ)
    (χ : Fin 4 → CoreArithmeticNs3768 g M) (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (z : Fin 4 → Fin g → ℂ) :
    matrixDef_304 S τ (fun i j => ((ε i * (((χ i).1 j : ℕ) : ℤ) : ℤ) : ℝ) / M)
        (fun i j => z i j + ((ε i * (((χ i).2 j : ℕ) : ℤ) : ℤ) : ℂ) / M) =
      ∏ i, (ε i : ℂ) ^ (S i).card * matrixDef_900 (S i) M τ ((ε i : ℂ) • z i) (χ i) :=
  Finset.prod_congr rfl fun i _ => card_eq_of_matrix_lem_4 (S i) τ (χ i) (ε i) (hε i) (z i)

private theorem prod_prop_of_matrix_sum_lem_2 {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) (χ : Fin 4 → CoreArithmeticNs3768 g M)
    (ε : Fin 4 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hχ₁ : ∀ t, Even (∑ i, (((χ i).1 t : ℕ) : ℤ)))
    (hχ₂ : ∀ t, Even (∑ i, (((χ i).2 t : ℕ) : ℤ))) :
    ∃ (q : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → CoreArithmeticNs3768 g M)
      (l : (Fin g → Fin 2) × (Fin g → Fin 2) → ℂ), (∀ p, ∃ m : ℕ, l p = exp (2 * Real.pi * I / M) ^ m) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin 4 → Fin g → ℂ,
        (2 : ℂ) ^ g * ∏ i, matrixDef_900 0 M τ ((ε i : ℂ) • z i) (χ i) =
            ∑ p, l p * ∏ k, matrixDef_900 0 M τ (fun t => ∑ r, (matrixDef_762 k r : ℂ) * z r t) (q p k) ∧
          ∀ (i i' : Fin 4) (j j' : Fin g),
            (2 : ℂ) ^ g * ∏ m, (ε m : ℂ) ^ ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m).card *
                matrixDef_900 ((Pi.single i {j} + Pi.single i' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  ((ε m : ℂ) • z m) (χ m) =
              ∑ p, l p * ∑ k, ∑ k', (matrixDef_762 i k : ℂ) * (matrixDef_762 i' k' : ℂ) *
                ∏ m, matrixDef_900 ((Pi.single k {j} + Pi.single k' {j'} : Fin 4 → Multiset (Fin g)) m) M τ
                  (fun t => ∑ r, (matrixDef_762 m r : ℂ) * z r t) (q p m) := by
  obtain ⟨q, l, hl, h⟩ := matrix_exists_of_sum_lem_2 hM h2 (fun i t => ε i * (((χ i).1 t : ℕ) : ℤ))
    (fun i t => ε i * (((χ i).2 t : ℕ) : ℤ)) (fun t => sum_prop_lem_22 ε _ hε (hχ₁ t))
    (fun t => sum_prop_lem_22 ε _ hε (hχ₂ t))
  refine ⟨fun p => q p.1 p.2, fun p => l p.1 p.2, fun p => hl _ _, fun τ hτ z => ⟨?_, fun i i' j j' => ?_⟩⟩
  · have e := card_prod_eq_of_matrix_lem 0 τ χ ε hε z
    simp only [Pi.zero_apply, Multiset.card_zero, pow_zero, one_mul] at e
    rw [← e, combinatorics_graph_prop_of_matrix_sum_lem_8 hτ, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, h α β 0 τ z]
    rfl
  · rw [← card_prod_eq_of_matrix_lem _ τ χ ε hε z, sum_prop_of_matrix_lem_14 hτ, Finset.mul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
    have e := h α β (Pi.single k {j} + Pi.single k' {j'}) τ z
    linear_combination (matrixDef_762 i k : ℂ) * (matrixDef_762 i' k' : ℂ) * e

private theorem sum_eq_lem_338 (Y : Fin 4 → Fin 4 → ℂ) :
    ∑ i, ∑ i', ∑ k, ∑ k', (matrixDef_762 i k : ℂ) * (matrixDef_762 i' k' : ℂ) * Y k k' = 4 * Y 0 0 := by
  simp [Fin.sum_univ_four, matrixDef_762]
  ring


private theorem combinatorics_graph_eq_lem_4260 {α : Type*} (x₀ x₁ x₂ x₃ : α) :
    ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧ ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem sum_eq_lem_282 {ι : Type*} [Fintype ι] (f : Fin 4 → Fin 4 → ι → ℂ) :
    ∑ i, ∑ i', ∑ p, f i i' p = ∑ p, ∑ i, ∑ i', f i i' p :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

private def combinatoricsGraphDef_292 (e : Fin 2 × Fin 2) : Fin 4 → ℤ := ![(-1) ^ (e.1 : ℕ), (-1) ^ (e.2 : ℕ), 1, 1]

private theorem card_sum_prod_lt_lem_4 (e : Fin 2 × Fin 2) (i : Fin 4) : combinatoricsGraphDef_292 e i = 1 ∨ combinatoricsGraphDef_292 e i = -1 := by
  fin_cases i <;> simp [combinatoricsGraphDef_292, neg_one_pow_eq_or]

private theorem card_sum_prod_eq_lem_4 (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) :
    ∑ e, ((combinatoricsGraphDef_292 e 0 * combinatoricsGraphDef_292 e 1 : ℤ) : ℂ) * ∑ i, ∑ i', ∏ m,
        ((combinatoricsGraphDef_292 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m =
      4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Fin.prod_univ_four, combinatoricsGraphDef_292,
    combinatorics_graph_eq_lem_4260, Pi.add_apply]
  simp +decide only [Pi.single_apply, add_zero, zero_add, Multiset.card_zero,
    Multiset.card_singleton, Multiset.card_add, Fin.val_zero, Fin.val_one, ↓reduceIte]
  ring

private theorem card_sum_prod_eq_lem (X : Multiset (Fin g) → Fin 4 → ℂ) (j k : Fin g) (C : ℂ) :
    ∑ e, ((combinatoricsGraphDef_292 e 0 * combinatoricsGraphDef_292 e 1 : ℤ) : ℂ) * (C * ∑ i, ∑ i', ∏ m,
        ((combinatoricsGraphDef_292 e m : ℤ) : ℂ) ^ ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m).card *
          X ((Pi.single i {j} + Pi.single i' {k} : Fin 4 → Multiset (Fin g)) m) m) =
      C * (4 * ((X {j} 0 * X {k} 1 + X {k} 0 * X {j} 1) * X 0 2 * X 0 3)) := by
  rw [← card_sum_prod_eq_lem_4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

private theorem matrix_sum_prop_lem {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    {a b c d : CoreArithmeticNs3768 g M} (h : IsCombinatoricsGraphMemPred6 a b c d) :
    ∃ (q : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) →
        CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M)
      (u : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℤ)
      (n : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2) → ℕ),
      (∀ p, u p = 1 ∨ u p = -1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * matrixDef_900 0 M τ 0 (q p).1 *
          matrixDef_900 0 M τ 0 (q p).2.1 * matrixDef_900 0 M τ 0 (q p).2.2.1 * matrixDef_900 0 M τ 0 (q p).2.2.2 = 0 ∧
        ∀ j k : Fin g, (2 : ℂ) ^ g * matrixDef_900 0 M τ 0 c * matrixDef_900 0 M τ 0 d *
            (matrixDef_900 {j} M τ 0 a * matrixDef_900 {k} M τ 0 b + matrixDef_900 {k} M τ 0 a * matrixDef_900 {j} M τ 0 b) =
          ∑ p, (u p : ℂ) * exp (2 * Real.pi * I / M) ^ n p * matrixDef_900 0 M τ 0 (q p).1 *
            matrixDef_900 0 M τ 0 (q p).2.1 * matrixDef_900 0 M τ 0 (q p).2.2.1 *
            matrixDef_900 {j, k} M τ 0 (q p).2.2.2 := by
  classical
  choose q l hl H using fun e => prod_prop_of_matrix_sum_lem_2 hM h2 ![a, b, c, d] (combinatoricsGraphDef_292 e) (card_sum_prod_lt_lem_4 e)
    (sum_prop_lem_62 h) (sum_prop_lem_16 h)
  choose n hn using hl
  have hu : ∀ p : (Fin 2 × Fin 2) × (Fin g → Fin 2) × (Fin g → Fin 2),
      combinatoricsGraphDef_292 p.1 0 * combinatoricsGraphDef_292 p.1 1 = 1 ∨ combinatoricsGraphDef_292 p.1 0 * combinatoricsGraphDef_292 p.1 1 = -1 := fun p => by
    rcases card_sum_prod_lt_lem_4 p.1 0 with h0 | h0 <;> rcases card_sum_prod_lt_lem_4 p.1 1 with h1 | h1 <;> simp [h0, h1]
  refine ⟨fun p => (q p.1 p.2 1, q p.1 p.2 2, q p.1 p.2 3, q p.1 p.2 0),
    fun p => combinatoricsGraphDef_292 p.1 0 * combinatoricsGraphDef_292 p.1 1, fun p => n p.1 p.2, hu, fun τ hτ => ?_⟩
  have hz : (fun _ : Fin g => (0 : ℂ)) = 0 := rfl
  refine ⟨?_, fun j k => ?_⟩
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((combinatoricsGraphDef_292 e 0 * combinatoricsGraphDef_292 e 1 : ℤ) : ℂ) * ·) (H e τ hτ 0).1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, smul_zero, Fin.prod_univ_four, hz,
      combinatorics_graph_eq_lem_4260] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two, combinatoricsGraphDef_292]
  · have key := Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ =>
      congrArg (((combinatoricsGraphDef_292 e 0 * combinatoricsGraphDef_292 e 1 : ℤ) : ℂ) * ·)
        (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => Finset.sum_congr (s₁ := Finset.univ) rfl
          fun i' _ => (H e τ hτ 0).2 i i' j k)
    simp only [sum_eq_lem_282 (ι := (Fin g → Fin 2) × (Fin g → Fin 2)), ← Finset.mul_sum, sum_eq_lem_338,
      Pi.zero_apply, smul_zero, mul_zero, Finset.sum_const_zero, hz] at key
    rw [card_sum_prod_eq_lem (fun s m => matrixDef_900 s M τ 0 (![a, b, c, d] m))] at key
    simp only [combinatorics_graph_eq_lem_4260] at key
    rw [Fintype.sum_prod_type]
    simp only [← hn]
    refine Eq.trans ?_ (Eq.trans (congrArg ((1 / 4 : ℂ) * ·) key) ?_)
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp +decide only [Fin.prod_univ_four, Pi.add_apply, Pi.single_apply, ↓reduceIte,
        add_zero, Multiset.insert_eq_cons, Multiset.singleton_add]
      ring

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : s ≤ t) (hP : Bounded2 s P) :
    Bounded2 t P :=
  (combinatorics_graph_eq_lem_6106 σ σ s t P 0).1 h hP

private theorem mvpoly_poly_eq_lem_1498 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0
  exact h i

private theorem mvpoly_poly_eq_lem_128 {σ : Type} {m : ℤ} (hm : m.natAbs ≤ 1) : Bounded2 0 (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0
  exact h m (by simpa using hm)

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_110 {σ : Type} {s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 s P) (hQ : Bounded2 t Q) :
    Bounded2 (s + t) (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ s t P Q
  exact h hP hQ

private theorem combinatorics_graph_prop_of_mvpoly_poly_lem_160 {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 s P) (k : ℕ) :
    Bounded2 (k * s) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ σ s s P P
  exact h hP k

private theorem card_sum_mem_of_mvpoly_poly_lem_4 {σ ι : Type} {s : ℕ} (S : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ S, Bounded2 s (f i)) : Bounded2 (s + S.card) (∑ i ∈ S, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := combinatorics_graph_eq_lem_6106 σ ι s s 0 0
  exact (h S f hf).1

private theorem combinatorics_graph_prop_lem_1638 {M : ℕ} (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M) :
    IsCombinatoricsGraphMemPred6 e.1 e'.1 a a := fun j =>
  ⟨by rw [add_assoc]; exact ((e.2 j).1.add (e'.2 j).1).add ⟨_, rfl⟩,
    by rw [add_assoc]; exact ((e.2 j).2.add (e'.2 j).2).add ⟨_, rfl⟩⟩

private theorem combinatorics_graph_eq_lem_952 {M : ℕ} (hM : 0 < M) (m : ℕ) :
    exp (2 * Real.pi * I / M) ^ m = matrixLinearDef_1310 M ^ (8 * M * (m % M)) := by
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_dvd_hyp_98 : matrixLinearDef_1310 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
    rw [matrixLinearDef_1310, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h1 : exp (2 * Real.pi * I / M) ^ M = 1 := by
    rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [pow_mul, h_dvd_hyp_98]
  conv_lhs => rw [← Nat.mod_add_div m M, pow_add, pow_mul, h1, one_pow, mul_one]

private theorem combinatorics_graph_le_lem_1396 {G G' : ℕ → ℕ} (hG : Lift G G') (g M : ℕ) :
    8 * M * M + 3 + 2 * 2 * (2 ^ g * 2 ^ g) ≤ G' (g + M) := by
  have h := hG.1
  have hM1 : M ≤ G^[1] (g + M) := (Nat.le_add_left M g).trans (h.core_arithmetic_le_lem_262 1 _)
  have hg1 : g ≤ G^[1] (g + M) := (Nat.le_add_right g M).trans (h.core_arithmetic_le_lem_262 1 _)
  have hk : ∀ k ≤ 1000, k ≤ G^[2] (g + M) := fun k hk => hk.trans (h.core_arithmetic_le_lem_2840 _)
  have h_le_hyp_5488 : 8 * M ≤ G^[3] (g + M) := h.tensor_liouville_le_lem_8 (hk 8 (by norm_num)) (h.up hM1 (by norm_num))
  have h_le_hyp_9578 : 8 * M * M ≤ G^[4] (g + M) := h.tensor_liouville_le_lem_8 h_le_hyp_5488 (h.up hM1 (by norm_num))
  have h2g : 2 ^ g ≤ G^[2] (g + M) := h.core_arithmetic_le_lem_770 hg1
  have h_le_hyp_3072 : 2 ^ g * 2 ^ g ≤ G^[3] (g + M) := h.tensor_liouville_le_lem_8 h2g h2g
  have h_norm_lt_hyp_22 : 2 * 2 * (2 ^ g * 2 ^ g) ≤ G^[4] (g + M) := h.tensor_liouville_le_lem_8 (h.up (hk 4 (by norm_num)) (by norm_num)) h_le_hyp_3072
  have hA : 8 * M * M + 3 ≤ G^[5] (g + M) := h.log_le_lem_14 h_le_hyp_9578 (h.up (hk 3 (by norm_num)) (by norm_num))
  exact hG.le (h.log_le_lem_14 hA (h.up h_norm_lt_hyp_22 (by norm_num))) (by norm_num)

private theorem combinatorics_graph_eq_of_matrix_lem_142 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u : ℤ) (m : ℕ)
    (x y z : CoreArithmeticNs3768 g M) :
    aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M τ))
        (C u * X none ^ (8 * M * (m % M)) * X (some x) * X (some y) * X (some z)) =
      (u : ℂ) * exp (2 * Real.pi * I / M) ^ m * matrixDef_900 0 M τ 0 x * matrixDef_900 0 M τ 0 y *
        matrixDef_900 0 M τ 0 z := by
  simp only [map_mul, map_pow, aeval_C, aeval_X, Option.elim_none, Option.elim_some, algebraMap_int_eq, eq_intCast, map_intCast,
    matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, combinatorics_graph_eq_lem_952 hM]

private theorem sum_mem_lem_2148 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (t : ι → κ) (f : ι → ℂ)
    (F : κ → ℂ) : ∑ c, (∑ p ∈ Finset.univ.filter (fun p => t p = c), f p) * F c = ∑ p, f p * F (t p) := by
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ t (fun p => f p * F (t p))]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p hp => ?_
  rw [(Finset.mem_filter.1 hp).2]

public theorem sum_mem_lem_1414 : IsWittSubspaceEqPred920 := by
  classical
  intro G G' hG g M hM h2
  choose q u n hu H using fun (a : CoreArithmeticNs3768 g M) (e e' : MatrixStruct28 g M) =>
    matrix_sum_prop_lem hM h2 (combinatorics_graph_prop_lem_1638 a e e')
  refine ⟨fun a e e' c => ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c),
    C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) *
      X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1), fun a e e' => ⟨fun c => ⟨?_, ?_⟩, fun τ hτ => ?_⟩⟩
  · have h_abs_hyp_36 : ∀ p, Bounded2 (8 * M * M + 3) (C (u a e e' p) * X none ^ (8 * M * (n a e e' p % M)) *
        X (some (q a e e' p).1) * X (some (q a e e' p).2.1) * X (some (q a e e' p).2.2.1) :
          MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ) := fun p => by
      have hC : Bounded2 0 (C (u a e e' p) : MvPolynomial (Option (CoreArithmeticNs3768 g M)) ℤ) :=
        mvpoly_poly_eq_lem_128 (by rcases hu a e e' p with h | h <;> simp [h])
      have hk : 8 * M * (n a e e' p % M) ≤ 8 * M * M := Nat.mul_le_mul_left _ (Nat.mod_lt _ hM).le
      refine combinatorics_graph_prop_of_mvpoly_poly_lem ?_ (combinatorics_graph_prop_of_mvpoly_poly_lem_110 (combinatorics_graph_prop_of_mvpoly_poly_lem_110 (combinatorics_graph_prop_of_mvpoly_poly_lem_110 (combinatorics_graph_prop_of_mvpoly_poly_lem_110 hC
        (combinatorics_graph_prop_of_mvpoly_poly_lem_160 (mvpoly_poly_eq_lem_1498 none) _)) (mvpoly_poly_eq_lem_1498 _)) (mvpoly_poly_eq_lem_1498 _)) (mvpoly_poly_eq_lem_1498 _))
      simp only [mul_one, zero_add]
      linarith
    have hcard : (Finset.univ.filter fun p => (q a e e' p).2.2.2 = c).card ≤ 2 * 2 * (2 ^ g * 2 ^ g) :=
      (Finset.card_filter_le _ _).trans (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fun])
    exact combinatorics_graph_prop_of_mvpoly_poly_lem ((Nat.add_le_add_left hcard _).trans (combinatorics_graph_le_lem_1396 hG g M))
      (card_sum_mem_of_mvpoly_poly_lem_4 _ _ fun p _ => h_abs_hyp_36 p)
  · refine (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun p _ =>
      (mem_weightedHomogeneousSubmodule _ _ _ _).2 ?_)
    have := ((((isWeightedHomogeneous_C (fun o : Option (CoreArithmeticNs3768 g M) => o.elim 0 fun _ => (1 : ℕ))
      (u a e e' p)).mul ((isWeightedHomogeneous_X ℤ _ none).pow (8 * M * (n a e e' p % M)))).mul
        (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).1))).mul
          (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.1))).mul
            (isWeightedHomogeneous_X ℤ _ (some (q a e e' p).2.2.1))
    simpa using this
  · dsimp only
    have hθ : ∀ c, matrixDef_668 M τ c = matrixDef_900 0 M τ 0 c := fun c => combinatorics_graph_eq_of_matrix_lem_98 M τ 0 c
    have core_arithmetic_eq_lem_15176 : ∀ c, aeval (fun o : Option (CoreArithmeticNs3768 g M) => o.elim (matrixLinearDef_1310 M) (matrixDef_668 M τ))
        (∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), C (u a e e' p) *
          X none ^ (8 * M * (n a e e' p % M)) * X (some (q a e e' p).1) * X (some (q a e e' p).2.1) *
            X (some (q a e e' p).2.2.1)) =
        ∑ p ∈ Finset.univ.filter (fun p => (q a e e' p).2.2.2 = c), (u a e e' p : ℂ) *
          exp (2 * Real.pi * I / M) ^ n a e e' p * matrixDef_900 0 M τ 0 (q a e e' p).1 *
            matrixDef_900 0 M τ 0 (q a e e' p).2.1 * matrixDef_900 0 M τ 0 (q a e e' p).2.2.1 := fun c => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ => combinatorics_graph_eq_of_matrix_lem_142 hM τ _ _ _ _ _
    refine ⟨?_, fun j k => ?_⟩
    · simp only [core_arithmetic_eq_lem_15176, hθ]
      rw [sum_mem_lem_2148 (fun p => (q a e e' p).2.2.2)]
      exact (H a e e' τ hτ).1
    · simp only [core_arithmetic_eq_lem_15176, hθ, mvpolyPolyMatrixDef]
      rw [sum_mem_lem_2148 (fun p => (q a e e' p).2.2.2), ← (H a e e' τ hτ).2 j k]
      ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
