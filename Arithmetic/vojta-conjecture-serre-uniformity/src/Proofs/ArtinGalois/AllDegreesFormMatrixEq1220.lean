import Proofs.WittSubspace.MatrixLinearNs1144IdealNormIdeal
import Proofs.MatrixLinear.MatrixLinearNs1144FinrankMatrixEq
import Proofs.MatrixLinear.MatrixLinearNs1144Matrix320

open scoped Kronecker
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Matrix MatrixLinearNs1144

namespace ArtinGaloisNs2702

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))

theorem matrix_eq_lem_1220 {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝓞 𝔽) :
    matrixMatrixDef_262 K (lin_indep_eq_lem ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) = (1 : Matrix ι ι K) ⊗ₖ finrankMatrixFinrankDef ω c := by
  ext ⟨k, a⟩ ⟨i, j⟩
  by_cases h : k = i
  · subst h
    simp [lin_indep_eq_lem, matrixMatrixDef_262, finrankMatrixFinrankDef, Matrix.one_apply]
  · simp [lin_indep_eq_lem, matrixMatrixDef_262, finrankMatrixFinrankDef, Matrix.one_apply, h]

theorem core_arithmetic_eq_of_finrank_matrix_lem {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : lin_indep_eq_lem b (matrixLinearDef_18 t) = matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [lin_indep_eq_lem, matrixLinearDef_18, matrixMatrixDef_262, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, hb, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

theorem sum_eq_lem_1280 {K : Type} [Field K] (τ : 𝓞 𝔽 →+* K) (x : 𝓞 𝔽) :
    τ x = ∑ l, ((ω.repr x l : ℤ) : K) * τ (ω l) := by
  conv_lhs => rw [← ω.sum_repr x]
  simp [map_sum, zsmul_eq_mul]

theorem artin_galois_prop_of_prime_lem_86 {K : Type} [Field K] (P : ℕ) [Fact P.Prime] [CharP K P] (τ : 𝓞 𝔽 →+* K) (f : ℕ)
    (c : 𝓞 𝔽) : finrankMatrixFinrankDef_2 P ω τ f * finrankMatrixFinrankDef (K := K) ω c =
      diagonal (fun i : Fin f => τ c ^ P ^ (i : ℕ)) * finrankMatrixFinrankDef_2 P ω τ f := by
  refine Matrix.ext fun i j => ?_
  rw [diagonal_mul, Matrix.mul_apply]
  simp only [finrankMatrixFinrankDef_2, finrankMatrixFinrankDef, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [← mul_pow, ← map_mul, sum_eq_lem_1280 ω τ (c * ω j)]
  rw [← iterateFrobenius_def (R := K) (p := P), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [RingHom.map_mul (iterateFrobenius K P i), map_intCast, iterateFrobenius_def, mul_comm]

end ArtinGaloisNs2702

open ArtinGaloisNs2702 in
theorem artin_galois_eq_lem_8216 : IsWittSubspaceEqPred724 := by
  intro hprime mvpoly_poly_supp_mem_lem_114 A 𝔽 _ _ ω E h_coeff_sum_eq_hyp_2 π ι _ S
  classical
  obtain ⟨P, h_step_hyp_53256⟩ := π
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set τ : 𝓞 𝔽 →+* PrimeZmodPrimeStruct P := Pair.tensor_liouville_le_lem_2 ⟨P, h_step_hyp_53256⟩ with hτ
  have hP : ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2 := (hprime 𝔽 P).1 h_step_hyp_53256
  obtain ⟨f, core_arithmetic_eq_zero_lem_46, hf⟩ := card_lt_lem_16 (P : ℕ) τ
  obtain ⟨a, b, ha0, polynomial_rings_eq_lem_496, h_step_hyp_2296, hva, hvb, h_mem_hyp_2792⟩ := padic_val_ideal_ne_zero_of_card_lem (P : ℕ) τ hf hP
  obtain ⟨C, hC⟩ := finrank_matrix_eq_of_ideal_lem (P : ℕ) ω τ hf h_mem_hyp_2792
  set V := finrankMatrixFinrankDef_2 (P : ℕ) ω τ f with hV
  set X := A.red P (E.st.e ι S) with hX
  have smul_le : ∀ c : 𝓞 𝔽, S.map (matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽)))) ≤ S := by
    intro c
    rintro _ ⟨x, hx, rfl⟩
    have e : matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [matrixLinearDef_18, h]
    rw [e, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248]
    exact Submodule.smul_mem _ _ hx
  have smul_eq : ∀ c : 𝓞 𝔽, c ≠ 0 → S.map (matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽)))) = S := by
    intro c hc
    refine le_antisymm (smul_le c) fun x hx => ?_
    have hc' : algebraMap (𝓞 𝔽) 𝔽 c ≠ 0 := by simpa using hc
    have e : matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix ι ι 𝔽) := by
      ext k i
      by_cases h : k = i <;> simp [matrixLinearDef_18, h]
    refine ⟨(algebraMap (𝓞 𝔽) 𝔽 c)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [e, convex_measure_eq_lem_5700, core_arithmetic_eq_lem_248, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have val_sum_lt_of_mvpoly_poly_lem : ∀ c : 𝓞 𝔽, A.red P ((E.st.e ι S).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (c • (1 : Matrix ι ι (𝓞 𝔽)))))) =
      A.red P (E.st.e ι (S.map (matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽)))))) := by
    intro c
    rw [E.st.map, core_arithmetic_eq_of_finrank_matrix_lem ω E.b_eq]
  have hstab : ∀ c, CoreArithmeticNs50 X (finrankMatrixFinrankDef ω c) := by
    intro c
    rw [CoreArithmeticNs50, ← matrix_eq_lem_1220]
    refine (A.convex_measure_le_of_matrix_lem_34 P _ _).1.trans ?_
    rw [val_sum_lt_of_mvpoly_poly_lem]
    exact (A.red P).monotone (OrderHomClass.mono (E.st.e ι) (smul_le c))
  have h_step_hyp_36734 : ∀ c : 𝓞 𝔽, c ≠ 0 → ConvexMeasureNs826.matrixLinearDef_900 X - ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι (PrimeZmodPrimeStruct P)) ⊗ₖ finrankMatrixFinrankDef ω c)) ≤
      (padicValInt P (Algebra.norm ℤ c) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    intro c hc
    have h2 := (A.convex_measure_le_of_matrix_lem_34 P (lin_indep_eq_lem ω (c • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S)).2
    rw [val_sum_lt_of_mvpoly_poly_lem, smul_eq c hc, matrix_eq_lem_1220] at h2
    have hidx := mvpoly_poly_supp_mem_lem_114 A 𝔽 ω E P ι S c trivial hc
    have h3 : (A.res P).M.rel X (X.map ((1 : Matrix ι ι (PrimeZmodPrimeStruct P)) ⊗ₖ finrankMatrixFinrankDef ω c)) ≤
        ENNReal.ofReal ((padicValInt P (Algebra.norm ℤ c) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S) := h2.trans hidx.le
    have hsplit := (A.res P).M.rel_add (A := X) (B := X.map ((1 : Matrix ι ι (PrimeZmodPrimeStruct P)) ⊗ₖ finrankMatrixFinrankDef ω c))
      (C := ⊥) bot_le (hstab c)
    have hlg : ConvexMeasureNs826.matrixLinearDef_900 X = ((A.res P).M.rel X (X.map ((1 : Matrix ι ι (PrimeZmodPrimeStruct P)) ⊗ₖ finrankMatrixFinrankDef ω c))).toReal +
        ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι (PrimeZmodPrimeStruct P)) ⊗ₖ finrankMatrixFinrankDef ω c)) := by
      rw [ConvexMeasureNs826.matrixLinearDef_900, hsplit, ENNReal.toReal_add (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _)]
      rfl
    have hnn : 0 ≤ (padicValInt P (Algebra.norm ℤ c) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith [ENNReal.toReal_le_of_le_ofReal hnn h3]
  have h_step_hyp_32844 : ConvexMeasureNs826.matrixLinearDef_900 X = (finrank ℚ 𝔽 : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S := by
    rw [hX, A.convex_measure_eq_lem_6836, E.st.matrixLinearDef_900, Fintype.card_fin]
  have h_le_hyp_10438 : 0 ≤ ConvexMeasureNs826.matrixLinearDef_900 S := ENNReal.toReal_nonneg
  have artin_galois_le_lem_3434 : ∀ i : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixDef_320 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i))) =
      ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixZmodDef_6 ω ⟨P, h_step_hyp_53256⟩ ι)) := by
    intro i
    induction i with
    | zero =>
      congr 2
      ext k p
      simp [matrixDef_320, matrixZmodDef_6, hτ]
    | succ i ih =>
      rw [← ih, ← h_coeff_sum_eq_hyp_2 P (matrixDef_320 ι (fun j => τ (ω j) ^ (P : ℕ) ^ i)) (E.st.e ι S)]
      congr 2
      ext k p
      simp only [matrixDef_320, Matrix.of_apply, Matrix.map_apply]
      split_ifs <;> simp [pow_succ, pow_mul, (Fact.out : (P : ℕ).Prime).ne_zero]
  set L := ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixZmodDef_6 ω ⟨P, h_step_hyp_53256⟩ ι)) with hL
  let c : Fin f → Fin f → 𝓞 𝔽 := fun i j =>
    if h : i ≠ j then Classical.choose (artin_galois_exists_of_card_lem_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h)) else 0
  have hc : ∀ i j, i ≠ j → τ (c i j) ^ (P : ℕ) ^ (i : ℕ) ≠ τ (c i j) ^ (P : ℕ) ^ (j : ℕ) := by
    intro i j h
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (artin_galois_exists_of_card_lem_2 (P : ℕ) τ hf i.2 j.2 (Fin.val_ne_of_ne h))
  have hsum := matrix_sum_eq_lem_62 (finrankMatrixFinrankDef (K := PrimeZmodPrimeStruct P) ω) V (fun i r => τ r ^ (P : ℕ) ^ (i : ℕ)) c X hstab
    (artin_galois_prop_of_prime_lem_86 ω (P : ℕ) τ f) hc
  have hrows : ∀ i : Fin f, ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixDef_320 ι (V i))) = L := fun i => artin_galois_le_lem_3434 i
  rw [Finset.sum_congr rfl fun i _ => hrows i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have polynomial_rings_le_lem_1622 : V * finrankMatrixFinrankDef (K := PrimeZmodPrimeStruct P) ω a = 0 := by
    rw [hV, artin_galois_prop_of_prime_lem_86, h_step_hyp_2296]
    refine Matrix.ext fun i j => ?_
    simp [zero_pow (pow_ne_zero _ (Fact.out : (P : ℕ).Prime).ne_zero)]
  have mvpoly_poly_ideal_exists_lem_42 := matrix_le_lem_134 V X polynomial_rings_le_lem_1622 (hstab a)
  have hca := h_step_hyp_36734 a ha0
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := matrix_le_lem_38 X C V hC
  have hcb := h_step_hyp_36734 b polynomial_rings_eq_lem_496
  have h_padic_val_le_hyp_4 : (padicValInt P (Algebra.norm ℤ a) : ℝ) ≤ f := by exact_mod_cast hva
  have h_padic_val_finrank_le_hyp : (padicValInt P (Algebra.norm ℤ b) : ℝ) + f ≤ finrank ℚ 𝔽 := by exact_mod_cast hvb
  have hf' : (0 : ℝ) < f := by exact_mod_cast core_arithmetic_eq_zero_lem_46
  show ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixZmodDef_6 ω ⟨P, h_step_hyp_53256⟩ ι)) = ConvexMeasureNs826.matrixLinearDef_900 S
  rw [← hL]
  have h1 : (f : ℝ) * L ≤ f * ConvexMeasureNs826.matrixLinearDef_900 S := by nlinarith
  have h2 : (f : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 S ≤ f * L := by nlinarith
  exact le_antisymm (le_of_mul_le_mul_left h1 hf') (le_of_mul_le_mul_left h2 hf')

end Arithmetic2.AllDegreesForm
