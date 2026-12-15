module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmetic1944
public import Proofs.ArtinGalois.CurveReductionDeriv126
public import Proofs.ArtinGalois.CurveReductionPrimeEqZero
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem artin_galois_eq_of_inj_lem_26 {t : K} {ι : Type} {a : ι → k} (ha : Function.Injective a) (P : CoreArithmeticNs226 k K)
    {i j : ι} (hi : P.1 (t - algebraMap k K (a i)) < 1) (hj : P.1 (t - algebraMap k K (a j)) < 1) : i = j := by
  refine ha (sub_eq_zero.mp (by_contra fun hij => ?_))
  have h2 : algebraMap k K (a i - a j) = (t - algebraMap k K (a j)) - (t - algebraMap k K (a i)) := by
    rw [map_sub]; ring
  have h3 := lt_of_le_of_lt (Valuation.map_sub P.1 _ _) (max_lt hj hi)
  rw [← h2, P.2.2 _ hij] at h3
  exact lt_irrefl _ h3

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
private theorem val_le_of_mvpoly_poly_lem_16 (P : CoreArithmeticNs226 k K) {t : K} {n : ℤ} (hn : 0 ≤ n) (ht : P.1 t ≤ WithZero.exp n)
    {E : k[X]} {p : ℕ} (hE : E.natDegree ≤ p) : P.1 (aeval t E) ≤ WithZero.exp (p * n) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hE)]
  refine P.1.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine (mul_le_of_le_one_left' (abs_le_lem_1042 P _)).trans ((pow_le_pow_left₀ zero_le ht i).trans ?_)
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]
  have hip : (i : ℤ) ≤ p := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right hip hn

theorem CoreArithmeticNs2576.ArtinGaloisNs1884.sum_eq_zero_of_nat_deg_lem_2 {σ : WittSubspaceNs8} {β : CoreArithmeticNs2576 σ} {ξ : K} {sec : σ.CoreArithmeticStepNs2 → K}
    {π : k[X]} {a : Fin β.r → k} (h : β.ArtinGaloisNs1884 ξ sec π a) (hξ : IsDerivCoeffExistsPred2 k ξ) (hd : (β.d : k) ≠ 0) {p : ℕ}
    {f : K} (hf : f ∈ submoduleDef_316 k ξ (p + 1)) {E : k[X]} (hE : E.natDegree ≤ p) :
    ∑ i, sumDef_82 k (aeval ξ π) (IsCoreArithmeticEqZeroPred12 (aeval ξ π) (a i)
      (f / matrixLinearDef_196 k ξ (aeval ξ π) ^ (p + 1) * aeval (aeval ξ π) E)) = 0 := by
  classical
  set t := aeval ξ π with h_step_hyp_29808
  have ht : IsDerivCoeffExistsPred2 k t := h.IsMvpolyPolyExistsPred114
  have hD : matrixLinearDef_196 k ξ t ≠ 0 := (artin_galois_iff_lem_552 hξ).1 ht
  have matrix_linear_exists_lem_1318 : ∀ c : k, t - algebraMap k K c ≠ 0 := fun c e =>
    ht.1 (by rw [sub_eq_zero.1 e]; exact isAlgebraic_algebraMap c)
  have h_prod_eq_hyp_8 : ∀ P : CoreArithmeticNs226 k K, submoduleSuppDef k t P = submoduleSuppDef k ξ P + P.nat_deg_exists_lem (matrixLinearDef_196 k ξ t) := fun P => by
    have := congrArg (fun D : CoreArithmeticNs1746 k K => D P) (artin_galois_eq_lem_1198 hξ ht)
    simpa only [Finsupp.add_apply, supp_eq_lem_4] using this
  have hf' : f ∈ matrixDef_200 (((p + 1 : ℕ) : ℤ) • submoduleSuppDef k ξ) := hf
  have hq : ∀ P : CoreArithmeticNs226 k K, P.1 (f / matrixLinearDef_196 k ξ t ^ (p + 1)) ≤ WithZero.exp (((p : ℤ) + 1) * submoduleSuppDef k t P) := by
    intro P
    rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
    · simp
    have deriv_coeff_nat_deg_le_lem_6 : (matrixLinearDef_196 k ξ t ^ (p + 1))⁻¹ = matrixLinearDef_196 k ξ t ^ (-((p + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
    have coeff_ne_zero_of_val_lem : (matrixLinearDef_196 k ξ t ^ (p + 1))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hD)
    have h_step_hyp_30152 : P.nat_deg_exists_lem (f / matrixLinearDef_196 k ξ t ^ (p + 1)) = P.nat_deg_exists_lem f - ((p : ℤ) + 1) * P.nat_deg_exists_lem (matrixLinearDef_196 k ξ t) := by
      rw [div_eq_mul_inv, P.artin_galois_ne_zero_lem_4 core_arithmetic_eq_zero_lem_46 coeff_ne_zero_of_val_lem, deriv_coeff_nat_deg_le_lem_6, P.artin_galois_eq_zero_lem_668]; push_cast; ring
    have hfP := (artin_galois_iff_lem_798 core_arithmetic_eq_zero_lem_46).1 hf' P
    simp only [Finsupp.smul_apply, smul_eq_mul] at hfP
    push_cast at hfP
    rw [P.sum_eq_zero_lem_206 (div_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ hD)), WithZero.exp_le_exp, h_step_hyp_30152, h_prod_eq_hyp_8 P]
    nlinarith [hfP]
  set g := f / matrixLinearDef_196 k ξ t ^ (p + 1) * aeval t E with h_step_hyp_44526
  have h_step_hyp_23184 : ∀ P : CoreArithmeticNs226 k K, (∀ i, ¬P.1 (t - algebraMap k K (a i)) < 1) →
      P.1 g ≤ WithZero.exp (submoduleSuppDef k t P) := by
    intro P hP
    rw [h_step_hyp_44526, map_mul]
    by_cases h_step_hyp_12890 : P.1 ξ ≤ 1
    · have h0 : submoduleSuppDef k t P = 0 := by rw [artin_galois_ne_zero_lem_34 ht]; exact h.discr_log_prime_le_lem P h_step_hyp_12890 hP
      have val_fld_2826 : P.1 (aeval t E) ≤ 1 := artin_galois_exists_lem_860 P (artin_galois_exists_lem_860 P h_step_hyp_12890 π) E
      have h_ideal_hyp_104 := hq P
      rw [h0, mul_zero, WithZero.exp_zero] at h_ideal_hyp_104
      rw [h0, WithZero.exp_zero]
      exact mul_le_one' h_ideal_hyp_104 val_fld_2826
    · obtain ⟨-, IsPolyCoeffNatDegLePred6⟩ := h.infinity P h_step_hyp_12890
      have htne : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
      have hn : ((P.nat_deg_exists_lem t : ℤ) : k) ≠ 0 := by rw [IsPolyCoeffNatDegLePred6]; push_cast; exact neg_ne_zero.2 hd
      have hW : submoduleSuppDef k t P = -(β.d : ℤ) - 1 := by
        rw [artin_galois_ne_zero_lem_34 ht, artinGaloisDef_216, (artin_galois_ne_zero_lem_544 P htne hn).2, IsPolyCoeffNatDegLePred6]
      have h_step_hyp_61088 : P.1 (aeval t E) ≤ WithZero.exp (p * (β.d : ℤ)) :=
        val_le_of_mvpoly_poly_lem_16 P (Int.natCast_nonneg _) (by rw [P.sum_eq_zero_lem_206 htne, IsPolyCoeffNatDegLePred6, neg_neg]) hE
      refine (mul_le_mul' (hq P) h_step_hyp_61088).trans ?_
      rw [← WithZero.exp_add, WithZero.exp_le_exp, hW]
      nlinarith [Int.natCast_nonneg p]
  have hmem : ∀ i, IsCoreArithmeticEqZeroPred12 t (a i) g ∈ submoduleDef_132 k K := fun i =>
    artin_galois_mem_of_abs_lem ((convex_measure_lt_lem_4 (matrix_linear_exists_lem_1318 (a i))).subset fun P hP => by
      simp only [Set.mem_ofPred_eq] at hP ⊢
      intro h1
      apply hP
      simp only [IsCoreArithmeticEqZeroPred12, h1, lt_irrefl, ↓reduceIte, map_zero, zero_le])
  have hsum : (∑ i, IsCoreArithmeticEqZeroPred12 t (a i) g) ∈ submoduleDef_132 k K := Submodule.sum_mem _ fun i _ => hmem i
  have h_prod_mem_hyp_4 : ((fun _ => g) - ∑ i, IsCoreArithmeticEqZeroPred12 t (a i) g) ∈ MatrixLinearNs2008 (submoduleSuppDef k t) := by
    show ∀ P, _
    intro P
    simp only [Pi.sub_apply, Finset.sum_apply]
    by_cases hP : ∃ i, P.1 (t - algebraMap k K (a i)) < 1
    · obtain ⟨i, hi⟩ := hP
      rw [Finset.sum_eq_single i (fun j _ hji => by
          simp only [IsCoreArithmeticEqZeroPred12, show ¬P.1 (t - algebraMap k K (a j)) < 1 from
            fun hj => hji (artin_galois_eq_of_inj_lem_26 h.injective P hj hi), ↓reduceIte])
        (fun hi' => absurd (Finset.mem_univ i) hi')]
      simp only [IsCoreArithmeticEqZeroPred12, hi, ↓reduceIte, sub_self, map_zero, zero_le]
    · rw [not_exists] at hP
      rw [Finset.sum_eq_zero fun i _ => by simp only [IsCoreArithmeticEqZeroPred12, hP i, ↓reduceIte], sub_zero]
      exact h_step_hyp_23184 P hP
  have key := artin_galois_eq_lem_338 ht (artin_galois_mem_lem_1016 g) hsum
  rw [artin_galois_eq_zero_lem_312 ht h_prod_mem_hyp_4, artin_galois_eq_zero_lem_184 ht] at key
  rw [← sum_mem_lem_606 ht _ fun i _ => hmem i]
  linear_combination key

end Arithmetic2.CurveReduction
