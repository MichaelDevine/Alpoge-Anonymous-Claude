import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.GLogHeightFinrank

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G.ArtinGaloisNs3202

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def prod_eq_lem_2 (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem artin_galois_eq_lem_10294 (a b : ℕ) (c : K) : (prod_eq_lem_2 a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem artin_galois_eq_lem_3218 (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (prod_eq_lem_2 a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [prod_eq_lem_2, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem witt_subspace_eq_of_matrix_zmod_lem (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem supp_coeff_le_of_mvpoly_poly_lem_84 (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤
      ∑ s ∈ p.support, v (p.coeff s) + ∑ s ∈ q.support, v (q.coeff s) := by
  classical
  have h1 : ∑ s ∈ (p + q).support, v ((p + q).coeff s) =
      ∑ s ∈ p.support ∪ q.support, v ((p + q).coeff s) :=
    Finset.sum_subset support_add (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h2 : ∑ s ∈ p.support, v (p.coeff s) = ∑ s ∈ p.support ∪ q.support, v (p.coeff s) :=
    Finset.sum_subset Finset.subset_union_left
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  have h3 : ∑ s ∈ q.support, v (q.coeff s) = ∑ s ∈ p.support ∪ q.support, v (q.coeff s) :=
    Finset.sum_subset Finset.subset_union_right
      (fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero])
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ => by rw [MvPolynomial.coeff_add]; exact v.add_le _ _

theorem supp_coeff_sum_le_lem_16 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (prod_eq_lem_2 a b c).support, v ((prod_eq_lem_2 a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (prod_eq_lem_2 a b c).support, v ((prod_eq_lem_2 a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((prod_eq_lem_2 a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, prod_eq_lem_2, coeff_monomial, if_pos rfl]

theorem coeff_le_lem_106 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((prod_eq_lem_2 a b c).coeff s) ≤ v c := by
  classical
  rw [prod_eq_lem_2, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def CoreArithmeticNs20 : MvPolynomial (Fin 2) K :=
  prod_eq_lem_2 6 0 (256 : K) + prod_eq_lem_2 5 1 (-768) + prod_eq_lem_2 4 2 1536 + prod_eq_lem_2 3 3 (-1792) + prod_eq_lem_2 2 4 1536 +
    prod_eq_lem_2 1 5 (-768) + prod_eq_lem_2 0 6 256

def PolynomialRingsNs244 : MvPolynomial (Fin 2) K :=
  prod_eq_lem_2 4 2 (1 : K) + prod_eq_lem_2 3 3 (-2) + prod_eq_lem_2 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![CoreArithmeticNs20, PolynomialRingsNs244]

theorem matrix_eq_lem_68 : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, CoreArithmeticNs20]
    exact (((((((artin_galois_eq_lem_10294 6 0 _).add (artin_galois_eq_lem_10294 5 1 _)).add (artin_galois_eq_lem_10294 4 2 _)).add
      (artin_galois_eq_lem_10294 3 3 _)).add (artin_galois_eq_lem_10294 2 4 _)).add (artin_galois_eq_lem_10294 1 5 _)).add (artin_galois_eq_lem_10294 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, PolynomialRingsNs244]
    exact ((artin_galois_eq_lem_10294 4 2 _).add (artin_galois_eq_lem_10294 3 3 _)).add (artin_galois_eq_lem_10294 2 4 _)

theorem supp_coeff_le_of_mvpoly_poly_lem_110 (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (supp_coeff_le_of_mvpoly_poly_lem_84 v p q).trans (add_le_add hp hq)

theorem supp_coeff_sum_le_lem_10 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (prod_eq_lem_2 a b (n : K)).support, v ((prod_eq_lem_2 a b (n : K)).coeff s) ≤ n :=
  (supp_coeff_sum_le_lem_16 v a b _).trans (v.apply_nat_le_self n)

theorem supp_coeff_sum_le_lem_12 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (prod_eq_lem_2 a b (-(n : K))).support, v ((prod_eq_lem_2 a b (-(n : K))).coeff s) ≤ n :=
  (supp_coeff_sum_le_lem_16 v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem mvpoly_poly_eq_lem_990 : (CoreArithmeticNs20 : MvPolynomial (Fin 2) K) =
    prod_eq_lem_2 6 0 ((256 : ℕ) : K) + prod_eq_lem_2 5 1 (-((768 : ℕ) : K)) + prod_eq_lem_2 4 2 ((1536 : ℕ) : K) +
      prod_eq_lem_2 3 3 (-((1792 : ℕ) : K)) + prod_eq_lem_2 2 4 ((1536 : ℕ) : K) + prod_eq_lem_2 1 5 (-((768 : ℕ) : K)) +
      prod_eq_lem_2 0 6 ((256 : ℕ) : K) := by
  simp only [CoreArithmeticNs20, Nat.cast_ofNat]

theorem mvpoly_poly_eq_lem_1270 : (PolynomialRingsNs244 : MvPolynomial (Fin 2) K) =
    prod_eq_lem_2 4 2 ((1 : ℕ) : K) + prod_eq_lem_2 3 3 (-((2 : ℕ) : K)) + prod_eq_lem_2 2 4 ((1 : ℕ) : K) := by
  simp only [PolynomialRingsNs244, Nat.cast_ofNat, Nat.cast_one]

theorem sum_mem_lem_836 (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (CoreArithmeticNs20 : MvPolynomial (Fin 2) K).support, v (CoreArithmeticNs20.coeff s) ≤ 6912
    rw [mvpoly_poly_eq_lem_990]
    have := supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v
      (supp_coeff_sum_le_lem_10 v 6 0 256) (supp_coeff_sum_le_lem_12 v 5 1 768)) (supp_coeff_sum_le_lem_10 v 4 2 1536))
      (supp_coeff_sum_le_lem_12 v 3 3 1792)) (supp_coeff_sum_le_lem_10 v 2 4 1536)) (supp_coeff_sum_le_lem_12 v 1 5 768))
      (supp_coeff_sum_le_lem_10 v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (PolynomialRingsNs244 : MvPolynomial (Fin 2) K).support, v (PolynomialRingsNs244.coeff s) ≤ 6912
    rw [mvpoly_poly_eq_lem_1270]
    have := supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_le_of_mvpoly_poly_lem_110 v (supp_coeff_sum_le_lem_10 v 4 2 1) (supp_coeff_sum_le_lem_12 v 3 3 2))
      (supp_coeff_sum_le_lem_10 v 2 4 1)
    refine this.trans ?_
    norm_num

theorem mvpoly_poly_eq_lem_1564 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (hp s) (hq s))

theorem coeff_le_lem_172 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((prod_eq_lem_2 a b (n : K)).coeff s) ≤ 1 :=
  fun s => (coeff_le_lem_106 v a b _ s).trans (core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp))

theorem coeff_le_lem_82 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((prod_eq_lem_2 a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (coeff_le_lem_106 v a b _ s).trans (by rw [map_neg_eq_map]; exact core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp))

theorem artin_galois_prop_lem_340 {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((CoreArithmeticNs20 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [mvpoly_poly_eq_lem_990]
    exact mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176
      (coeff_le_lem_172 core_arithmetic_eq_lem_15176 6 0 256) (coeff_le_lem_82 core_arithmetic_eq_lem_15176 5 1 768)) (coeff_le_lem_172 core_arithmetic_eq_lem_15176 4 2 1536))
      (coeff_le_lem_82 core_arithmetic_eq_lem_15176 3 3 1792)) (coeff_le_lem_172 core_arithmetic_eq_lem_15176 2 4 1536)) (coeff_le_lem_82 core_arithmetic_eq_lem_15176 1 5 768)) (coeff_le_lem_172 core_arithmetic_eq_lem_15176 0 6 256)
  · show ∀ s, v ((PolynomialRingsNs244 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [mvpoly_poly_eq_lem_1270]
    exact mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (mvpoly_poly_eq_lem_1564 core_arithmetic_eq_lem_15176 (coeff_le_lem_172 core_arithmetic_eq_lem_15176 4 2 1) (coeff_le_lem_82 core_arithmetic_eq_lem_15176 3 3 2)) (coeff_le_lem_172 core_arithmetic_eq_lem_15176 2 4 1)

theorem polynomial_rings_le_lem_68 (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have core_arithmetic_eq_lem_15176 := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => artin_galois_prop_lem_340 core_arithmetic_eq_lem_15176 j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [witt_subspace_eq_of_matrix_zmod_lem]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [witt_subspace_eq_of_matrix_zmod_lem]; exact sum_mem_lem_836 v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem artin_galois_eq_lem_242 (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, CoreArithmeticNs20, artin_galois_eq_lem_3218]; ring
  · simp [pp, PolynomialRingsNs244, artin_galois_eq_lem_3218]; ring

theorem log_height_finrank_log_le_lem_46 (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (matrix_eq_lem_68 (K := L)) ![g, 1]
  rw [artin_galois_eq_lem_242, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (polynomial_rings_le_lem_68 L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem log_le_lem_162 (L : Type) [Field L] [NumberField L] (g : L) :
    affineHeight (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * affineHeight g + Real.log 6912 := by
  have h := log_height_finrank_log_le_lem_46 L g
  rw [abelian_heights_eq_lem_2766 L, abelian_heights_eq_lem_2766 L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end AbelianHeightsNs446.G.ArtinGaloisNs3202


namespace AbelianHeightsNs446.G

open NumberField IntermediateField

theorem artin_galois_eq_lem_2996 : LinearRecurrenceNs82 := by
  intro F _ _ t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := ArtinGaloisNs3202.log_le_lem_162 ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := abelian_heights_eq_lem_3204 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := abelian_heights_eq_lem_3204 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : affineHeight t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with h_step_hyp_56164
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) (pow_ne_zero _ (sub_ne_zero.mpr core_arithmetic_eq_lem_1284))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [h_step_hyp_56164]; exact div_mul_cancel₀ _ hden
      have halg : IsAlgebraic ℚ⟮j⟯ t := by
        refine ⟨Polynomial.C 256 * (Polynomial.X ^ 2 - Polynomial.X + 1) ^ 3 -
          Polynomial.C (AdjoinSimple.gen ℚ j) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), ?_, ?_⟩
        · intro h
          have h' := congrArg (Polynomial.eval 0) h
          norm_num at h'
        · simp only [map_sub, map_mul, map_pow, map_add, map_one, Polynomial.aeval_C,
            Polynomial.aeval_X, AdjoinSimple.algebraMap_gen, map_ofNat]
          linear_combination -hrel
      exact (halg.restrictScalars ℚ).isIntegral
    · show absLogHeight₁ j ≤ Real.log 6912
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hj, Real.log_one]
      exact Real.log_nonneg (by norm_num)

end AbelianHeightsNs446.G
