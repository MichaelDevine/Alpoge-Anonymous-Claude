import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.NumberField.NumberFieldPlaceFinrank19

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.G.IntermediateFieldNumberFieldNs50

open Height MvPolynomial AdmissibleAbsValues

noncomputable section

variable {K : Type*} [Field K]

def aux_sym_176 (a b : ℕ) (c : K) : MvPolynomial (Fin 2) K :=
  monomial (Finsupp.single 0 a + Finsupp.single 1 b) c

theorem aux_lem_32524 (a b : ℕ) (c : K) : (aux_sym_176 a b c).IsHomogeneous (a + b) :=
  isHomogeneous_monomial c (by simp)

theorem eval_eq_lem_42 (a b : ℕ) (c : K) (x : Fin 2 → K) :
    eval x (aux_sym_176 a b c) = c * x 0 ^ a * x 1 ^ b := by
  rw [aux_sym_176, eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [mul_assoc]

theorem aux_sym_4301 (v : AbsoluteValue K ℝ) (p : MvPolynomial (Fin 2) K) :
    (AddMonoidAlgebra.coeff p).sum (fun _ c => v c) = ∑ s ∈ p.support, v (p.coeff s) := rfl

theorem coeff_sum_le_of_mvpoly_lem_23 (v : AbsoluteValue K ℝ) (p q : MvPolynomial (Fin 2) K) :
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

theorem coeff_sum_le_lem_11 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) :
    ∑ s ∈ (aux_sym_176 a b c).support, v ((aux_sym_176 a b c).coeff s) ≤ v c := by
  classical
  calc ∑ s ∈ (aux_sym_176 a b c).support, v ((aux_sym_176 a b c).coeff s)
      ≤ ∑ s ∈ {Finsupp.single 0 a + Finsupp.single 1 b}, v ((aux_sym_176 a b c).coeff s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_monomial_subset) (fun _ _ _ => v.nonneg _)
    _ = v c := by rw [Finset.sum_singleton, aux_sym_176, coeff_monomial, if_pos rfl]

theorem coeff_le_lem_33 (v : AbsoluteValue K ℝ) (a b : ℕ) (c : K) (s : Fin 2 →₀ ℕ) :
    v ((aux_sym_176 a b c).coeff s) ≤ v c := by
  classical
  rw [aux_sym_176, coeff_monomial]
  split_ifs
  · exact le_rfl
  · rw [map_zero]; exact v.nonneg _

def AuxNs49 : MvPolynomial (Fin 2) K :=
  aux_sym_176 6 0 (256 : K) + aux_sym_176 5 1 (-768) + aux_sym_176 4 2 1536 + aux_sym_176 3 3 (-1792) + aux_sym_176 2 4 1536 +
    aux_sym_176 1 5 (-768) + aux_sym_176 0 6 256

def aux_sym_918 : MvPolynomial (Fin 2) K :=
  aux_sym_176 4 2 (1 : K) + aux_sym_176 3 3 (-2) + aux_sym_176 2 4 1

def pp : Fin 2 → MvPolynomial (Fin 2) K := ![AuxNs49, aux_sym_918]

theorem aux_lem_687 : ∀ i, (pp (K := K) i).IsHomogeneous 6 := by
  intro i
  fin_cases i
  · simp only [pp, Fin.zero_eta, Matrix.cons_val_zero, AuxNs49]
    exact (((((((aux_lem_32524 6 0 _).add (aux_lem_32524 5 1 _)).add (aux_lem_32524 4 2 _)).add
      (aux_lem_32524 3 3 _)).add (aux_lem_32524 2 4 _)).add (aux_lem_32524 1 5 _)).add (aux_lem_32524 0 6 _))
  · simp only [pp, Fin.mk_one, Matrix.cons_val_one, aux_sym_918]
    exact ((aux_lem_32524 4 2 _).add (aux_lem_32524 3 3 _)).add (aux_lem_32524 2 4 _)

theorem aux_le_lem_10537 (v : AbsoluteValue K ℝ) {p q : MvPolynomial (Fin 2) K} {A B : ℝ}
    (hp : ∑ s ∈ p.support, v (p.coeff s) ≤ A) (hq : ∑ s ∈ q.support, v (q.coeff s) ≤ B) :
    ∑ s ∈ (p + q).support, v ((p + q).coeff s) ≤ A + B :=
  (coeff_sum_le_of_mvpoly_lem_23 v p q).trans (add_le_add hp hq)

theorem coeff_sum_le_lem_7 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (aux_sym_176 a b (n : K)).support, v ((aux_sym_176 a b (n : K)).coeff s) ≤ n :=
  (coeff_sum_le_lem_11 v a b _).trans (v.apply_nat_le_self n)

theorem coeff_sum_le_lem_9 (v : AbsoluteValue K ℝ) (a b n : ℕ) :
    ∑ s ∈ (aux_sym_176 a b (-(n : K))).support, v ((aux_sym_176 a b (-(n : K))).coeff s) ≤ n :=
  (coeff_sum_le_lem_11 v a b _).trans (by rw [map_neg_eq_map]; exact v.apply_nat_le_self n)

theorem mvpoly_lem_123 : (AuxNs49 : MvPolynomial (Fin 2) K) =
    aux_sym_176 6 0 ((256 : ℕ) : K) + aux_sym_176 5 1 (-((768 : ℕ) : K)) + aux_sym_176 4 2 ((1536 : ℕ) : K) +
      aux_sym_176 3 3 (-((1792 : ℕ) : K)) + aux_sym_176 2 4 ((1536 : ℕ) : K) + aux_sym_176 1 5 (-((768 : ℕ) : K)) +
      aux_sym_176 0 6 ((256 : ℕ) : K) := by
  simp only [AuxNs49, Nat.cast_ofNat]

theorem mvpoly_lem_145 : (aux_sym_918 : MvPolynomial (Fin 2) K) =
    aux_sym_176 4 2 ((1 : ℕ) : K) + aux_sym_176 3 3 (-((2 : ℕ) : K)) + aux_sym_176 2 4 ((1 : ℕ) : K) := by
  simp only [aux_sym_918, Nat.cast_ofNat, Nat.cast_one]

theorem coeff_sum_le_lem_6 (v : AbsoluteValue K ℝ) (j : Fin 2) :
    ∑ s ∈ (pp (K := K) j).support, v ((pp j).coeff s) ≤ 6912 := by
  fin_cases j
  · show ∑ s ∈ (AuxNs49 : MvPolynomial (Fin 2) K).support, v (AuxNs49.coeff s) ≤ 6912
    rw [mvpoly_lem_123]
    have := aux_le_lem_10537 v (aux_le_lem_10537 v (aux_le_lem_10537 v (aux_le_lem_10537 v (aux_le_lem_10537 v (aux_le_lem_10537 v
      (coeff_sum_le_lem_7 v 6 0 256) (coeff_sum_le_lem_9 v 5 1 768)) (coeff_sum_le_lem_7 v 4 2 1536))
      (coeff_sum_le_lem_9 v 3 3 1792)) (coeff_sum_le_lem_7 v 2 4 1536)) (coeff_sum_le_lem_9 v 1 5 768))
      (coeff_sum_le_lem_7 v 0 6 256)
    refine this.trans (le_of_eq ?_)
    norm_num
  · show ∑ s ∈ (aux_sym_918 : MvPolynomial (Fin 2) K).support, v (aux_sym_918.coeff s) ≤ 6912
    rw [mvpoly_lem_145]
    have := aux_le_lem_10537 v (aux_le_lem_10537 v (coeff_sum_le_lem_7 v 4 2 1) (coeff_sum_le_lem_9 v 3 3 2))
      (coeff_sum_le_lem_7 v 2 4 1)
    refine this.trans ?_
    norm_num

theorem aux_sym_6608 {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v) {p q : MvPolynomial (Fin 2) K}
    (hp : ∀ s, v (p.coeff s) ≤ 1) (hq : ∀ s, v (q.coeff s) ≤ 1) :
    ∀ s, v ((p + q).coeff s) ≤ 1 :=
  fun s => by rw [MvPolynomial.coeff_add]; exact (aux_sym_6589 _ _).trans (max_le (hp s) (hq s))

theorem coeff_le_lem_52 {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((aux_sym_176 a b (n : K)).coeff s) ≤ 1 :=
  fun s => (coeff_le_lem_33 v a b _ s).trans (aux_sym_6589.apply_natCast_le_one (by simp) (by simp))

theorem coeff_le_lem_22 {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v) (a b n : ℕ) :
    ∀ s, v ((aux_sym_176 a b (-(n : K))).coeff s) ≤ 1 :=
  fun s => (coeff_le_lem_33 v a b _ s).trans (by rw [map_neg_eq_map]; exact aux_sym_6589.apply_natCast_le_one (by simp) (by simp))

theorem coeff_le_lem_8 {v : AbsoluteValue K ℝ} (aux_sym_6589 : IsNonarchimedean v) (j : Fin 2) :
    ∀ s, v ((pp (K := K) j).coeff s) ≤ 1 := by
  fin_cases j
  · show ∀ s, v ((AuxNs49 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [mvpoly_lem_123]
    exact aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589
      (coeff_le_lem_52 aux_sym_6589 6 0 256) (coeff_le_lem_22 aux_sym_6589 5 1 768)) (coeff_le_lem_52 aux_sym_6589 4 2 1536))
      (coeff_le_lem_22 aux_sym_6589 3 3 1792)) (coeff_le_lem_52 aux_sym_6589 2 4 1536)) (coeff_le_lem_22 aux_sym_6589 1 5 768)) (coeff_le_lem_52 aux_sym_6589 0 6 256)
  · show ∀ s, v ((aux_sym_918 : MvPolynomial (Fin 2) K).coeff s) ≤ 1
    rw [mvpoly_lem_145]
    exact aux_sym_6608 aux_sym_6589 (aux_sym_6608 aux_sym_6589 (coeff_le_lem_52 aux_sym_6589 4 2 1) (coeff_le_lem_22 aux_sym_6589 3 3 2)) (coeff_le_lem_52 aux_sym_6589 2 4 1)

theorem aux_lem_1077 (L : Type*) [Field L] [NumberField L] :
    mulHeightBound (pp (K := L)) ≤ 6912 ^ totalWeight L := by
  rw [mulHeightBound_eq]
  have hn : ∏ᶠ v : nonarchAbsVal (K := L),
      ⨆ j, max (⨆ s : (pp (K := L) j).support, v.val ((pp j).coeff s)) 1 = 1 := by
    refine (finprod_congr (g := fun _ => (1 : ℝ)) fun v => ?_).trans finprod_one
    have aux_sym_6589 := isNonarchimedean _ v.prop
    exact le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => coeff_le_lem_8 aux_sym_6589 j s) zero_le_one)
      le_rfl) (Finite.le_ciSup_of_le 0 (le_max_right _ _))
  rw [hn, mul_one]
  calc (archAbsVal.map fun v ↦ ⨆ j, (AddMonoidAlgebra.coeff (pp (K := L) j)).sum
        (fun _ c ↦ v c)).prod
      ≤ (archAbsVal.map fun _ ↦ (6912 : ℝ)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _
          (fun v _ => Real.iSup_nonneg fun j => by
            rw [aux_sym_4301]; exact Finset.sum_nonneg fun _ _ => v.nonneg _)
          (fun v _ => ciSup_le fun j => by rw [aux_sym_4301]; exact coeff_sum_le_lem_6 v j)
    _ = 6912 ^ totalWeight L := by simp [totalWeight]

theorem eval_eq_lem_6 (g : K) :
    (fun j => eval ![g, 1] (pp j)) = ![256 * (g ^ 2 - g + 1) ^ 3, g ^ 2 * (g - 1) ^ 2] := by
  funext j
  fin_cases j
  · simp [pp, AuxNs49, eval_eq_lem_42]; ring
  · simp [pp, aux_sym_918, eval_eq_lem_42]; ring

theorem finrank_log_le_of_number_field_lem_46 (L : Type*) [Field L] [NumberField L] (g : L) :
    logHeight₁ (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 + 6 * logHeight₁ g := by
  have h := logHeight_eval_le (aux_lem_687 (K := L)) ![g, 1]
  rw [eval_eq_lem_6, ← logHeight₁_div_eq_logHeight, ← logHeight₁_eq_logHeight] at h
  have hm : max (mulHeightBound (pp (K := L))) 1 ≤ 6912 ^ totalWeight L :=
    max_le (aux_lem_1077 L) (one_le_pow₀ (by norm_num))
  have hb : Real.log (max (mulHeightBound (pp (K := L))) 1) ≤
      (Module.finrank ℚ L : ℝ) * Real.log 6912 := by
    calc Real.log (max (mulHeightBound (pp (K := L))) 1) ≤ Real.log (6912 ^ totalWeight L) :=
          Real.log_le_log (by positivity) hm
      _ = _ := by rw [Real.log_pow, NumberField.totalWeight_eq_finrank]
  push_cast at h
  linarith

theorem log_le_of_number_field_lem_6 (L : Type) [Field L] [NumberField L] (g : L) :
    aux_decl_372 (256 * (g ^ 2 - g + 1) ^ 3 / (g ^ 2 * (g - 1) ^ 2)) ≤ 6 * aux_decl_372 g + Real.log 6912 := by
  have h := finrank_log_le_of_number_field_lem_46 L g
  rw [aux_lem_28578 L, aux_lem_28578 L] at h
  have hd : (0 : ℝ) < Module.finrank ℚ L := by
    have := Module.finrank_pos (R := ℚ) (M := L); exact_mod_cast this
  refine le_of_mul_le_mul_left ?_ hd
  linarith

end

end aux_sym_8266.G.IntermediateFieldNumberFieldNs50


namespace aux_sym_8266.G

open NumberField IntermediateField

theorem aux_lem_9796 : aux_sym_5196 := by
  intro F _ _ t aux_sym_9449 aux_sym_799
  by_cases hi : IsIntegral ℚ t
  · have : FiniteDimensional ℚ ℚ⟮t⟯ := adjoin.finiteDimensional hi
    have : NumberField ℚ⟮t⟯ := {}
    have hg : algebraMap ℚ⟮t⟯ F (AdjoinSimple.gen ℚ t) = t := AdjoinSimple.algebraMap_gen ℚ t
    have key := IntermediateFieldNumberFieldNs50.log_le_of_number_field_lem_6 ℚ⟮t⟯ (AdjoinSimple.gen ℚ t)
    have e1 := aux_lem_33105 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F)
      (256 * (AdjoinSimple.gen ℚ t ^ 2 - AdjoinSimple.gen ℚ t + 1) ^ 3 /
        (AdjoinSimple.gen ℚ t ^ 2 * (AdjoinSimple.gen ℚ t - 1) ^ 2))
    have e2 := aux_lem_33105 ℚ⟮t⟯ F (algebraMap ℚ⟮t⟯ F) (AdjoinSimple.gen ℚ t)
    simp only [map_div₀, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, hg] at e1 e2
    rw [e1, e2]
    exact key
  · have h0 : aux_decl_372 t = 0 := by
      show absLogHeight₁ t = 0
      unfold absLogHeight₁ absMulHeight₁
      rw [dif_neg hi, Real.log_one]
    rw [h0, mul_zero, zero_add]
    set j := 256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2) with h_step_49728
    by_cases hj : IsIntegral ℚ j
    · exfalso
      apply hi
      have : FiniteDimensional ℚ ℚ⟮j⟯ := adjoin.finiteDimensional hj
      have : Algebra.IsAlgebraic ℚ ℚ⟮j⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮j⟯
      have hden : t ^ 2 * (t - 1) ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ aux_sym_9449) (pow_ne_zero _ (sub_ne_zero.mpr aux_sym_799))
      have hrel : j * (t ^ 2 * (t - 1) ^ 2) = 256 * (t ^ 2 - t + 1) ^ 3 := by
        rw [h_step_49728]; exact div_mul_cancel₀ _ hden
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

end aux_sym_8266.G
