module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ArtinGaloisNs908
open Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def mvpolyPolyMvpolyDef_266 (t y : K) (A : F[X][X]) : K := A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

def CoreArithmeticNs3446 (A : F[X][X]) (d : ℕ) (h : ℝ) : Prop :=
  DegreeLe A d ∧ ∀ i j, ht ((A.coeff i).coeff j) ≤ h

lemma log_height_finrank_lt_lem (x : F) : ht x = Height.logHeight₁ x / finrank ℚ F := rfl

lemma finrank_le_lem_142 : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

lemma log_height_le_lem_50 (x : F) : 0 ≤ ht x := by
  rw [log_height_finrank_lt_lem]
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

lemma log_card_sum_le_lem_64 {ι : Type*} (s : Finset ι) (x : ι → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have hd := finrank_le_lem_142 (F := F)
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [log_height_finrank_lt_lem, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [h]

lemma sum_prod_le_lem_50 {ι : Type*} (s : Finset ι) (x : ι → F) :
    ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  have hd := finrank_le_lem_142 (F := F)
  simp only [log_height_finrank_lt_lem, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) hd.le

lemma log_le_lem_886 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_le_lem_142 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [log_height_finrank_lt_lem]
  rw [div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', div_mul_cancel₀ _ hd.ne']
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [h]

lemma log_height_eq_zero_lem_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd := finrank_le_lem_142 (F := F)
  simp only [log_height_finrank_lt_lem, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) hd.le

lemma log_height_eq_lem_34 (x : F) : ht x⁻¹ = ht x := by
  simp only [log_height_finrank_lt_lem, Height.logHeight₁_inv]

lemma log_height_le_lem_60 (x : F) : ht (-x) = ht x := by
  simp only [log_height_finrank_lt_lem, Height.logHeight₁_neg]

lemma abelian_heights_le_lem_716 (x : F) (n : ℕ) : ht (x ^ n) ≤ n * ht x := by
  simp only [log_height_finrank_lt_lem, Height.logHeight₁_pow, mul_div_assoc, le_refl]

lemma log_height_log_abs_le_lem_2 (n : ℕ) : ht (n : F) ≤ Real.log n := by
  have h := log_card_sum_le_lem_64 (Finset.range n) (fun _ => (1 : F))
  have h1 : ht (1 : F) = 0 := by
    simp only [log_height_finrank_lt_lem, Height.logHeight₁_one, zero_div]
  simpa [h1] using h

lemma coeff_le_lem_48 (P : F[X][X]) (i j : ℕ) :
    0 ≤ height_2 P ∧ ht ((P.coeff i).coeff j) ≤ height_2 P := by
  have h0 : 0 ≤ height_2 P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _
  refine ⟨h0, ?_⟩
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (f := fun j => ht ((P.coeff i).coeff j))
              (fun _ _ => log_height_le_lem_50 _) hj
        _ ≤ height_2 P :=
            Finset.single_le_sum (f := fun i => ∑ j ∈ (P.coeff i).support,
              ht ((P.coeff i).coeff j)) (fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_50 _) hi
    · rw [Polynomial.notMem_support_iff.mp hj]
      simpa [log_height_finrank_lt_lem] using h0
  · rw [Polynomial.notMem_support_iff.mp hi]
    simpa [log_height_finrank_lt_lem] using h0

omit [NumberField F] in
lemma coeff_nat_deg_sum_mem_lem_14 {c : F[X]} {x : F} (hx : c.eval x = 0) (hx0 : x ≠ 0)
    (hm : 0 < c.natDegree) :
    c.leadingCoeff * x =
      -∑ i ∈ Finset.range c.natDegree, c.coeff i * x ^ i / x ^ (c.natDegree - 1) := by
  rw [eval_eq_sum_range, Finset.sum_range_succ] at hx
  have h1 : ∑ i ∈ Finset.range c.natDegree, c.coeff i * x ^ i =
      -(c.leadingCoeff * x ^ c.natDegree) := by
    rw [leadingCoeff]; linear_combination hx
  have hxp : x ^ c.natDegree = x ^ (c.natDegree - 1) * x := by
    rw [← pow_succ]; congr 1; omega
  rw [← Finset.sum_div, h1, hxp]
  have : x ^ (c.natDegree - 1) ≠ 0 := pow_ne_zero _ hx0
  field_simp

omit [NumberField F] in
lemma coeff_nat_deg_le_lem_36 (v : AbsoluteValue F ℝ) {c : F[X]} {x : F} (core_arithmetic_eq_lem_15176 : 1 < v x) {i : ℕ}
    (hi : i < c.natDegree) : v (c.coeff i * x ^ i / x ^ (c.natDegree - 1)) ≤ v (c.coeff i) := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at core_arithmetic_eq_lem_15176; linarith
  rw [map_div₀, map_mul, map_pow, map_pow]
  have hpos : 0 < v x ^ (c.natDegree - 1) := by positivity
  rw [div_le_iff₀ hpos]
  have : v x ^ i ≤ v x ^ (c.natDegree - 1) := pow_le_pow_right₀ core_arithmetic_eq_lem_15176.le (by omega)
  calc v (c.coeff i) * v x ^ i ≤ v (c.coeff i) * v x ^ (c.natDegree - 1) := by gcongr
    _ = _ := rfl

omit [NumberField F] in
lemma nat_deg_lt_lem_2 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) :
    0 < c.natDegree := by
  by_contra h
  have h0 : c.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h0, eval_C] at hx
  exact hc (by rw [eq_C_of_natDegree_eq_zero h0, hx, map_zero])

omit [NumberField F] in
lemma prod_le_of_sum_lem_8 (v : AbsoluteValue F ℝ) {c : F[X]} (hc : c ≠ 0) {x : F}
    (hx : c.eval x = 0) :
    max (v x) 1 ≤ (Finset.range (c.natDegree + 1)).card * ∏ i ∈ Finset.range (c.natDegree + 1),
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
  have hm := nat_deg_lt_lem_2 hc hx
  have matrix_linear_le_lem_796 : 1 ≤ ∏ i ∈ Finset.range (c.natDegree + 1),
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 :=
    Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have hcard : (1 : ℝ) ≤ (Finset.range (c.natDegree + 1)).card := by simp
  by_cases h1 : v x ≤ 1
  · rw [max_eq_right h1]
    exact one_le_mul_of_one_le_of_one_le hcard matrix_linear_le_lem_796
  replace h1 := not_le.mp h1
  have hx0 : x ≠ 0 := fun h => by simp [h] at h1; linarith
  have hlc : c.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hc
  rw [max_eq_left h1.le, Finset.prod_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte]
  have hs : (Finset.range c.natDegree).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hsum := Finset.max_abv_sum_one_le v hs
    (fun i => c.coeff i * x ^ i / x ^ (c.natDegree - 1))
  have h_abs_hyp_36 : ∏ i ∈ Finset.range c.natDegree,
      max (v (c.coeff i * x ^ i / x ^ (c.natDegree - 1))) 1 ≤
      ∏ i ∈ Finset.range c.natDegree,
        max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
    gcongr with i hi
    simp only [Finset.mem_range.mp hi, ↓reduceIte]
    exact coeff_nat_deg_le_lem_36 v h1 (Finset.mem_range.mp hi)
  have hmul : v (c.leadingCoeff * x) ≤ (Finset.range c.natDegree).card *
      ∏ i ∈ Finset.range c.natDegree,
        max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
    rw [coeff_nat_deg_sum_mem_lem_14 hx hx0 hm, map_neg_eq_map]
    exact (le_max_left _ _).trans (hsum.trans (by gcongr))
  have h_step_hyp_61310 : v x = v c.leadingCoeff⁻¹ * v (c.leadingCoeff * x) := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
  have h_mvpoly_poly_ne_zero_hyp_4 : ((Finset.range c.natDegree).card : ℝ) ≤ (Finset.range (c.natDegree + 1)).card := by
    simp
  have hP : 0 ≤ ∏ i ∈ Finset.range c.natDegree,
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 :=
    Finset.prod_nonneg fun _ _ => by positivity
  rw [h_step_hyp_61310]
  calc v c.leadingCoeff⁻¹ * v (c.leadingCoeff * x)
      ≤ max (v c.leadingCoeff⁻¹) 1 * ((Finset.range c.natDegree).card *
        ∏ i ∈ Finset.range c.natDegree,
          max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1) := by
        gcongr
        exact le_max_left _ _
    _ ≤ _ := by
        rw [mul_comm (max _ _), mul_assoc]
        gcongr

omit [NumberField F] in
lemma prod_le_of_sum_lem_2 {v : AbsoluteValue F ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) :
    max (v x) 1 ≤ ∏ i ∈ Finset.range (c.natDegree + 1),
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
  have hm := nat_deg_lt_lem_2 hc hx
  have matrix_linear_le_lem_796 : 1 ≤ ∏ i ∈ Finset.range (c.natDegree + 1),
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 :=
    Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  by_cases h1 : v x ≤ 1
  · rw [max_eq_right h1]
    exact matrix_linear_le_lem_796
  replace h1 := not_le.mp h1
  have hx0 : x ≠ 0 := fun h => by simp [h] at h1; linarith
  have hlc : c.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hc
  rw [max_eq_left h1.le, Finset.prod_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte]
  have hsum := Finset.max_abv_sum_one_le_of_isNonarchimedean core_arithmetic_eq_lem_15176 (Finset.range c.natDegree)
    (fun i => c.coeff i * x ^ i / x ^ (c.natDegree - 1))
  have h_abs_hyp_36 : ∏ i ∈ Finset.range c.natDegree,
      max (v (c.coeff i * x ^ i / x ^ (c.natDegree - 1))) 1 ≤
      ∏ i ∈ Finset.range c.natDegree,
        max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
    gcongr with i hi
    simp only [Finset.mem_range.mp hi, ↓reduceIte]
    exact coeff_nat_deg_le_lem_36 v h1 (Finset.mem_range.mp hi)
  have hmul : v (c.leadingCoeff * x) ≤ ∏ i ∈ Finset.range c.natDegree,
        max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 := by
    rw [coeff_nat_deg_sum_mem_lem_14 hx hx0 hm, map_neg_eq_map]
    exact (le_max_left _ _).trans (hsum.trans h_abs_hyp_36)
  have h_step_hyp_61310 : v x = v c.leadingCoeff⁻¹ * v (c.leadingCoeff * x) := by
    rw [← map_mul, ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
  have hP : 0 ≤ ∏ i ∈ Finset.range c.natDegree,
      max (v (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹)) 1 :=
    Finset.prod_nonneg fun _ _ => by positivity
  rw [h_step_hyp_61310, mul_comm]
  gcongr
  exact le_max_left _ _

open Height.AdmissibleAbsValues in
lemma combinatorics_graph_finite_lem_4 (x : F) :
    (fun v : (nonarchAbsVal : Set (AbsoluteValue F ℝ)) ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  have h := Height.AdmissibleAbsValues.hasFiniteMulSupport hx
  unfold Function.HasFiniteMulSupport at h ⊢
  refine h.subset fun v core_arithmetic_eq_lem_15176 => ?_
  simp only [Function.mem_mulSupport] at core_arithmetic_eq_lem_15176 ⊢
  intro h1
  apply core_arithmetic_eq_lem_15176
  rw [h1]
  simp

open Height.AdmissibleAbsValues Finset in
lemma witt_subspace_le_of_sum_lem_12 {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) :
    Height.mulHeight₁ x ≤ #(range (c.natDegree + 1)) ^ Height.totalWeight F *
      ∏ i ∈ range (c.natDegree + 1), Height.mulHeight₁ (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹) := by
  simp only [Height.mulHeight₁_eq, Height.totalWeight]
  rw [prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const, ← finprod_prod_comm _ _ (fun i _ => combinatorics_graph_finite_lem_4 _),
    ← Multiset.prod_map_prod, ← mul_assoc, ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ ↦ by positivity
  · exact Multiset.prod_map_nonneg fun _ h ↦ by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity)
      fun v _ ↦ prod_le_of_sum_lem_8 v hc hx
  · exact finprod_le_finprod₀ (combinatorics_graph_finite_lem_4 x) (fun _ ↦ by positivity)
      (Function.HasFiniteMulSupport.prod (fun i => combinatorics_graph_finite_lem_4 _) _) <|
      fun v ↦ prod_le_of_sum_lem_2 (isNonarchimedean _ v.prop) hc hx

lemma coeff_sum_le_of_poly_nat_deg_lem {c : F[X]} (hc : c ≠ 0) {x : F} (hx : c.eval x = 0) :
    ht x ≤ Real.log (c.natDegree + 1) + ∑ i ∈ Finset.range (c.natDegree + 1), ht (c.coeff i) := by
  have hw : (Height.totalWeight F : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have diff_on_diff_exists_lem_8 : Height.logHeight₁ x ≤ Height.totalWeight F * Real.log (c.natDegree + 1) +
      ∑ i ∈ Finset.range (c.natDegree + 1), Height.logHeight₁ (c.coeff i) := by
    have hm := witt_subspace_le_of_sum_lem_12 hc hx
    have hsum : ∑ i ∈ Finset.range (c.natDegree + 1),
        Height.logHeight₁ (if i < c.natDegree then c.coeff i else c.leadingCoeff⁻¹) =
        ∑ i ∈ Finset.range (c.natDegree + 1), Height.logHeight₁ (c.coeff i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with h
      · rfl
      · have : i = c.natDegree := by have := Finset.mem_range.mp hi; omega
        rw [Height.logHeight₁_inv, this, leadingCoeff]
    rw [← hsum]
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun _ _ ↦ by positivity)]
    have hc1 : (0 : ℝ) < ((c.natDegree : ℝ) + 1) := by positivity
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) (hm.trans (le_of_eq ?_))
    simp
  unfold ht
  rw [div_le_iff₀ hd, add_mul, Finset.sum_mul]
  have : ∀ i ∈ Finset.range (c.natDegree + 1),
      Height.logHeight₁ (c.coeff i) / finrank ℚ F * finrank ℚ F = Height.logHeight₁ (c.coeff i) :=
    fun _ _ => div_mul_cancel₀ _ hd.ne'
  rw [Finset.sum_congr rfl this]
  rw [hw] at diff_on_diff_exists_lem_8
  linarith

omit [NumberField F] in
lemma coeff_sum_mem_lem_68 {A : F[X][X]} {d : ℕ} (hA : DegreeLe A d) (x z : F) :
    A.evalEval x z = ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1),
      (A.coeff p.1).coeff p.2 * x ^ p.2 * z ^ p.1 := by
  rw [Finset.sum_product, Polynomial.evalEval,
    Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le hA.1)]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le (hA.2 i)), Finset.sum_mul]

lemma log_le_lem_444 {A : F[X][X]} {d : ℕ} {h : ℝ} (hA : CoreArithmeticNs3446 A d h) (x z : F) :
    ht (A.evalEval x z) ≤ 2 * Real.log (d + 1) + (d + 1) ^ 2 * (h + d * ht x + d * ht z) := by
  rw [coeff_sum_mem_lem_68 hA.1 x z]
  refine (log_card_sum_le_lem_64 _ _).trans ?_
  have hcard : ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).card : ℝ) = (d + 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_range]; push_cast; ring
  have diff_on_diff_exists_lem_8 : Real.log ((Finset.range (d + 1) ×ˢ Finset.range (d + 1)).card : ℝ) =
      2 * Real.log (d + 1) := by
    rw [hcard, Real.log_pow]; push_cast; ring
  refine add_le_add (le_of_eq diff_on_diff_exists_lem_8) ?_
  have hx := log_height_le_lem_50 x
  have hz := log_height_le_lem_50 z
  calc ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1),
        ht ((A.coeff p.1).coeff p.2 * x ^ p.2 * z ^ p.1)
      ≤ ∑ p ∈ Finset.range (d + 1) ×ˢ Finset.range (d + 1), (h + d * ht x + d * ht z) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        have h1 : (p.2 : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp hp.2
        have h2 : (p.1 : ℝ) ≤ d := by exact_mod_cast Nat.lt_succ_iff.mp hp.1
        have e1 := log_height_eq_zero_lem_2 ((A.coeff p.1).coeff p.2 * x ^ p.2) (z ^ p.1)
        have e2 := log_height_eq_zero_lem_2 ((A.coeff p.1).coeff p.2) (x ^ p.2)
        have matrix_linear_eq_lem_9940 := hA.2 p.1 p.2
        have matrix_linear_eq_lem_662 := abelian_heights_le_lem_716 x p.2
        have matrix_linear_eq_lem_8308 := abelian_heights_le_lem_716 z p.1
        have core_arithmetic_eq_lem_18972 : (p.2 : ℝ) * ht x ≤ d * ht x := mul_le_mul_of_nonneg_right h1 hx
        have h_eq_hyp_5750 : (p.1 : ℝ) * ht z ≤ d * ht z := mul_le_mul_of_nonneg_right h2 hz
        linarith
    _ = (d + 1) ^ 2 * (h + d * ht x + d * ht z) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

lemma combinatorics_graph_eq_zero_lem_526 : ht (0 : F) = 0 := by
  simp [AbcStatement.ht]

lemma combinatorics_graph_le_lem_1452 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (d : ℕ) :
    2 * (2 * d + 1) ^ 2 ≤ G d := by
  refine le_trans ?_ (hG.2 d)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · have h3 : 2 * (2 * d + 1) ^ 2 ≤ (d + 2) ^ 3 := by
      have : (2 * (2 * d + 1) ^ 2 : ℤ) ≤ ((d : ℤ) + 2) ^ 3 := by
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ d by positivity) (sq_nonneg ((d : ℤ) - 1))]
      exact_mod_cast this
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma log_sum_le_of_card_lem_8 {ι κ : Type*} (s : Finset ι) (u : Finset κ) (x : ι → κ → F) {h N : ℝ}
    (hN1 : 1 ≤ N) (hs : (s.card : ℝ) ≤ N) (hu : (u.card : ℝ) ≤ N)
    (hx : ∀ a ∈ s, ∀ b ∈ u, ht (x a b) ≤ h) (h0 : 0 ≤ h) :
    ht (∑ a ∈ s, ∑ b ∈ u, x a b) ≤ Real.log N + N * (Real.log N + N * h) := by
  have diff_on_diff_exists_lem_8 : ∀ m : ℕ, (m : ℝ) ≤ N → Real.log m ≤ Real.log N := fun m hm => by
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simpa using Real.log_nonneg hN1
    · exact Real.log_le_log (by exact_mod_cast hm0) hm
  have core_arithmetic_prop_lem_2620 : ∀ a ∈ s, ht (∑ b ∈ u, x a b) ≤ Real.log N + N * h := fun a ha => by
    refine (log_card_sum_le_lem_64 u _).trans ?_
    have : ∑ b ∈ u, ht (x a b) ≤ u.card * h :=
      (Finset.sum_le_card_nsmul u _ h (fun b hb => hx a ha b hb)).trans_eq (by rw [nsmul_eq_mul])
    nlinarith [diff_on_diff_exists_lem_8 _ hu, mul_le_mul_of_nonneg_right hu h0]
  refine (log_card_sum_le_lem_64 s _).trans ?_
  have h_log_ne_zero_hyp : 0 ≤ Real.log N + N * h := by
    have := Real.log_nonneg hN1
    positivity
  have : ∑ a ∈ s, ht (∑ b ∈ u, x a b) ≤ s.card * (Real.log N + N * h) :=
    (Finset.sum_le_card_nsmul s _ _ core_arithmetic_prop_lem_2620).trans_eq (by rw [nsmul_eq_mul])
  nlinarith [diff_on_diff_exists_lem_8 _ hs, mul_le_mul_of_nonneg_right hs h_log_ne_zero_hyp]

omit [NumberField F] in
lemma coeff_sum_mem_lem_60 (A B : F[X][X]) (i j : ℕ) :
    ((A * B).coeff i).coeff j = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal j,
      (A.coeff x.1).coeff z.1 * (B.coeff x.2).coeff z.2 := by
  rw [coeff_mul, finsetSum_coeff]
  exact Finset.sum_congr rfl fun x _ => coeff_mul _ _ _

lemma CoreArithmeticNs3446.mono {A : F[X][X]} {d d' : ℕ} {h h' : ℝ} (hA : CoreArithmeticNs3446 A d h) (hd : d ≤ d')
    (hh : h ≤ h') : CoreArithmeticNs3446 A d' h' :=
  ⟨⟨hA.1.1.trans hd, fun i => (hA.1.2 i).trans hd⟩, fun i j => (hA.2 i j).trans hh⟩

lemma combinatorics_graph_prop_of_coeff_nat_deg_lem_4 {B : F[X]} {d : ℕ} {h : ℝ} (hB : B.natDegree ≤ d) (hh : ∀ j, ht (B.coeff j) ≤ h)
    (h0 : 0 ≤ h) : CoreArithmeticNs3446 (C B) d h := by
  refine ⟨⟨by rw [natDegree_C]; exact Nat.zero_le _, fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_C]
    split_ifs
    · exact hB
    · simp
  · rw [coeff_C]
    split_ifs
    · exact hh j
    · rw [coeff_zero, combinatorics_graph_eq_zero_lem_526]
      exact h0

lemma coeff_nat_deg_le_lem_30 {A : F[X][X]} {d : ℕ} {h : ℝ} (hA : CoreArithmeticNs3446 A d h) : CoreArithmeticNs3446 (-A) d h :=
  ⟨⟨by rw [natDegree_neg]; exact hA.1.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hA.1.2 i⟩,
    fun i j => by rw [coeff_neg, coeff_neg, log_height_le_lem_60]; exact hA.2 i j⟩

lemma combinatorics_graph_prop_lem_618 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {A B : F[X][X]} {d : ℕ} {h : ℝ} (hA : CoreArithmeticNs3446 A d h)
    (hB : CoreArithmeticNs3446 B d h) (h0 : 0 ≤ h) : CoreArithmeticNs3446 (A + B) (G d) (G d * (1 + h)) := by
  have h_eq_hyp_7670 := combinatorics_graph_le_lem_1452 hG d
  have h_le_hyp_6002 : d ≤ G d := by nlinarith
  have h_step_hyp_61504 : (2 : ℝ) ≤ G d := by exact_mod_cast (show 2 ≤ G d by nlinarith)
  refine ⟨⟨(natDegree_add_le _ _).trans (max_le (hA.1.1.trans h_le_hyp_6002) (hB.1.1.trans h_le_hyp_6002)),
    fun i => ?_⟩, fun i j => ?_⟩
  · rw [coeff_add]
    exact (natDegree_add_le _ _).trans (max_le ((hA.1.2 i).trans h_le_hyp_6002) ((hB.1.2 i).trans h_le_hyp_6002))
  · rw [coeff_add, coeff_add]
    have := log_le_lem_886 ((A.coeff i).coeff j) ((B.coeff i).coeff j)
    have h1 := hA.2 i j
    have h2 := hB.2 i j
    have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have := mul_le_mul_of_nonneg_right h_step_hyp_61504 (by linarith : (0 : ℝ) ≤ 1 + h)
    linarith

omit [NumberField F] in
lemma combinatorics_graph_prop_lem_150 {A B : F[X][X]} {d e : ℕ} (hA : DegreeLe A d) (hB : DegreeLe B e) :
    DegreeLe (A * B) (d + e) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hA.1 hB.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ =>
    natDegree_mul_le.trans (add_le_add (hA.2 _) (hB.2 _))

lemma combinatorics_graph_prop_lem_1238 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {A B : F[X][X]} {d : ℕ} {h : ℝ} (hA : CoreArithmeticNs3446 A d h)
    (hB : CoreArithmeticNs3446 B d h) (h0 : 0 ≤ h) : CoreArithmeticNs3446 (A * B) (G d) (G d * (1 + h)) := by
  have h_eq_hyp_7670 := combinatorics_graph_le_lem_1452 hG d
  have h_step_hyp_43548 : d + d ≤ G d := by nlinarith
  have IsPolyCoeffNatDegLePred6 := combinatorics_graph_prop_lem_150 hA.1 hB.1
  refine ⟨⟨IsPolyCoeffNatDegLePred6.1.trans h_step_hyp_43548, fun i => (IsPolyCoeffNatDegLePred6.2 i).trans h_step_hyp_43548⟩, fun i j => ?_⟩
  have hpos : (0 : ℝ) ≤ G d * (1 + h) := by positivity
  by_cases hij : i ≤ d + d ∧ j ≤ d + d
  · rw [coeff_sum_mem_lem_60]
    have hN1 : (1 : ℝ) ≤ 2 * d + 1 := by
      have : (0 : ℝ) ≤ d := by positivity
      linarith
    have convexMeasureDef_912 : ((Finset.HasAntidiagonal.antidiagonal i).card : ℝ) ≤ 2 * d + 1 := by
      rw [Finset.Nat.card_antidiagonal]
      have : (i : ℝ) ≤ d + d := by exact_mod_cast hij.1
      push_cast
      linarith
    have h_le_hyp_8252 : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ 2 * d + 1 := by
      rw [Finset.Nat.card_antidiagonal]
      have : (j : ℝ) ≤ d + d := by exact_mod_cast hij.2
      push_cast
      linarith
    have h_abs_hyp_36 : ∀ a ∈ Finset.HasAntidiagonal.antidiagonal i, ∀ b ∈ Finset.HasAntidiagonal.antidiagonal j,
        ht ((A.coeff a.1).coeff b.1 * (B.coeff a.2).coeff b.2) ≤ 2 * h := fun a _ b _ => by
      have := log_height_eq_zero_lem_2 ((A.coeff a.1).coeff b.1) ((B.coeff a.2).coeff b.2)
      linarith [hA.2 a.1 b.1, hB.2 a.2 b.2]
    refine (log_sum_le_of_card_lem_8 _ _ _ hN1 convexMeasureDef_912 h_le_hyp_8252 h_abs_hyp_36 (by linarith)).trans ?_
    set N : ℝ := 2 * d + 1 with hN
    have h_log_le_hyp_632 : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h_step_hyp_61504 : 2 * N ^ 2 ≤ (G d : ℝ) := by rw [hN]; exact_mod_cast h_eq_hyp_7670
    have hNN : N ≤ N ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h_step_hyp_61504 (by linarith : (0 : ℝ) ≤ 1 + h)
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ N) (by linarith : (0 : ℝ) ≤ N)) h0]
  · have hz : ((A * B).coeff i).coeff j = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt IsPolyCoeffNatDegLePred6.1 (by omega)), coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (IsPolyCoeffNatDegLePred6.2 i) (by omega))
    rw [hz, combinatorics_graph_eq_zero_lem_526]
    exact hpos

end Corollaries.Curves.ArtinGaloisNs908
