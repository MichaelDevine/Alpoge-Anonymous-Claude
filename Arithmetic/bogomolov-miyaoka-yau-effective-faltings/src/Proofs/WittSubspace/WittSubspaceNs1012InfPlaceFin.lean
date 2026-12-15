import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.ArtinGalois.ArtinGaloisNs1876MvpolyPolyEq

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceNs1012
open Genus ArtinGaloisNs1876

theorem inf_place_fin_place_log_height_ne_zero_lem_4 {α : Type} {f : α → ℝ} (h : ∀ a, 0 < f a) : 0 < ∏ᶠ a, f a := by
  classical
  rw [finprod_def]
  split_ifs
  · exact Finset.prod_pos fun a _ => h a
  · exact one_pos

theorem inf_place_sum_mem_of_fin_place_log_height_lem {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K) (hy : y ≠ 0) :
    Height.logHeight y = ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (y i)) +
      ∑ᶠ v : FinitePlace K, Real.log (⨆ i, v (y i)) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hI : ∀ v : InfinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  have hF : ∀ v : FinitePlace K, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj) (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j)
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (inf_place_fin_place_log_height_ne_zero_lem_4 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF]
  simp [Real.log_pow]

theorem inf_place_log_eq_zero_of_fin_place_lem_4 {K : Type} [Field K] [NumberField K] (D : K) (hD : D ≠ 0) :
    ∑ v : InfinitePlace K, v.mult * Real.log (v D) + ∑ᶠ v : FinitePlace K, Real.log (v D) = 0 := by
  have h := NumberField.prod_abs_eq_one hD
  have hI : ∀ v : InfinitePlace K, 0 < v D := fun v => v.pos_iff.mpr hD
  have hF : ∀ v : FinitePlace K, 0 < v D := fun v => FinitePlace.pos_iff.mpr hD
  have := congrArg Real.log h
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hI v) _).ne' (inf_place_fin_place_log_height_ne_zero_lem_4 hF).ne',
    Real.log_prod (fun v _ => (pow_pos (hI v) _).ne'), Real.log_finprod hF, Real.log_one] at this
  simpa [Real.log_pow] using this

theorem witt_subspace_le_lem_50 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) (n : ℤ) :
    f n ≤ 1 := by
  have log_height_abs_le_lem : ∀ k : ℕ, f k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      exact (hf _ _).trans (max_le ih (by simp))
  rcases n with k | k
  · simpa using log_height_abs_le_lem k
  · rw [Int.cast_negSucc, map_neg_eq_map]
    exact log_height_abs_le_lem _

def finPlaceDef_18 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f) : Subring K where
  carrier := {t | f t ≤ 1}
  mul_mem' {a b} ha hb := by
    change f a ≤ 1 at ha
    change f b ≤ 1 at hb
    change f (a * b) ≤ 1
    rw [map_mul]
    calc f a * f b ≤ 1 * 1 := mul_le_mul ha hb (f.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (hf a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem witt_subspace_le_of_mvpoly_poly_lem_18 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (hf : IsNonarchimedean f)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : PolynomialRingsNs232 K) (hG : ∀ m, f (G.coeff m) ≤ 1) : f (value_2 Δ G) ≤ 1 := by
  change value_2 Δ G ∈ finPlaceDef_18 f hf
  unfold value_2
  induction Δ using MvPolynomial.induction_on with
  | C n => simpa using witt_subspace_le_lem_50 f hf n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hG i)

theorem artin_galois_eq_of_mvpoly_poly_lem_134 {K L : Type} [Field K] [Field L] (φ : K →+* L) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : PolynomialRingsNs232 K) : value_2 Δ (map φ G) = φ (value_2 Δ G) := by
  unfold value_2
  induction Δ using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, aeval_X, aeval_X, hp, coeff_map, map_mul]

theorem witt_subspace_prop_lem_292 {K L : Type} [Field K] [Field L] (φ : K →+* L) (G : PolynomialRingsNs232 K)
    (hs : IsSmoothForm G) : IsSmoothForm (map φ G) := by
  intro M _ ρ x h0 h1
  refine hs M (ρ.comp φ) x ?_ fun i => ?_
  · rwa [eval₂_map] at h0
  · have := h1 i
    rwa [pderiv_map, eval₂_map] at this

theorem supp_coeff_exists_lem {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : PolynomialRingsNs232 K) (hG : G ≠ 0) :
    ∃ m ∈ G.support, ∀ m', f (G.coeff m') ≤ f (G.coeff m) := by
  obtain ⟨m, hm, hmax⟩ := G.support.exists_max_image (fun m => f (G.coeff m))
    (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  refine ⟨m, hm, fun m' => ?_⟩
  by_cases h : m' ∈ G.support
  · exact hmax m' h
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
    exact f.nonneg _

theorem supp_coeff_eq_lem_10 {K : Type} [Field K] (f : AbsoluteValue K ℝ) (G : PolynomialRingsNs232 K) (m : G.support)
    (hm : ∀ m', f (G.coeff m') ≤ f (G.coeff m)) : (⨆ m' : G.support, f (G.coeff m')) = f (G.coeff m) :=
  haveI : Nonempty G.support := ⟨m⟩
  le_antisymm (ciSup_le fun m' => hm m') (le_ciSup (f := fun m' : G.support => f (G.coeff m'))
    (Set.finite_range _).bddAbove m)

theorem artin_galois_eq_of_fin_place_lem_10 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ MatrixLinearNs110.InjSurjStruct E {w₁}) (h₂ : v ∈ MatrixLinearNs110.InjSurjStruct E {w₂}) :
    w₁ = w₂ := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨tensorLiouvilleDef_56, hu₂, e₂⟩ := h₂
  rw [Set.mem_singleton_iff] at hu₁ hu₂
  subst hu₁ hu₂
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (e₁.symm.trans e₂))

theorem fin_place_supp_sum_mem_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    (Function.support fun w : FinitePlace F => ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, f v).Finite := by
  refine (hf.biUnion fun v _ => Set.Subsingleton.finite (s := {w : FinitePlace F | v ∈ MatrixLinearNs110.InjSurjStruct E {w}})
    fun w₁ h₁ w₂ h₂ => artin_galois_eq_of_fin_place_lem_10 h₁ h₂).subset ?_
  intro w hw
  by_contra h
  exact hw (finsum_mem_eq_zero_of_forall_eq_zero fun v core_arithmetic_eq_lem_15176 => by_contra fun coeff_ne_zero_of_val_lem => h (Set.mem_biUnion coeff_ne_zero_of_val_lem core_arithmetic_eq_lem_15176))

theorem witt_subspace_prop_of_fin_place_log_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (schemes_curves_eq_of_inj_coeff_lem : MatrixLinearNs110.FinPlaceInjStruct4) (q b : FinitePlace E → ℝ) (hq : (Function.support q).Finite)
    (hbs : (Function.support b).Finite) (D : FinitePlace F → F) (hD : ∀ w, D w ≠ 0) (h_prod_le_hyp_10 : ∀ w : FinitePlace F, w (D w) ≤ 1)
    (hS2 : {w : FinitePlace F | w (D w) < 1}.Finite)
    (hb : ∀ w v, v ∈ MatrixLinearNs110.InjSurjStruct E {w} → b v = -Real.log (v (algebraMap F E (D w))))
    (polynomial_rings_eq_lem_774 : ∀ w v, v ∈ MatrixLinearNs110.InjSurjStruct E {w} → q v ≤ -Real.log (v (algebraMap F E (D w))) / 2)
    (norm_le_lem_540 : ∀ w v, v ∈ MatrixLinearNs110.InjSurjStruct E {w} → (∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t) → q v ≤ 0)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∑ᶠ v, q v + finrank F E * (1 + ε) * primeSum {w : FinitePlace F | w (D w) < 1} ≤ (1 + ε) * ∑ᶠ v, b v := by
  classical
  set CoreArithmeticNs2740 := {w : FinitePlace F | w (D w) < 1}
  set K : ℝ := (finrank F E : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h_log_supp_eq_hyp_2 : ∀ w : FinitePlace F, (MatrixLinearNs110.InjSurjStruct E {w}).Finite := fun w =>
    (schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).2.1 {w} (Set.finite_singleton w)
  have hA : ∀ w : FinitePlace F, ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, q v ≤
      (if ∀ s t : F, w s < 1 → w t < 1 → D w ≠ s * t then 0 else K * (-Real.log (w (D w))) / 2) := by
    intro w
    split_ifs with hs
    · rw [finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w)]
      exact Finset.sum_nonpos fun v core_arithmetic_eq_lem_15176 => norm_le_lem_540 w v ((h_log_supp_eq_hyp_2 w).mem_toFinset.mp core_arithmetic_eq_lem_15176) hs
    · calc ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, q v
            ≤ ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, -Real.log (v (algebraMap F E (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w), finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w)]
            exact Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => polynomial_rings_eq_lem_774 w v ((h_log_supp_eq_hyp_2 w).mem_toFinset.mp core_arithmetic_eq_lem_15176)
        _ = K * (-Real.log (w (D w))) / 2 := by
            rw [finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w), ← Finset.sum_div, Finset.sum_neg_distrib,
              ← finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w), finrank_log_mem_of_fin_place_lem]
            ring
  have hB : ∀ w : FinitePlace F, ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, b v = K * (-Real.log (w (D w))) := by
    intro w
    rw [finsum_mem_congr rfl fun v core_arithmetic_eq_lem_15176 => hb w v core_arithmetic_eq_lem_15176, finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w),
      Finset.sum_neg_distrib, ← finsum_mem_eq_finite_toFinset_sum _ (h_log_supp_eq_hyp_2 w), finrank_log_mem_of_fin_place_lem]
    ring
  have hP : primeSum CoreArithmeticNs2740 = ∑ᶠ w, CoreArithmeticNs2740.indicator (fun w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w :=
    finsum_mem_def _ _
  have hIs : (Function.support fun w => CoreArithmeticNs2740.indicator
      (fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) w).Finite :=
    hS2.subset fun w hw => by_contra fun h => hw (Set.indicator_of_notMem h _)
  have matrix_linear_le_lem_796 : ∀ w, w ∉ CoreArithmeticNs2740 → w (D w) = 1 := fun w hw => le_antisymm (h_prod_le_hyp_10 w) (not_lt.mp hw)
  rw [fin_place_sum_mem_of_supp_lem (F := F) schemes_curves_eq_of_inj_coeff_lem q hq, fin_place_sum_mem_of_supp_lem (F := F) schemes_curves_eq_of_inj_coeff_lem b hbs, finsum_congr hB, hP, mul_finsum,
    mul_finsum, ← finsum_add_distrib (fin_place_supp_sum_mem_lem (F := F) q hq)]
  · refine finsum_le_finsum ?_ ?_ fun w => ?_
    · refine ((fin_place_supp_sum_mem_lem (F := F) q hq).union hIs).subset ?_
      intro w hw
      by_contra h
      simp only [Set.mem_union, not_or, Function.mem_support, not_not] at h
      simp [h.1, h.2] at hw
    · refine hS2.subset fun w hw => ?_
      by_contra h
      simp [matrix_linear_le_lem_796 w h] at hw
    · have hL : 0 ≤ -Real.log (w (D w)) := neg_nonneg.mpr (Real.log_nonpos (w.1.nonneg _) (h_prod_le_hyp_10 w))
      by_cases hw : w ∈ CoreArithmeticNs2740
      · rw [Set.indicator_of_mem hw]
        have hn := ideal_norm_ideal_le_of_fin_place_lem_44 w (D w) (hD w) hw
        refine (add_le_add_left (hA w) _).trans ?_
        split_ifs with hs
        · nlinarith [mul_nonneg hK hε]
        · push Not at hs
          obtain ⟨s, t, hs1, core_arithmetic_eq_lem_1284, hst⟩ := hs
          have hs0 : s ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; exact hD w (by simp [hst])
          have h2 := ideal_norm_ideal_le_of_fin_place_lem_8 w s t hs0 matrix_linear_exists_lem_1318 hs1 core_arithmetic_eq_lem_1284
          rw [← hst] at h2
          nlinarith [mul_nonneg hK hε, mul_nonneg (mul_nonneg hK hε) hL, mul_nonneg hK hL]
      · rw [Set.indicator_of_notMem hw, matrix_linear_le_lem_796 w hw, Real.log_one, neg_zero, mul_zero, mul_zero, mul_zero, add_zero]
        refine (hA w).trans ?_
        rw [ite_eq_left_iff.mpr (fun h => absurd ?_ h)]
        intro s t hs ht hst
        have := matrix_linear_le_lem_796 w hw
        rw [hst, map_mul] at this
        have h0 : (0 : ℝ) ≤ w s := w.1.nonneg s
        nlinarith [mul_le_mul_of_nonneg_left ht.le h0]
  · exact hIs.subset (Function.support_mul_subset_right _ _)

theorem prime_supp_eq_lem {K ι : Type} [Field K] [NumberField K] [Finite ι] (y : ι → K)
    (hy : y ≠ 0) : (Function.support fun v : FinitePlace K => Real.log (⨆ i, v (y i))).Finite := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have : Nonempty ι := ⟨j⟩
  have hfin : (⋃ i ∈ {i | y i ≠ 0}, Function.mulSupport fun v : FinitePlace K => v (y i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine hfin.subset fun v core_arithmetic_eq_lem_15176 => ?_
  by_contra h
  have key : ∀ i, y i ≠ 0 → v (y i) = 1 := fun i hi => by
    by_contra coeff_ne_zero_of_val_lem
    exact h (Set.mem_biUnion hi coeff_ne_zero_of_val_lem)
  have h1 : (⨆ i, v (y i)) = 1 := by
    refine le_antisymm (ciSup_le fun i => ?_) ((key j hj).symm.le.trans
      (le_ciSup (f := fun i => v (y i)) (Set.finite_range _).bddAbove j))
    by_cases hi : y i = 0
    · simp [hi]
    · exact (key i hi).le
  exact core_arithmetic_eq_lem_15176 (by simp [h1])

theorem abelian_heights_le_lem_230 {M P A V C : ℝ} (k N : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A) (hV : 0 < V)
    (h : (M ^ k * P / A) ^ 2 * (A ^ N * V) ≤ C) :
    k * Real.log M + Real.log P - Real.log A ≤ (-(N * Real.log A + Real.log V) + Real.log C) / 2 := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hV.ne',
    Real.log_pow, Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  push_cast at this
  linarith

theorem log_eq_zero_lem_20 {M P A : ℝ} (k : ℕ) (hM : 0 < M) (hP : 0 < P) (hA : 0 < A)
    (h : M ^ k * P / A ≤ 1) : k * Real.log M + Real.log P - Real.log A ≤ 0 := by
  have := Real.log_nonpos (by positivity) h
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul (by positivity) hP.ne', Real.log_pow] at this
  linarith

theorem witt_subspace_le_of_fin_place_lem_40 {F : Type} [Field F] [NumberField F] (schemes_curves_eq_of_inj_coeff_lem : MatrixLinearNs110.FinPlaceInjStruct4)
    {A B : Set (FinitePlace F)} (hA : A.Finite) (hB : B.Finite) : primeSum (A ∪ B) ≤ primeSum A + primeSum B := by
  have h := finsum_mem_union_inter (f := fun w : FinitePlace F => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))
    hA hB
  have h0 := (schemes_curves_eq_of_inj_coeff_lem.1 F (A ∩ B) A).1
  unfold primeSum at h0 ⊢
  linarith

theorem witt_subspace_le_lem_1052 (h_lt_hyp_1872 h_le_hyp_13770 L s artin_galois_le_lem_820 ε MatrixLinearNs1324 d : ℝ) (h_le_hyp_1826 : 0 ≤ h_le_hyp_13770) (a1 : ε * (h_lt_hyp_1872 * L) ≤ h_lt_hyp_1872 * L)
    (a2 : ε * artin_galois_le_lem_820 ≤ artin_galois_le_lem_820) (a3 : h_lt_hyp_1872 * L ≤ h_le_hyp_13770 * (7 / 10)) (polynomial_rings_le_lem_1128 : h_le_hyp_13770 * L ≤ h_le_hyp_13770 * (7 / 10)) (h_lt_hyp_74 : MatrixLinearNs1324 ≤ d)
    (h_eq_hyp_6070 : d ≤ h_le_hyp_13770 / 4) (h_le_hyp_3996 : artin_galois_le_lem_820 ≤ s) :
    h_lt_hyp_1872 * L / 2 + ε * (h_lt_hyp_1872 * L) + MatrixLinearNs1324 + h_le_hyp_13770 * L / 2 + artin_galois_le_lem_820 + ε * artin_galois_le_lem_820 ≤ 2 * h_le_hyp_13770 + 2 * s := by
  linarith

theorem abelian_heights_le_lem_322 (δ : ℕ) (hδ : 3 ≤ δ) (ε : ℝ) (prop_fld_734 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s) :
    (1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2 +
      (1 + ε) * Real.log s ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by
  have h_abs_le_hyp_62 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hL : Real.log (2 ^ (3 * δ) ^ 5 : ℝ) = ((3 * (δ : ℝ)) ^ 5) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hC : Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) =
      2 * Real.log (10 ^ 4 * (δ : ℝ)) + (3 * (δ : ℝ)) ^ 7 * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_le_hyp_3996 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_log_le_hyp_798 : 0 ≤ Real.log s := Real.log_nonneg hs
  have h_lt_hyp_74 : Real.log (10 ^ 4 * (δ : ℝ)) ≤ 10 ^ 4 * δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hu : (9 : ℝ) ≤ 3 * δ := by linarith
  have h_ne_zero_hyp_1914 : (9 : ℝ) ^ 6 ≤ (3 * (δ : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hu 6
  have h_le_hyp_2470 : (3 * (δ : ℝ)) ^ 5 ≤ (3 * (δ : ℝ)) ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_eq_hyp_6070 : 10 ^ 4 * (δ : ℝ) ≤ (3 * (δ : ℝ)) ^ 7 / 4 := by
    have h7 : (3 * (δ : ℝ)) ^ 7 = (3 * (δ : ℝ)) ^ 6 * (3 * δ) := by ring
    rw [h7]
    nlinarith
  rw [hL, hC]
  have prop_fld_1748 : 0 ≤ (3 * (δ : ℝ)) ^ 5 := by positivity
  have h_le_hyp_1826 : 0 ≤ (3 * (δ : ℝ)) ^ 7 := by positivity
  clear hL hC h_ne_zero_hyp_1914
  generalize (3 * (δ : ℝ)) ^ 5 = h_lt_hyp_1872 at *
  generalize (3 * (δ : ℝ)) ^ 7 = h_le_hyp_13770 at *
  have a1 : ε * (h_lt_hyp_1872 * Real.log 2) ≤ h_lt_hyp_1872 * Real.log 2 := by
    nlinarith [mul_nonneg prop_fld_1748 h_log_le_hyp_884.le]
  have a2 : ε * Real.log s ≤ Real.log s := by nlinarith
  have a3 : h_lt_hyp_1872 * Real.log 2 ≤ h_le_hyp_13770 * (7 / 10) := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_2470 h_log_le_hyp_884.le]
  have polynomial_rings_le_lem_1128 : h_le_hyp_13770 * Real.log 2 ≤ h_le_hyp_13770 * (7 / 10) := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (by positivity)
  have e : (1 / 2 + ε) * (h_lt_hyp_1872 * Real.log 2) + (2 * Real.log (10 ^ 4 * (δ : ℝ)) + h_le_hyp_13770 * Real.log 2) / 2 +
      (1 + ε) * Real.log s = h_lt_hyp_1872 * Real.log 2 / 2 + ε * (h_lt_hyp_1872 * Real.log 2) + Real.log (10 ^ 4 * (δ : ℝ)) +
      h_le_hyp_13770 * Real.log 2 / 2 + Real.log s + ε * Real.log s := by ring
  rw [e]
  exact witt_subspace_le_lem_1052 h_lt_hyp_1872 h_le_hyp_13770 (Real.log 2) s (Real.log s) ε _ _ h_le_hyp_1826 a1 a2 a3 polynomial_rings_le_lem_1128 h_lt_hyp_74 h_eq_hyp_6070 h_le_hyp_3996

theorem exp_le_lem_402 (δ r : ℕ) (hδ : 3 ≤ δ) (ε B : ℝ) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ 1) (s : ℝ) (hs : 1 ≤ s)
    (hx hg ld polynomial_rings_eq_lem_3844 : ℝ) (h_diff_hyp_84 : 0 ≤ ld) (h_le_hyp_1812 : 0 ≤ polynomial_rings_eq_lem_3844) (h_le_hyp_14970 : polynomial_rings_eq_lem_3844 ≤ r)
    (h1 : ((δ : ℝ) - 3) * hx + hg ≤ (1 + ε) * (3 * ((δ : ℝ) - 1) ^ 2) * hg +
      polynomial_rings_eq_lem_3844 * ((1 / 2 + ε) * Real.log (2 ^ (3 * δ) ^ 5) + Real.log ((10 ^ 4 * (δ : ℝ)) ^ 2 * 2 ^ (3 * δ) ^ 7) / 2) +
      (1 + ε) * (polynomial_rings_eq_lem_3844 * Real.log s + ld) + B) :
    ((δ : ℝ) - 3) * hx ≤ (3 * ((δ : ℝ) - 1) ^ 2 - 1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * hg +
      (1 + 3 * ((δ : ℝ) - 1) ^ 2 * ε) * ld + (max B 0 + r * (2 * (3 * (δ : ℝ)) ^ 7 + 2 * s)) := by
  have hX := abelian_heights_le_lem_322 δ hδ ε prop_fld_734 s hs
  have h_mem_hyp_2608 : 0 ≤ 2 * (3 * (δ : ℝ)) ^ 7 + 2 * s := by positivity
  have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left hX h_le_hyp_1812
  have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_right h_le_hyp_14970 h_mem_hyp_2608
  have h_abs_le_hyp_62 : (3 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hsq : (1 : ℝ) ≤ 3 * ((δ : ℝ) - 1) ^ 2 := by nlinarith
  have matrix_linear_ne_zero_lem_334 : ε * ld ≤ 3 * ((δ : ℝ) - 1) ^ 2 * ε * ld := by
    have := mul_le_mul_of_nonneg_right hsq (mul_nonneg hε0 h_diff_hyp_84)
    linarith
  have core_arithmetic_exists_lem_1208 : B ≤ max B 0 := le_max_left _ _
  ring_nf at h1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 ⊢
  linarith

end Arithmetic2.MilnorWood.PolynomialRingsNs482.WittSubspaceNs1012
