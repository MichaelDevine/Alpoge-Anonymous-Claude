import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module Arithmetic2.AllDegreesForm
open AbcStatement (ht)
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2)
open scoped nonZeroDivisors

namespace WittSubspaceNs1024

variable {F : Type} [Field F] [NumberField F]

theorem log_le_of_inf_place_lem_30 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ v : InfinitePlace F, v (x : F) ≤ B) :
    logHeightFinrankDef_2 x ≤ Real.log B := by
  unfold logHeightFinrankDef_2
  refine Real.log_le_log (by positivity) (max_le hB ?_)
  rw [house, pi_norm_le_iff_of_nonneg (by linarith)]
  intro φ
  rw [canonicalEmbedding.apply_at]
  simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem fin_place_ideal_le_lem (w : FinitePlace F) (t : 𝓞 F) : w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

def IsWittSubspaceExistsPred242 {φ : Type} (x : φ → F) : Option φ → F := fun i => i.elim 1 x

theorem witt_subspace_exists_lem_80 {φ : Type} [Fintype φ] (x : φ → F) :
    ∃ (n : ℕ) (y : Option φ → 𝓞 F), n ≠ 0 ∧ ∀ i, (y i : F) = n * IsWittSubspaceExistsPred242 x i := by
  classical
  choose m hm _ hmi using fun f => exists_nat_le_mulHeight₁ (x f)
  have log_height_abs_le_lem : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := (k : ℤ)))
  have hint : ∀ i, IsIntegral ℤ (((∏ f, m f : ℕ) : F) * IsWittSubspaceExistsPred242 x i) := by
    intro i
    rcases i with _ | f
    · simpa [IsWittSubspaceExistsPred242] using log_height_abs_le_lem (∏ f, m f)
    · have hsplit : ((∏ f, m f : ℕ) : F) * IsWittSubspaceExistsPred242 x (some f) =
          ((∏ g ∈ Finset.univ.erase f, m g : ℕ) : F) * (m f * x f) := by
        rw [← Finset.mul_prod_erase Finset.univ m (Finset.mem_univ f)]
        simp only [IsWittSubspaceExistsPred242, Option.elim, Nat.cast_mul]
        ring
      rw [hsplit]
      exact (log_height_abs_le_lem _).mul (hmi f)
  exact ⟨∏ f, m f, fun i => ⟨_, hint i⟩,
    Finset.prod_ne_zero_iff.mpr fun f _ => hm f, fun i => rfl⟩

theorem prod_le_lem_150 {φ : Type} [Fintype φ] (x : φ → F) :
    Height.mulHeight (IsWittSubspaceExistsPred242 x) ≤ ∏ f, Height.mulHeight₁ (x f) := by
  classical
  have hx : ∀ f, (![x f, 1] : Fin 2 → F) ≠ 0 := fun f h => by simpa using congrFun h 1
  rw [Finset.prod_congr rfl fun f _ => Height.mulHeight₁_eq_mulHeight (x f),
      ← Height.mulHeight_fun_prod_eq hx]
  let IsCoreArithmeticExistsPred526 : Option φ → φ → Fin 2 := fun i => i.elim (fun _ => 1) fun f g => if g = f then 0 else 1
  have : IsWittSubspaceExistsPred242 x = (fun I : φ → Fin 2 => ∏ a, (![x a, 1] : Fin 2 → F) (I a)) ∘ IsCoreArithmeticExistsPred526 := by
    funext i
    rcases i with _ | f
    · simp [IsWittSubspaceExistsPred242, IsCoreArithmeticExistsPred526]
    · simp only [IsWittSubspaceExistsPred242, Option.elim, Function.comp, IsCoreArithmeticExistsPred526]
      rw [Finset.prod_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
      simp
  rw [this]
  exact Height.mulHeight_comp_le _ _

theorem inf_place_eq_of_ideal_norm_ideal_lem {φ : Type} [Fintype φ] (x : φ → F) : ∃ K : FractionalIdeal (𝓞 F)⁰ F,
    K ≠ 0 ∧ 1 ∈ K ∧
    (∀ f, x f ∈ K) ∧ (∀ k ∈ K, ∃ a : Option φ → 𝓞 F, k = a none + ∑ f, (a (some f) : F) * x f) ∧
    1 ≤ ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) ∧
    ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) * ∏ v : InfinitePlace F,
        (⨆ i, v (IsWittSubspaceExistsPred242 x i)) ^ v.mult =
      Height.mulHeight (IsWittSubspaceExistsPred242 x) := by
  classical
  obtain ⟨n, y, hn, hy⟩ := witt_subspace_exists_lem_80 x
  have h_ne_zero_hyp_980 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h_ne_zero_hyp_1830 : (fun i => (y i : F)) ≠ 0 :=
      fun h => h_ne_zero_hyp_980 (by simpa [hy, IsWittSubspaceExistsPred242] using congrFun h none)
  have hy_ne : y ≠ 0 := fun h => h_ne_zero_hyp_1830 (by funext i; simp [h])
  set S := Ideal.span (Set.range y) with h_step_hyp_43226
  have hy0 : y none = (n : 𝓞 F) := RingOfIntegers.ext (by rw [hy]; simp [IsWittSubspaceExistsPred242])
  have hnS : (n : 𝓞 F) ∈ S := hy0 ▸ Ideal.subset_span ⟨none, rfl⟩
  have hS : S ≠ ⊥ := fun h => h_ne_zero_hyp_980 (by
    have h0 : (n : 𝓞 F) = 0 := by simpa [h] using hnS
    simpa using congrArg (fun t : 𝓞 F => (t : F)) h0)
  set K : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (S : FractionalIdeal (𝓞 F)⁰ F)
    with h_step_hyp_26958
  have hmem : ∀ k, k ∈ K ↔ ∃ t ∈ S, k = (n : F)⁻¹ * algebraMap (𝓞 F) F t := by
    intro k
    rw [h_step_hyp_26958, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨t, ht, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FractionalIdeal.mem_coeIdeal _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have h_lt_hyp_2038 : 0 < Ideal.absNorm S := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have h_le_hyp_13786 : Ideal.absNorm S ≤ n ^ finrank ℚ F := by
    rw [← RingOfIntegers.rank, ← Ideal.absNorm_span_natCast]
    refine Nat.le_of_dvd ?_ (Ideal.absNorm_dvd_absNorm_of_le
        (Ideal.span_le.mpr (by simpa using hnS)))
    rw [Ideal.absNorm_span_natCast]
    positivity
  have hK : FractionalIdeal.absNorm K = ((n : ℚ)⁻¹) ^ finrank ℚ F * Ideal.absNorm S := by
    have h1 : ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) := by simp
    rw [h_step_hyp_26958, map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F),
        FractionalIdeal.coeIdeal_absNorm, h1,
      Algebra.norm_algebraMap, abs_of_nonneg (by positivity)]
  have h_ideal_norm_ideal_eq_hyp_2 : ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) =
      (n : ℝ) ^ finrank ℚ F / Ideal.absNorm S := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [map_inv₀, hK]
    push_cast
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_hyp_26958]
    exact mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero h_ne_zero_hyp_980))
      (FractionalIdeal.coeIdeal_ne_zero.mpr hS)
  · exact (hmem 1).mpr ⟨_, hnS, by simp [h_ne_zero_hyp_980]⟩
  · intro f
    refine (hmem _).mpr ⟨y (some f), Ideal.subset_span ⟨some f, rfl⟩, ?_⟩
    rw [← RingOfIntegers.coe_eq_algebraMap, hy]
    simp [IsWittSubspaceExistsPred242, h_ne_zero_hyp_980]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := (hmem k).mp hk
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ht
    refine ⟨c, ?_⟩
    rw [map_sum]
    simp only [map_mul]
    simp only [← RingOfIntegers.coe_eq_algebraMap, hy, Fintype.sum_option, IsWittSubspaceExistsPred242, Option.elim]
    field_simp
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  · rw [h_ideal_norm_ideal_eq_hyp_2, le_div_iff₀ (by exact_mod_cast h_lt_hyp_2038), one_mul]
    exact_mod_cast h_le_hyp_13786
  · have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy_ne
    have h_eq_hyp_9734 : (n : F) • IsWittSubspaceExistsPred242 x = fun i => ((y i : 𝓞 F) : F) := funext fun i => by simp [hy]
    rw [← Height.mulHeight_smul_eq_mulHeight (IsWittSubspaceExistsPred242 x) h_ne_zero_hyp_980, h_eq_hyp_9734, NumberField.mulHeight_eq h_ne_zero_hyp_1830]
    have hsup : ∀ v : InfinitePlace F, (⨆ i, v (y i : F)) = n * ⨆ i, v (IsWittSubspaceExistsPred242 x i) := by
      intro v
      simp_rw [hy, map_mul]
      rw [Real.mul_iSup_of_nonneg (by positivity)]
      simp
    simp_rw [hsup, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_ideal_norm_ideal_eq_hyp_2]
    have hSR : (0 : ℝ) < Ideal.absNorm S := by exact_mod_cast h_lt_hyp_2038
    have h_prod_hyp_16 : ∏ᶠ v : FinitePlace F, ⨆ i, v (y i : F) = (Ideal.absNorm S : ℝ)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right hfin
    rw [h_prod_hyp_16]
    field_simp

theorem finrank_log_eq_lem_12 : Real.log (finrankExpDef_4 F) =
    Real.log 2 + 2 * Real.log (finrank ℚ F) + discrFinrankLogDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExpDef_4, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F := by
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem finrank_log_le_lem_40 : 1 + Real.log (finrank ℚ F) + discrFinrankLogDef_4 F ≤ finrankLogDef_14 F := le_rfl

theorem finrank_lt_lem_68 : 0 < finrankExpDef_4 F := by
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finrankExpDef_4]
  positivity

theorem exp_lt_lem_8 : (9 : ℝ) < Real.exp 3 ∧ (36 : ℝ) < Real.exp 4 := by
  have he := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h3, h4]
  constructor <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 3,
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 4]

theorem log_le_lem_102 : Real.log (9 * finrankExpDef_4 F ^ 2) ≤ 4 * finrankLogDef_14 F := by
  have hc := finrank_lt_lem_68 (F := F)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, finrank_log_eq_lem_12]
  have h_eq_hyp_8478 : Real.log 9 + 2 * Real.log 2 < 4 := by
    rw [show Real.log 9 + 2 * Real.log 2 = Real.log 36 by
      rw [show (36 : ℝ) = 9 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
                                         Real.log_pow]; push_cast; ring]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_8.2
  have := finrank_log_le_lem_40 (F := F)
  push_cast
  linarith [log_le_lem_1510 (F := F)]

theorem log_le_lem_584 (k : ℕ) : Real.log ((9 + k) * finrankExpDef_4 F) ≤ (k + 5) * finrankLogDef_14 F := by
  have hc := finrank_lt_lem_68 (F := F)
  rw [Real.log_mul (by positivity) hc.ne', finrank_log_eq_lem_12]
  have hk : Real.log (9 + k) ≤ Real.log 9 + k := by
    calc Real.log (9 + k) ≤ Real.log (9 * (1 + k)) :=
          Real.log_le_log (by positivity) (by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
      _ = Real.log 9 + Real.log (1 + k) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log 9 + k := by linarith [Real.log_le_sub_one_of_pos
                                 (by positivity : (0 : ℝ) < 1 + k)]
  have h_eq_hyp_32 : Real.log 9 < 3 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_lt_lem_8.1
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hE := finrank_log_le_lem_40 (F := F)
  have val_fld_2826 : 1 ≤ finrankLogDef_14 F := by
    linarith [Real.log_natCast_nonneg (finrank ℚ F), log_le_lem_1510 (F := F)]
  have : (k : ℝ) + 3 ≤ (k + 3) * finrankLogDef_14 F := by nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  linarith [log_le_lem_1510 (F := F)]

theorem inf_place_sum_le_lem (v : InfinitePlace F) (a b : F) : v (a - b) ≤ v a + v b := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _

theorem inf_place_sum_le_lem_2 {φ : Type} [Fintype φ] (v : InfinitePlace F) (z : φ → F) : v (∑ f, z f) ≤ ∑ f,
    v (z f) := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sum]
  exact norm_sum_le _ _

theorem finrank_le_lem_290 : 1 ≤ finrankExpDef_4 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp log_le_lem_1510
  rw [finrankExpDef_4]
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem finrank_exp_sum_eq_lem {φ : Type} [Fintype φ] (x : φ → F) :
    ∏ f, Height.mulHeight₁ (x f) = Real.exp (finrank ℚ F * ∑ f, ht (x f)) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [AbcStatement.ht, mul_div_cancel₀ _ hd, Height.logHeight₁_eq_log_mulHeight₁,
      Real.exp_log (Height.mulHeight₁_pos _)]

theorem log_height_le_lem_88 (x : F) : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end WittSubspaceNs1024

open WittSubspaceNs1024 in
theorem witt_subspace_eq_lem_2742 : WittSubspaceNs1024 := by
  intro hcover h_step_hyp_48842 F _ _ φ _ x
  classical
  obtain ⟨K, hK0, h1K, hxK, hrep, hN1, h_eq_zero_hyp_4⟩ := inf_place_eq_of_ideal_norm_ideal_lem x
  set MatrixLinearNs1992 : ℝ := ((FractionalIdeal.absNorm K⁻¹ : ℚ) : ℝ) with h_step_hyp_47130
  set H := ∑ f, ht (x f) with h_step_hyp_47006
  set c := finrankExpDef_4 F with h_step_hyp_53444
  set m : InfinitePlace F → ℝ := fun v => ⨆ i, v (IsWittSubspaceExistsPred242 x i) with h_step_hyp_22828
  have hc : 0 < c := finrank_lt_lem_68
  have hd : 0 < finrank ℚ F := finrank_pos
  have h_ne_zero_hyp_280 : 0 ≤ H := Finset.sum_nonneg fun f _ => log_height_le_lem_88 (x f)
  have hm1 : ∀ v, 1 ≤ m v := fun v => Finite.le_ciSup_of_le none (by simp [IsWittSubspaceExistsPred242])
  have h_step_hyp_62116 : ∀ v f, v (x f) ≤ m v := fun v f => Finite.le_ciSup_of_le (some f) le_rfl
  have hP1 : 1 ≤ ∏ v : InfinitePlace F, m v ^ v.mult := by
    exact Finset.one_le_prod₀ fun v _ => one_le_pow₀ (hm1 v)
  have h_prod_hyp_6 : MatrixLinearNs1992 * ∏ v : InfinitePlace F, m v ^ v.mult ≤ Real.exp (finrank ℚ F * H) := by
    rw [h_eq_zero_hyp_4, ← finrank_exp_sum_eq_lem]
    exact prod_le_lem_150 x
  have h_le_hyp_7744 : 0 ≤ MatrixLinearNs1992 := by linarith
  have h_exp_le_hyp_28 : MatrixLinearNs1992 ≤ Real.exp (finrank ℚ F * H) := le_trans (le_mul_of_one_le_right h_le_hyp_7744 hP1) h_prod_hyp_6
  set s : ℝ := MatrixLinearNs1992 ^ ((finrank ℚ F : ℝ)⁻¹) with h_step_hyp_2560
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1 (by positivity)
  have h_exp_le_hyp_142 : s ≤ Real.exp H := by
    calc s ≤ Real.exp (finrank ℚ F * H) ^ ((finrank ℚ F : ℝ)⁻¹) :=
          Real.rpow_le_rpow h_le_hyp_7744 h_exp_le_hyp_28 (by positivity)
      _ = Real.exp H := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have h_prod_hyp_30 : ∏ _v : InfinitePlace F, s ^ _v.mult = MatrixLinearNs1992 := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, h_step_hyp_2560,
        Real.rpow_inv_natCast_pow h_le_hyp_7744 hd.ne']
  have hI0 : K⁻¹ ≠ 0 := inv_ne_zero hK0
  have hI : ∀ z ∈ K⁻¹, ∀ k ∈ K, ∃ t : 𝓞 F, (t : F) = z * k := fun z hz k hk => by
    obtain ⟨t, ht⟩ := (FractionalIdeal.mem_one_iff _).mp
        ((FractionalIdeal.mem_inv_iff hK0).mp hz k hk)
    exact ⟨t, ht⟩
  obtain ⟨u, h_mem_hyp_2442, hu⟩ := h_step_hyp_48842 F K⁻¹ (fun _ => s) hI0 (fun _ => by positivity) h_prod_hyp_30.symm.le
  obtain ⟨U, hU⟩ := hI u h_mem_hyp_2442 1 h1K
  rw [mul_one] at hU
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h_le_hyp_6554 : U ≠ 0 := by
    rintro rfl
    have := (hu v₀).1
    simp only [← hU, map_zero] at this
    nlinarith
  have h_ne_zero_hyp_1504 : (U : F) ≠ 0 := by exact_mod_cast h_le_hyp_6554
  have h_lt_hyp_1466 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr h_ne_zero_hyp_1504) hK0
  have h_ideal_norm_ideal_ne_zero_hyp_6 : FractionalIdeal.absNorm K ≠ 0 := by rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
  have h_ideal_norm_ideal_hyp_4 : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (U : F) * K) :
      ℚ) : ℝ) ≤
      ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
    have h_step_hyp_10766 : MatrixLinearNs1992 = (((FractionalIdeal.absNorm K : ℚ) : ℝ))⁻¹ := by
      rw [h_step_hyp_47130, map_inv₀]; push_cast; rfl
    have h_ideal_norm_ideal_lt_hyp_12 : (0 : ℝ) < ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
      have := FractionalIdeal.absNorm_nonneg K
      exact_mod_cast lt_of_le_of_ne this (Ne.symm h_ideal_norm_ideal_ne_zero_hyp_6)
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 F), Rat.cast_mul,
        ← InfinitePlace.prod_eq_abs_norm]
    calc (∏ v : InfinitePlace F, v (U : F) ^ v.mult) * ((FractionalIdeal.absNorm K : ℚ) : ℝ)
        ≤ (∏ v : InfinitePlace F, (3 * c * s) ^ v.mult) *
            ((FractionalIdeal.absNorm K : ℚ) : ℝ) := by
          gcongr with v
          rw [hU]
          exact (hu v).2
      _ = ∏ v : InfinitePlace F, (3 * c) ^ v.mult := by
          simp_rw [mul_pow (3 * c) s]
          rw [Finset.prod_mul_distrib, h_prod_hyp_30, h_step_hyp_10766, mul_assoc, inv_mul_cancel₀ h_ideal_norm_ideal_lt_hyp_12.ne', mul_one]
  obtain ⟨Mf, h_matrix_hyp_10, hM⟩ := h_step_hyp_48842 F _ (fun _ => 3 * c) h_lt_hyp_1466 (fun _ => by positivity) h_ideal_norm_ideal_hyp_4
  obtain ⟨k, h_le_hyp_14978, rfl⟩ := FractionalIdeal.mem_singleton_mul.mp h_matrix_hyp_10
  obtain ⟨M, hMk⟩ := hI u h_mem_hyp_2442 k h_le_hyp_14978
  rw [← hU] at hMk
  obtain ⟨a, rfl⟩ := hrep k h_le_hyp_14978
  set N : InfinitePlace F → ℝ := fun v => Real.exp H / m v with h_step_hyp_57466
  have h_le_hyp_1950 : ∀ v, 0 < N v := fun v => div_pos (Real.exp_pos _) (by linarith [hm1 v])
  have h_prod_le_hyp_6 : MatrixLinearNs1992 ≤ ∏ v : InfinitePlace F, N v ^ v.mult := by
    have hP0 : 0 < ∏ v : InfinitePlace F, m v ^ v.mult := by linarith
    simp_rw [h_step_hyp_57466, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
        ← Real.exp_nat_mul,
      le_div_iff₀ hP0]
    exact h_prod_hyp_6
  choose core_arithmetic_eq_lem_4108 h_step_hyp_61640 huf using fun f => hcover F K⁻¹ N hI0 h_le_hyp_1950 h_prod_le_hyp_6
      (mixedEmbedding F (a (some f) : F))
  choose t₀ ht₀ using fun f => hI (core_arithmetic_eq_lem_4108 f) (h_step_hyp_61640 f) 1 h1K
  choose t ht using fun f => hI (core_arithmetic_eq_lem_4108 f) (h_step_hyp_61640 f) (x f) (hxK f)
  set g : φ → 𝓞 F := fun f => a (some f) - t₀ f with h_step_hyp_50890
  set μ : 𝓞 F := a none + ∑ f, t f with h_step_hyp_50600
  have hg : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ c * N v := by
    intro v f
    have := huf f v
    rw [← map_sub, mixedEmbedding.normAtPlace_apply] at this
    simpa [h_step_hyp_50890, ht₀] using this
  have hgx : ∀ (v : InfinitePlace F) f, v ((g f : F) * x f) ≤ c * Real.exp H := by
    intro v f
    rw [map_mul]
    calc v (g f : F) * v (x f) ≤ c * N v * m v :=
          mul_le_mul (hg v f) (h_step_hyp_62116 v f) (by positivity) (mul_pos hc (h_le_hyp_1950 v)).le
      _ = c * Real.exp H := by
          rw [h_step_hyp_57466]
          field_simp [(by linarith [hm1 v] : m v ≠ 0)]
  have heq : (M : F) = U * (∑ f, (g f : F) * x f + μ) := by
    rw [hMk, h_step_hyp_50600, h_step_hyp_50890]
    push_cast
    simp only [sub_mul, Finset.sum_sub_distrib, ht₀, ht, mul_one]
    ring
  have hu' : ∀ v : InfinitePlace F, c * s ≤ v (U : F) ∧ v (U : F) ≤ 3 * c * s := fun v => hU ▸ hu v
  have hM' : ∀ v : InfinitePlace F, c * (3 * c) ≤ v (M : F) ∧ v (M : F) ≤ 3 * c * (3 * c) :=
      fun v => hMk ▸ hM v
  have hc1 : 1 ≤ c := finrank_le_lem_290
  have heH : 1 ≤ Real.exp H := Real.one_le_exp h_ne_zero_hyp_280
  set B : ℝ := (9 + Fintype.card φ) * c * Real.exp H with h_step_hyp_21066
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ 9 + Fintype.card φ := by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
    rw [h_step_hyp_21066]
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have h_log_le_hyp_1030 : Real.log B ≤ H + (Fintype.card φ + 5) * finrankLogDef_14 F := by
    rw [h_step_hyp_21066, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    linarith [log_le_lem_584 (F := F) (Fintype.card φ)]
  have h_eq_hyp_5226 : c * Real.exp H ≤ B := by
    rw [h_step_hyp_21066, mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
        (by linarith [(Fintype.card φ).cast_nonneg (α := ℝ)])
  have h_step_hyp_6948 : ∀ v : InfinitePlace F, v (U : F) ≤ B := fun v => by
    rw [h_step_hyp_21066]
    calc v (U : F) ≤ 3 * c * s := (hu' v).2
      _ ≤ 3 * c * Real.exp H := by gcongr
      _ ≤ _ := by gcongr; linarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  have hgB : ∀ (v : InfinitePlace F) f, v (g f : F) ≤ B := fun v f => by
    refine (hg v f).trans (le_trans ?_ h_eq_hyp_5226)
    rw [h_step_hyp_57466]
    exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (hm1 v)) hc.le
  have hμB : ∀ v : InfinitePlace F, v (μ : F) ≤ B := fun v => by
    have hμ : (μ : F) = M / U - ∑ f, (g f : F) * x f := by
      rw [heq]
      field_simp
      ring
    have hvU : 0 < v (U : F) := by nlinarith [(hu' v).1]
    calc v (μ : F) ≤ v ((M : F) / U) + v (∑ f, (g f : F) * x f) := by
          rw [hμ]; exact inf_place_sum_le_lem _ _ _
      _ ≤ 9 * c + Fintype.card φ * (c * Real.exp H) := by
        gcongr
        · rw [map_div₀, div_le_iff₀ hvU]
          nlinarith [(hu' v).1, (hM' v).2]
        · calc v (∑ f, (g f : F) * x f) ≤ ∑ f, v ((g f : F) * x f) := inf_place_sum_le_lem_2 _ _
            _ ≤ ∑ _f : φ, c * Real.exp H := Finset.sum_le_sum fun f _ => hgx v f
            _ = _ := by simp
      _ ≤ B := by
        rw [h_step_hyp_21066]
        nlinarith [(Fintype.card φ).cast_nonneg (α := ℝ)]
  refine ⟨g, U, M, μ, h_le_hyp_6554, ?_, ?_, ?_, heq, ?_⟩
  · rintro rfl
    have := (hM' v₀).1
    simp only [map_zero] at this
    nlinarith
  · refine (log_le_of_inf_place_lem_30 (B := 9 * c ^ 2) (by nlinarith) fun v => ?_).trans log_le_lem_102
    nlinarith [(hM' v).2]
  · intro z hz
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hz
    refine le_trans (log_le_of_inf_place_lem_30 hB1 fun v => ?_) h_log_le_hyp_1030
    rcases hz with rfl | rfl | ⟨f, rfl⟩
    · exact h_step_hyp_6948 v
    · exact hμB v
    · exact hgB v f
  · intro w f
    obtain ⟨r, hr⟩ := hI u h_mem_hyp_2442 (x f) (hxK f)
    rw [hU, ← hr]
    exact fin_place_ideal_le_lem w r

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
