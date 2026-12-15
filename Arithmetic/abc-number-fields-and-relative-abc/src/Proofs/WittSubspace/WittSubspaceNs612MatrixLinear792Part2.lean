import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2
import Proofs.WittSubspace.WittSubspaceNs20FinPlaceIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.WittSubspaceNs488 Arithmetic2.WittSubspaceNs488.WittSubspaceNs20
open scoped nonZeroDivisors

namespace WittSubspaceNs222

variable {F : Type} {ζ : Type} [Fintype ζ]

def matrixLinearDef_792 (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem prod_le_lem_20 (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem witt_subspace_le_lem_584 (f : F → ℝ) (z : ζ → F) : 1 ≤ matrixLinearDef_792 f z := prod_le_lem_20 _ f z

theorem witt_subspace_le_lem_516 (f : F → ℝ) (z : ζ → F) : 0 < matrixLinearDef_792 f z := one_pos.trans_le (witt_subspace_le_lem_584 f z)

theorem witt_subspace_le_lem_376 (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ matrixLinearDef_792 f z := by
  classical
  rw [matrixLinearDef_792, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (prod_le_lem_20 _ f z)

theorem log_sum_eq_lem_32 {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : matrixLinearDef_792 f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_sum_le_lem_110 (f : F → ℝ) (z : ζ → F) : Real.log (matrixLinearDef_792 f z) = ∑ i,
    Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem fin_place_log_abs_eq_lem {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def combinatoricsGraphDef_18 (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem fin_place_abs_eq_lem_2 {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem witt_subspace_eq_of_fin_place_lem_64 (z : ζ → F) (v : FinitePlace F) :
    finPlaceIdealNormIdealDef_8 v ^ combinatoricsGraphDef_18 z v = matrixLinearDef_792 v z := by
  rw [combinatoricsGraphDef_18, ← Finset.prod_pow_eq_pow_sum, matrixLinearDef_792]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [fin_place_abs_eq_lem_2 (WittSubspaceNs808.prime_spectrum_ideal_lt_of_fin_place_lem v), ← WittSubspaceNs808.ideal_norm_ideal_eq_of_fin_place_lem_2 v hz]

theorem witt_subspace_eq_zero_of_fin_place_lem {z : ζ → F} {v : FinitePlace F} (h : matrixLinearDef_792 v z = 1) :
    combinatoricsGraphDef_18 z v = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have := one_lt_pow₀ (WittSubspaceNs808.prime_spectrum_ideal_lt_of_fin_place_lem v) coeff_ne_zero_of_val_lem
  rw [witt_subspace_eq_of_fin_place_lem_64, h] at this
  exact lt_irrefl _ this

theorem fin_place_abs_le_lem (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v core_arithmetic_eq_lem_15176 => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at core_arithmetic_eq_lem_15176
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v core_arithmetic_eq_lem_15176 => ne_of_gt core_arithmetic_eq_lem_15176
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v core_arithmetic_eq_lem_15176 i => ?_⟩
  by_contra h
  exact core_arithmetic_eq_lem_15176 ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem ideal_abs_mem_of_fin_place_lem {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [WittSubspaceNs808.prime_spectrum_ideal_le_lem one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have core_arithmetic_eq_lem_15176 := h (FinitePlace.mk v)
    rw [WittSubspaceNs808.ideal_norm_ideal_eq_of_fin_place_lem_2 _ hx, FinitePlace.maximalIdeal_mk] at core_arithmetic_eq_lem_15176
    by_contra hlt
    have := one_lt_zpow₀ (WittSubspaceNs808.prime_spectrum_ideal_lt_of_fin_place_lem (FinitePlace.mk v))
        (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem inf_place_exp_le_lem_6 {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_le_lem_32 {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) :
    logHeightFinrankDef_2 x ≤ ν := by
  rw [logHeightFinrankDef_2, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos)
      (max_le (Real.one_le_exp hν) (inf_place_exp_le_lem_6 (Real.exp_pos ν).le h))

theorem witt_subspace_exists_of_inf_place_fin_place_lem_2 {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * matrixLinearDef_792 v z ≤ 1) {u : F} (hu : u ∈ I)
    (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * matrixLinearDef_792 w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ logHeightFinrankDef_2 n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧
        logHeightFinrankDef_2 (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (witt_subspace_le_lem_584 v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := ideal_abs_mem_of_fin_place_lem hfin
  have h_prod_hyp_16 : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (witt_subspace_le_lem_376 v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => ideal_abs_mem_of_fin_place_lem (h_prod_hyp_16 i)
  refine ⟨n, m, ?_, hn, log_le_lem_32 hν fun w => ?_, fun i => ⟨by rw [hm, hn], log_le_lem_32 hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (witt_subspace_le_lem_584 w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (witt_subspace_le_lem_376 w z i) (by positivity)).trans (hw w)

theorem core_arithmetic_exists_lem_1188 (hB : InfPlaceIdealNormIdealStruct18) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      finrankExpDef_4 F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * finrankExpDef_4 F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem witt_subspace_ne_zero_of_inf_place_lem_2 {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem inf_place_log_prop_of_finrank_lem (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (matrixLinearDef_792 w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (matrixLinearDef_792 w z) := by
  have h_step_hyp_6248 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← h_step_hyp_6248, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem exp_le_of_inf_place_log_lem {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (matrixLinearDef_792 w z))) (hc : c ≤ ν - Real.log M) : x * matrixLinearDef_792 w z ≤
        Real.exp ν := by
  have he := witt_subspace_le_lem_516 w z
  calc x * matrixLinearDef_792 w z ≤ M * Real.exp (c - Real.log (matrixLinearDef_792 w z)) * matrixLinearDef_792 w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem log_le_lem_1510 : 0 ≤ discrFinrankLogDef_4 F := by
  rw [discrFinrankLogDef_4]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_le_lem_1522 : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem finrank_lt_lem_68 : 0 < finrankExpDef_4 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [finrankExpDef_4]
  positivity

theorem finrank_log_le_lem_34 : Real.log (3 * finrankExpDef_4 F) ≤ 2 * finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := log_le_lem_1510 (F := F)
  have core_arithmetic_exists_lem_828 : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * finrankExpDef_4 F) = Real.log 6 + 2 * Real.log
      (finrank ℚ F) + discrFinrankLogDef_4 F := by
    rw [finrankExpDef_4, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (discrFinrankLogDef_4 F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by norm_num) (pow_ne_zero 2 core_arithmetic_exists_lem_828),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, finrankLogDef_14]
  nlinarith [log_le_lem_1522, mul_nonneg hl hr]

end WittSubspaceNs222

open WittSubspaceNs222 in
theorem witt_subspace_eq_lem_350 : WittSubspaceNs222 := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := fin_place_abs_le_lem z
  have h_step_hyp_41356 : ∀ v ∉ T, matrixLinearDef_792 (⇑v) z = 1 := fun v core_arithmetic_eq_lem_15176 => log_sum_eq_lem_32 (hT v core_arithmetic_eq_lem_15176)
  have hsupp : (Function.support fun v : FinitePlace F => (combinatoricsGraphDef_18 z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    exact core_arithmetic_eq_lem_15176 (by simp [witt_subspace_eq_zero_of_fin_place_lem (h_step_hyp_41356 v h)])
  obtain ⟨I, h_iff_hyp_42, h_step_hyp_58800⟩ := ideal_eq_lem_370 F (fun v => (combinatoricsGraphDef_18 z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * matrixLinearDef_792 v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ finPlaceIdealNormIdealDef_8 v ^ (-(combinatoricsGraphDef_18 z v : ℤ)) := (h_iff_hyp_42 a).1 ha v
    rw [zpow_neg, zpow_natCast, witt_subspace_eq_of_fin_place_lem_64] at h
    calc v a * matrixLinearDef_792 v z ≤ (matrixLinearDef_792 v z)⁻¹ * matrixLinearDef_792 v z :=
          mul_le_mul_of_nonneg_right h (witt_subspace_le_lem_516 _ _).le
      _ = 1 := inv_mul_cancel₀ (witt_subspace_le_lem_516 _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) :
      ℝ) := ⟨_, rfl⟩
  have h_ne_zero_hyp_1368 : 0 < A := by rw [hA, h_step_hyp_58800]; exact Real.exp_pos _
  have h_log_le_hyp_1004 : Real.log A = ∑ v ∈ T, Real.log (matrixLinearDef_792 v z) := by
    rw [hA, h_step_hyp_58800, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, witt_subspace_eq_of_fin_place_lem_64]
    · intro v core_arithmetic_eq_lem_15176
      by_contra h
      exact core_arithmetic_eq_lem_15176 (by simp [witt_subspace_eq_zero_of_fin_place_lem (h_step_hyp_41356 v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (matrixLinearDef_792 w z) :=
      ⟨_, rfl⟩
  have h_le_hyp_3772 : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [h_log_le_hyp_1004, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T,
        Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => fin_place_log_abs_eq_lem (by positivity)
      · intro v core_arithmetic_eq_lem_15176
        by_contra h
        exact core_arithmetic_eq_lem_15176 (by
          show (v (z i)).posLog = 0
          rw [fin_place_log_abs_eq_lem (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [fin_place_log_abs_eq_lem (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_sum_le_lem_110, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < finrankExpDef_4 F := finrank_lt_lem_68
  have h3μ : 0 < 3 * finrankExpDef_4 F := by positivity
  have hcov := finrank_log_le_lem_34 (F := F)
  have h_step_hyp_15192 : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * finrankExpDef_4 F)) := by
    rw [← h_le_hyp_3772]
    have hsum : ∑ i, AbcStatement.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcStatement.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * finrankExpDef_4 F) := by
      linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have h_lt_hyp_468 : 0 ≤ ν := by
    have hfe : 0 ≤ finrankLogDef_14 F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤
          finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [finrankLogDef_14]
      linarith [log_le_lem_1510 (F := F)]
    have h_eq_hyp_7622 : 0 ≤ ∑ i, AbcStatement.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have h_log_le_hyp_584 : c₀ ≤ ν - Real.log (3 * finrankExpDef_4 F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have h_sum_hyp_138 : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (matrixLinearDef_792 w z)) = Real.log A := by
    rw [inf_place_log_prop_of_finrank_lem, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, h_step_hyp_49846, h_ne_zero_hyp_810⟩ := core_arithmetic_exists_lem_1188 hB I (fun w => c₀ - Real.log (matrixLinearDef_792 w z))
    (by rw [← hA, h_sum_hyp_138, Real.exp_log h_ne_zero_hyp_1368])
  have h_ne_zero_hyp_1734 : u₀ ≠ 0 := witt_subspace_ne_zero_of_inf_place_lem_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (h_ne_zero_hyp_810 w).1
  obtain ⟨n₀, m₀, h_step_hyp_60524, hn₀, hl₀, hm₀⟩ := witt_subspace_exists_of_inf_place_fin_place_lem_2 hmem h_step_hyp_49846 h_ne_zero_hyp_1734 h_lt_hyp_468 fun w =>
    exp_le_of_inf_place_log_lem h3μ (h_ne_zero_hyp_810 w).2 h_log_le_hyp_584
  obtain ⟨u₁, h_step_hyp_24336, hu₁⟩ := core_arithmetic_exists_lem_1188 hB I
      (fun w => ν - Real.log (3 * finrankExpDef_4 F) - Real.log (matrixLinearDef_792 w z))
    (by
      rw [← hA, inf_place_log_prop_of_finrank_lem, ← hP, ← Real.exp_log h_ne_zero_hyp_1368]
      exact Real.exp_le_exp.2 (by linarith))
  have h_ne_zero_hyp_568 : u₁ ≠ 0 := witt_subspace_ne_zero_of_inf_place_lem_2 (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, h_lt_hyp_188, hn₁, hl₁, hm₁⟩ := witt_subspace_exists_of_inf_place_fin_place_lem_2 hmem h_step_hyp_24336 h_ne_zero_hyp_568 h_lt_hyp_468 fun w =>
    exp_le_of_inf_place_log_lem h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨h_step_hyp_60524, hl₀, hm₀⟩
    · exact ⟨h_lt_hyp_188, hl₁, hm₁⟩
  · intro v core_arithmetic_eq_lem_15176
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [log_sum_eq_lem_32 core_arithmetic_eq_lem_15176, Real.log_one, sub_zero] at h
    have hpos : 0 < finrankExpDef_4 F * Real.exp (ν - Real.log (3 * finrankExpDef_4 F)) :=
        mul_pos hμ0 (Real.exp_pos _)
    have diff_on_diff_exists_lem_8 := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_mul (by norm_num) hμ0.ne'] at diff_on_diff_exists_lem_8
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans
        log_le_lem_1522
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr h_ne_zero_hyp_1734
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U =
        T ∪ S ∪ (FinitePlace.hasFiniteMulSupport h_ne_zero_hyp_1734).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]
    have hTU : T ⊆ U := by rw [hU]; intro v core_arithmetic_eq_lem_15176; simp [core_arithmetic_eq_lem_15176]
    have mvpoly_poly_tot_deg_le_lem_206 : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one h_ne_zero_hyp_1734
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v core_arithmetic_eq_lem_15176 => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 core_arithmetic_eq_lem_15176)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_1734).ne')
              (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_1734).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have h_log_sum_mem_hyp_12 : ∑ v ∈ U, Real.log (matrixLinearDef_792 v z) = Real.log A := by
      rw [h_log_le_hyp_1004]
      refine (Finset.sum_subset hTU fun v _ core_arithmetic_eq_lem_15176 => ?_).symm
      rw [h_step_hyp_41356 v core_arithmetic_eq_lem_15176, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * finrankExpDef_4 F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) *
              ((Real.log (3 * finrankExpDef_4 F) + c₀) - Real.log (matrixLinearDef_792 w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (h_ne_zero_hyp_810 w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr h_ne_zero_hyp_1734) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * finrankExpDef_4 F) + Real.log A := by
            rw [inf_place_log_prop_of_finrank_lem, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * matrixLinearDef_792 v z) := by
          refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
          rw [log_sum_eq_lem_32 (hS v core_arithmetic_eq_lem_15176), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * matrixLinearDef_792 v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (witt_subspace_le_lem_516 _ _)).le
              (hmem u₀ h_step_hyp_49846 v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (matrixLinearDef_792 v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (witt_subspace_le_lem_516 _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * finrankLogDef_14 F) := by
          rw [mvpoly_poly_tot_deg_le_lem_206, h_log_sum_mem_hyp_12, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end Arithmetic2.AllDegreesForm.WittSubspaceNs612
