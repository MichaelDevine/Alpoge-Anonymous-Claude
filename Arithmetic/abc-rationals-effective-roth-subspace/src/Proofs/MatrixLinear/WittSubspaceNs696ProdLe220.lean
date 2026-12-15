import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K]

theorem prod_le_lem_220 {ι : Type*} (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · have h1 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
    simp [h1]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

theorem det_card_le_of_matrix_lem_42 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) {B : ℝ} (hM : ∀ i j, IsIntegral ℤ (M i j) ∧ house (M i j) ≤ B) :
    IsIntegral ℤ M.det ∧ house M.det ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [Matrix.det_apply']
  constructor
  · change _ ∈ integralClosure ℤ K
    refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (intCast_mem _ _) ?_
    exact Subalgebra.prod_mem _ fun i _ => (hM _ _).1
  · calc house (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
        ≤ ∑ σ : Equiv.Perm ι, house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, B ^ Fintype.card ι := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have hε : house ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
            rw [house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          calc house (((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M (σ i) i)
              ≤ house ((Equiv.Perm.sign σ : ℤ) : K) * house (∏ i, M (σ i) i) := house_mul_le _ _
            _ ≤ ∏ i, house (M (σ i) i) := by rw [hε, one_mul]; exact prod_le_lem_220 _ _
            _ ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => (hM _
                _).2
            _ = B ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ = (Fintype.card ι).factorial * B ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem matrix_linear_le_of_fin_place_lem {z : K} (hz : IsIntegral ℤ z) (v : FinitePlace K) :
    v z ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨z, hz⟩ : 𝓞 K)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem matrix_linear_eq_lem_13620 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem matrix_linear_eq_lem_8166 {N : ℕ} {x : Fin N → K} (hx : x ≠ 0) {c : K} (hc : c ≠ 0) :
    affineHeight (c • x) = affineHeight x := by
  unfold affineHeight
  rw [matrix_linear_eq_lem_13620 (smul_ne_zero hc hx), matrix_linear_eq_lem_13620 hx,
    Height.mulHeight_smul_eq_mulHeight _ hc]

theorem log_le_lem_894 {N : ℕ} {x : Fin N → K} {B : ℝ} (hB1 : 1 ≤ B)
    (h : ∀ i, IsIntegral ℤ (x i) ∧ house (x i) ≤ B) : affineHeight x ≤ Real.log B := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hB : 0 ≤ B := zero_le_one.trans hB1
  have hinf : ∀ w : InfinitePlace K, infiniteNorm w x ≤ B := fun w =>
    Real.iSup_le (fun i => by
      rw [← w.norm_embedding_eq]
      exact (norm_embedding_le_house _ _).trans (h i).2) hB
  have h_step_hyp_54466 : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm w x := fun w =>
    Real.iSup_nonneg fun i => by rw [← w.norm_embedding_eq]; exact norm_nonneg _
  have h_step_hyp_11482 : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun i => matrix_linear_le_of_fin_place_lem (h i).1 v) zero_le_one
  have h_step_hyp_31564 : ∀ v : FinitePlace K, 0 ≤ finiteNorm v x := fun v =>
    Real.iSup_nonneg fun i => by
      rw [← FinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have hfp : ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ 1 := by
    by_cases hs : (fun v : FinitePlace K => finiteNorm v x).HasFiniteMulSupport
    · calc ∏ᶠ v : FinitePlace K, finiteNorm v x ≤ ∏ᶠ _v : FinitePlace K, (1 : ℝ) :=
            finprod_le_finprod₀ hs h_step_hyp_31564 (by fun_prop) fun v => h_step_hyp_11482 v
        _ = 1 := finprod_one
    · rw [finprod_of_not_hasFiniteMulSupport hs]
  have h_prod_le_hyp_8 : 0 ≤ ∏ᶠ v : FinitePlace K, finiteNorm v x := finprod_nonneg h_step_hyp_31564
  have hip : ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ B ^ Module.finrank ℚ K := by
    calc ∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult ≤ ∏ w : InfinitePlace K, B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_step_hyp_54466 w) _)
            fun w _ => pow_le_pow_left₀ (h_step_hyp_54466 w) (hinf w) _
      _ = B ^ Module.finrank ℚ K := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hle : relativeLogHeight x ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x
        ≤ B ^ Module.finrank ℚ K * 1 :=
          mul_le_mul hip hfp h_prod_le_hyp_8 (pow_nonneg hB _)
      _ = B ^ Module.finrank ℚ K := mul_one _
  have h_sum_mem_hyp_86 : 0 ≤ relativeLogHeight x :=
    mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (h_step_hyp_54466 w) _) h_prod_le_hyp_8
  unfold affineHeight
  rw [div_le_iff₀ hd]
  rcases h_sum_mem_hyp_86.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]
    exact mul_nonneg (Real.log_nonneg hB1) hd.le
  calc Real.log (relativeLogHeight x) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log hpos hle
    _ = Real.log B * Module.finrank ℚ K := by rw [Real.log_pow]; ring

theorem log_le_lem_1298 {n k N : ℕ} (hk : 1 ≤ k) (matrix_linear_eq_lem_14132 : k ≤ n) (hN : 1 ≤ N)
    (hN2 : N ≤ 2 ^ n) {h₁ : ℝ} (hh : 0 ≤ h₁) :
    Real.log ((N.factorial : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ N) ≤
      (4 : ℝ) ^ n * n * (h₁ + n) := by
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast hN
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_hyp_9938 : (k : ℝ) ≤ n := by exact_mod_cast matrix_linear_eq_lem_14132
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans matrix_linear_eq_lem_14132
  have h_eq_hyp_1908 : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hN2
  have hfN : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow N)
  have h_inj_hyp_240 : Real.log (k.factorial : ℝ) ≤ k * Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow k)
  have h_log_le_hyp_632 : Real.log N ≤ n := by
    have h2 : Real.log N ≤ Real.log ((2 : ℝ) ^ n) := Real.log_le_log val_fld_4070 h_eq_hyp_1908
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    nlinarith
  have h_log_le_hyp_1096 : Real.log k ≤ n := (Real.log_le_sub_one_of_pos core_arithmetic_exists_lem_758).trans (by linarith)
  have h_log_le_hyp_558 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hk.trans matrix_linear_eq_lem_14132)
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have hA : Real.log (k.factorial : ℝ) + k * h₁ ≤ n * n + n * h₁ := by
    have : (k : ℝ) * Real.log k ≤ n * n := by nlinarith
    nlinarith
  calc Real.log (N.factorial : ℝ) + N * (Real.log (k.factorial : ℝ) + k * h₁)
      ≤ N * n + N * (n * n + n * h₁) := by
        have := mul_le_mul_of_nonneg_left h_log_le_hyp_632 val_fld_4070.le
        have := mul_le_mul_of_nonneg_left hA val_fld_4070.le
        linarith
    _ = N * (n * (1 + n + h₁)) := by ring
    _ ≤ 2 ^ n * (n * (1 + n + h₁)) := mul_le_mul_of_nonneg_right h_eq_hyp_1908 (by positivity)
    _ ≤ 2 ^ n * (n * (2 ^ n * (h₁ + n))) := by
        gcongr
        nlinarith
    _ = (4 : ℝ) ^ n * n * (h₁ + n) := by rw [h4]; ring

theorem matrix_linear_eq_lem_2206 : IsSubmoduleLePred6 := by
  intro n R K _ _ L h₁ hL hh T hT
  classical
  obtain ⟨hbot, -, hR⟩ := hT
  set k := Module.finrank K T with hk
  set ω := finrankSubmoduleMatrixDef (finrankSubmoduleSubmoduleDef T) with h_step_hyp_9616
  have matrix_linear_eq_lem_14132 : k ≤ n := (Submodule.finrank_le T).trans (Module.finrank_fin_fun K).le
  have schemes_curves_mem_lem_272 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h0 => hbot (Submodule.finrank_eq_zero.mp h0)
  let N := n.choose k
  have hN1 : 1 ≤ N := Nat.choose_pos matrix_linear_eq_lem_14132
  have hN2 : N ≤ 2 ^ n := Nat.choose_le_two_pow n k
  have h_step_hyp_7924 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
  have h_step_hyp_6438 : house (1 : K) = 1 := by simpa using house_intCast (K := K) 1
  unfold submoduleDef_6
  rw [← h_step_hyp_9616]
  by_cases hω : ω = 0
  · rw [hω]
    refine (log_le_lem_894 le_rfl fun i => ⟨isIntegral_zero, ?_⟩).trans ?_
    · rw [h_step_hyp_7924]; exact zero_le_one
    · rw [Real.log_one]; positivity
  set B₁ : ℝ := (k.factorial : ℝ) * Real.exp h₁ ^ k with hB₁
  have h_le_hyp_9252 : 1 ≤ B₁ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
    (one_le_pow₀ (Real.one_le_exp hh))
  have h_exists_hyp_166 : ∀ (J : Fin k → Fin R) (I : Fin N),
      IsIntegral ℤ (submoduleDef_114 L J I) ∧ house (submoduleDef_114 L J I) ≤ B₁ := by
    intro J I
    have h := det_card_le_of_matrix_lem_42
      (Matrix.of fun a b : Fin k => L (J b) (matrixDef_912 n k I a)) (B := Real.exp h₁)
      fun a b => hL (J b) (matrixDef_912 n k I a)
    rw [Fintype.card_fin] at h
    exact h
  let S : Finset (Fin k → Fin R) := Finset.univ.filter fun J => submoduleDef_114 L J ⬝ᵥ ω = 0
  let F : Matrix S (Fin N) K := fun J => submoduleDef_114 L J.1
  have hmem : ∀ z, z ∈ submoduleDef_86 L ω ↔
      ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ ω = 0 → submoduleDef_114 L J ⬝ᵥ z = 0 := fun z => Iff.rfl
  have det_exists_lem_30 : LinearMap.ker F.mulVecLin = submoduleDef_86 L ω := by
    ext z
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmem]
    constructor
    · intro hz J matrix_eq_zero_lem_168
      exact congrFun hz ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, matrix_eq_zero_lem_168⟩⟩
    · intro hz
      funext J
      exact hz J.1 (Finset.mem_filter.mp J.2).2
  have h_finrank_hyp_46 : Module.finrank K (submoduleDef_86 L ω) = 1 := by
    rw [hR]; exact finrank_span_singleton hω
  have hW : Module.finrank K (Submodule.span K (Set.range F)) + 1 = N := by
    have h := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
    rw [det_exists_lem_30, h_finrank_hyp_46, Module.finrank_fin_fun] at h
    have h2 : F.rank = Module.finrank K (Submodule.span K (Set.range F)) :=
      F.rank_eq_finrank_span_row
    unfold Matrix.rank at h2
    omega
  obtain ⟨s, hsF, h_step_hyp_13802, h_eq_hyp_9202⟩ := exists_linearIndependent K (Set.range F)
  haveI : Fintype s := ((Set.finite_range F).subset hsF).fintype
  have hcard : Fintype.card s + 1 = N := by
    have h3 := finrank_span_eq_card h_eq_hyp_9202
    rw [Subtype.range_coe, h_step_hyp_13802] at h3
    have h4 : Fintype.card s = Fintype.card {x // x ∈ s} := rfl
    omega
  obtain ⟨j₀, prop_fld_236⟩ : ∃ j₀ : Fin N, Pi.single j₀ (1 : K) ∉ Submodule.span K (Set.range F) := by
    by_contra! H
    have htop : Submodule.span K (Set.range F) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun K (Fin N)).span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact H j
    rw [htop, finrank_top, Module.finrank_fin_fun] at hW
    omega
  let g : Option s → Fin N → K := fun o => Option.casesOn' o (Pi.single j₀ 1) Subtype.val
  have hg : LinearIndependent K g :=
    linearIndependent_option'.mpr ⟨h_eq_hyp_9202, by rw [Subtype.range_coe, h_step_hyp_13802]; exact prop_fld_236⟩
  let e : Fin N ≃ Option s :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, hcard])
  let A : Matrix (Fin N) (Fin N) K := Matrix.of fun i => g (e i)
  have diff_det_eq_of_matrix_lem_6 : A.det ≠ 0 := by
    have hrows : LinearIndependent K A.row := hg.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero
  let b : Fin N → K := Pi.single (e.symm none) 1
  let v : Fin N → K := A.cramer b
  have hAv : A *ᵥ v = A.det • b := Matrix.mulVec_cramer A b
  have artin_galois_le_lem_3434 : ∀ i, (A *ᵥ v) i = g (e i) ⬝ᵥ v := fun i => rfl
  have hvs : ∀ r ∈ s, r ⬝ᵥ v = 0 := by
    intro r hr
    have h1 := congrFun hAv (e.symm (some ⟨r, hr⟩))
    rw [artin_galois_le_lem_3434, Equiv.apply_symm_apply] at h1
    have coeff_ne_zero_of_val_lem : e.symm (some ⟨r, hr⟩) ≠ e.symm none := by simp
    simpa [g, b, coeff_ne_zero_of_val_lem] using h1
  have h_eq_zero_hyp_56 : v j₀ = A.det := by
    have h1 := congrFun hAv (e.symm none)
    rw [artin_galois_le_lem_3434, Equiv.apply_symm_apply] at h1
    simpa [g, b, single_dotProduct] using h1
  have abs_sum_le_lem_246 : v ≠ 0 := fun h => diff_det_eq_of_matrix_lem_6 (by rw [← h_eq_zero_hyp_56, h, Pi.zero_apply])
  have h_step_hyp_192 : ∀ w ∈ Submodule.span K s, w ⬝ᵥ v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hvs x hx
    | zero => exact zero_dotProduct v
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h_mem_hyp_3984 : v ∈ submoduleDef_86 L ω := by
    rw [hmem]
    intro J matrix_eq_zero_lem_168
    apply h_step_hyp_192
    rw [h_step_hyp_13802]
    exact Submodule.subset_span ⟨⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, matrix_eq_zero_lem_168⟩⟩, rfl⟩
  rw [hR] at h_mem_hyp_3984
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h_mem_hyp_3984
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact abs_sum_le_lem_246 (by rw [← hc, zero_smul])
  rw [← matrix_linear_eq_lem_8166 hω hc0, hc]
  have h_step_hyp_54066 : ∀ x : K, (x = 0 ∨ x = 1) → IsIntegral ℤ x ∧ house x ≤ B₁ := by
    rintro x (rfl | rfl)
    · exact ⟨isIntegral_zero, by rw [h_step_hyp_7924]; linarith⟩
    · exact ⟨isIntegral_one, by rw [h_step_hyp_6438]; exact h_le_hyp_9252⟩
  have h_step_hyp_13988 : ∀ o j, IsIntegral ℤ (g o j) ∧ house (g o j) ≤ B₁ := by
    rintro (_ | ⟨r, hr⟩) j
    · apply h_step_hyp_54066
      by_cases hj : j = j₀
      · right; simp [g, hj]
      · left; simp [g, hj]
    · obtain ⟨J, rfl⟩ := hsF hr
      exact h_exists_hyp_166 J.1 j
  have h_step_hyp_15426 : ∀ j, IsIntegral ℤ (v j) ∧ house (v j) ≤ N.factorial * B₁ ^ N := by
    intro j
    have h := det_card_le_of_matrix_lem_42 (A.updateCol j b) (B := B₁) fun i j' => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · apply h_step_hyp_54066
        by_cases hi : i = e.symm none
        · right; simp [b, hi]
        · left; simp [b, hi]
      · exact h_step_hyp_13988 (e i) j'
    rw [Fintype.card_fin] at h
    show IsIntegral ℤ (A.cramer b j) ∧ house (A.cramer b j) ≤ _
    rw [Matrix.cramer_apply]
    exact h
  have h_step_hyp_31994 : 1 ≤ (N.factorial : ℝ) * B₁ ^ N := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ h_le_hyp_9252)
  exact (log_le_lem_894 h_step_hyp_31994 h_step_hyp_15426).trans (log_le_lem_1298 schemes_curves_mem_lem_272 matrix_linear_eq_lem_14132 hN1 hN2 hh)

end ExplicitBounds.WittSubspaceNs696
