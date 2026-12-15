import Proofs.WittSubspace.WittSubspaceNs696ProdLe12
import Proofs.WittSubspace.WittSubspaceFieldNsInfPlaceFin

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem matrix_linear_eq_lem_13620 {n : ℕ} (x : Fin n → F) (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem log_le_of_lin_indep_matrix_lem {q N : ℕ} (hN : 2 ≤ N) (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (hB : ∀ f, (B f).det ≠ 0) (y : Fin (N - 1) → Fin N → 𝓞 F)
    (hy : LinearIndependent F (fun b i => ((y b i : 𝓞 F) : F))) (f : Fin q) (i : Fin N)
    (hfi : ∀ b, finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 F) : F)) = 0) (ξ : Fin N → F) (hξ : ξ ≠ 0)
    (h_step_hyp_50086 : ∀ b, ξ ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) : affineHeight ξ ≤ Real.log (matrixMatrixDef_218 B) := by
  classical
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have h_le_hyp_1782 := matrix_le_lem_138 B
  let r : Fin N → F := fun j => ((B f i j : 𝓞 F) : F)
  have hr0 : r ≠ 0 := by
    intro h
    apply hB f
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    have h' := congrFun h j
    simpa [r] using h'
  let Y : Matrix (Fin (N - 1)) (Fin N) F := Matrix.of fun b j => ((y b j : 𝓞 F) : F)
  have h_mem_hyp_2074 : Module.finrank F (Submodule.span F (Set.range fun b i => ((y b i : 𝓞 F) : F))) =
      N - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hrank : Module.finrank F (LinearMap.range Y.mulVecLin) = N - 1 := by
    show Y.rank = N - 1
    rw [Matrix.rank_eq_finrank_span_row]
    exact h_mem_hyp_2074
  have det_exists_lem_30 : Module.finrank F (LinearMap.ker Y.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ z : Fin N → F, (∀ b, z ⬝ᵥ (fun i => ((y b i : 𝓞 F) : F)) = 0) →
      z ∈ LinearMap.ker Y.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker]
    funext b
    show (fun j => Y b j) ⬝ᵥ z = 0
    rw [dotProduct_comm]
    exact hz b
  have hrmem : r ∈ LinearMap.ker Y.mulVecLin := hmem r fun b => hfi b
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨r, hrmem⟩ : LinearMap.ker Y.mulVecLin)
    (fun h => hr0 (by simpa using congrArg Subtype.val h))).1 det_exists_lem_30 ⟨ξ, hmem ξ h_step_hyp_50086⟩
  have h_mem_hyp_2520 : ξ = s • r := by simpa using (congrArg Subtype.val hs).symm
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hξ (by simpa using h_mem_hyp_2520)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_hyp_11982 : ∀ w : InfinitePlace F, infiniteNorm w r ≤ matrixMatrixDef_218 B := fun w =>
    ciSup_le fun j => (inf_place_prod_ne_zero_lem w _).trans (witt_subspace_le_of_matrix_lem_6 B f i j)
  have h_step_hyp_50214 : ∀ w : InfinitePlace F, 0 ≤ infiniteNorm w r := fun w =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (AbsoluteValue.nonneg w.1 _)
  have h_step_hyp_20688 : ∀ v : FinitePlace F, finiteNorm v r ≤ 1 := fun v =>
    ciSup_le fun j => witt_subspace_le_of_fin_place_lem_16 v (B f i j)
  have h_step_hyp_53854 : ∀ v : FinitePlace F, 0 ≤ finiteNorm v r := fun v =>
    le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩ (apply_nonneg _ _)
  have hinf : ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ matrixMatrixDef_218 B ^ Module.finrank ℚ F := by
    calc ∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult ≤ ∏ w : InfinitePlace F, matrixMatrixDef_218 B ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (h_step_hyp_50214 w) _)
            (fun w _ => pow_le_pow_left₀ (h_step_hyp_50214 w) (h_step_hyp_11982 w) _)
      _ = matrixMatrixDef_218 B ^ Module.finrank ℚ F := by
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have hrel : relativeLogHeight r ≤ matrixMatrixDef_218 B ^ Module.finrank ℚ F := by
    unfold relativeLogHeight
    calc (∏ w : InfinitePlace F, infiniteNorm w r ^ w.mult) * ∏ᶠ v : FinitePlace F, finiteNorm v r
        ≤ matrixMatrixDef_218 B ^ Module.finrank ℚ F * 1 :=
          mul_le_mul hinf (prod_le_lem_134 h_step_hyp_53854 h_step_hyp_20688)
            (finprod_nonneg fun v => h_step_hyp_53854 v) (pow_nonneg (by linarith) _)
      _ = matrixMatrixDef_218 B ^ Module.finrank ℚ F := mul_one _
  have hpos : 0 < relativeLogHeight r := by
    rw [matrix_linear_eq_lem_13620 r hr0]
    exact Height.mulHeight_pos r
  rw [h_mem_hyp_2520]
  unfold affineHeight
  rw [matrix_linear_eq_lem_13620 _ (smul_ne_zero hs0 hr0),
      Height.mulHeight_smul_eq_mulHeight _ hs0,
    ← matrix_linear_eq_lem_13620 r hr0, div_le_iff₀ core_arithmetic_exists_lem_828]
  calc Real.log (relativeLogHeight r) ≤ Real.log (matrixMatrixDef_218 B ^ Module.finrank ℚ F) := Real.log_le_log hpos hrel
    _ = Real.log (matrixMatrixDef_218 B) * Module.finrank ℚ F := by rw [Real.log_pow]; ring

theorem sum_mem_lem_1702 {ι κ M : Type*} [DecidableEq ι] [Fintype κ] [AddCommMonoid M]
    (s : Finset ι) (G : ι → ℕ → M) (a : ι → κ → ℕ) {v : ι} (core_arithmetic_eq_lem_15176 : v ∈ s) (r : κ → ℕ) :
    ∑ x ∈ s, G x (∑ j, Function.update a v r x j) + G v (∑ j, a v j) =
      ∑ x ∈ s, G x (∑ j, a x j) + G v (∑ j, r j) := by
  have h1 := Finset.add_sum_erase s (fun x => G x (∑ j, Function.update a v r x j)) core_arithmetic_eq_lem_15176
  have h2 := Finset.add_sum_erase s (fun x => G x (∑ j, a x j)) core_arithmetic_eq_lem_15176
  have h3 : ∑ x ∈ s.erase v, G x (∑ j, Function.update a v r x j) =
      ∑ x ∈ s.erase v, G x (∑ j, a x j) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  simp only [Function.update_self] at h1
  rw [← h1, h3, ← h2]
  abel

theorem sum_eq_lem_544 {κ : Type*} [DecidableEq κ] [Fintype κ] (e : κ → ℕ) {i : κ}
    (hi : e i ≠ 0) : ∑ j, Function.update e i (e i - 1) j + 1 = ∑ j, e j := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update e i (e i - 1)) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ i)
  have h3 : ∑ x ∈ Finset.univ.erase i, Function.update e i (e i - 1) x =
      ∑ x ∈ Finset.univ.erase i, e x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  rw [Function.update_self] at h1
  omega

theorem matrix_linear_eq_lem_7454 : IsWittSubspaceEqPred588 := by
  classical
  intro IsArtinGaloisEqPred2136 hR N q d t u hN K _ _ hd B hB T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a J hc1 hw core_arithmetic_eq_lem_15176 hvol matrix_eq_zero_lem_168 h_card_hyp_30 ξ hξ h_step_hyp_50086
  replace h_card_hyp_30 := PLift.up h_card_hyp_30
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  have h_le_hyp_242 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_3410 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_hyp_1782 := matrix_le_lem_138 B
  have hℓ : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg h_le_hyp_1782
  have hdisc : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have infPlaceFinPlaceDiscrDef : 1 + Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B := by unfold finPlaceDiscrLogDef_2; linarith
  have h_finrank_le_hyp_52 : ((IsArtinGaloisEqPred2136 N q d t u : ℝ) + ((u : ℝ) + 1) + 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) * finPlaceDiscrLogDef_2
      B ≤ J := by
    have h := matrix_eq_zero_lem_168
    simp only [kappa30] at h
    push_cast at h
    linarith
  have h_le_hyp_3578 : (0 : ℝ) ≤ IsArtinGaloisEqPred2136 N q d t u := Nat.cast_nonneg _
  have h_le_hyp_2020 : 0 ≤ finPlaceDiscrLogDef_2 B := by linarith
  have h_supp_ne_hyp : ((u : ℝ) + 1) * finPlaceDiscrLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg h_le_hyp_3578 h_le_hyp_2020, mul_nonneg
        (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_le_hyp_2020]
  have h_step_hyp_31484 : 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2 * finPlaceDiscrLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg h_le_hyp_3578 h_le_hyp_2020, mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_le_hyp_2020]
  have h_le_hyp_11546 : (IsArtinGaloisEqPred2136 N q d t u : ℝ) * finPlaceDiscrLogDef_2 B ≤ J := by
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2) h_le_hyp_2020,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1) h_le_hyp_2020]
  have hu1 : (1 : ℝ) ≤ (u : ℝ) + 1 := by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have h_lt_hyp_600 : 0 < J := by
    nlinarith [mul_le_mul hu1 (by linarith : (1 : ℝ) ≤ finPlaceDiscrLogDef_2 B) zero_le_one (by linarith)]
  by_cases IsPolyCoeffNatDegLePred6 : ∃ f i, ∀ b, finPlaceMatrixSumDef B f i (fun j => ((y b j : 𝓞 K) : K)) = 0
  · obtain ⟨f, i, hfi⟩ := IsPolyCoeffNatDegLePred6
    have key := log_le_of_lin_indep_matrix_lem hN B hB y hy f i hfi ξ hξ h_step_hyp_50086
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1),
      mul_le_mul_of_nonneg_right (by linarith : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B)
        (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
  push_neg at IsPolyCoeffNatDegLePred6
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = IsInfPlaceFinrankMatrixNeZeroPred N d (matrixMatrixDef_218 B) := ⟨_, rfl⟩
  have h_step_hyp_9322 : 1 ≤ Q := hQ ▸ witt_subspace_le_lem_1128 (by omega) d h_le_hyp_1782
  have h_step_hyp_19510 : Q ^ d ≤ Real.exp J := by
    rw [hQ]
    refine (log_exp_le_lem_44 hN core_arithmetic_eq_lem_3242 h_le_hyp_1782).trans (Real.exp_le_exp.2 ?_)
    linarith [mul_le_mul_of_nonneg_left infPlaceFinPlaceDiscrDef (by
        positivity : (0 : ℝ) ≤ 6 * (d : ℝ) ^ 2 * (N : ℝ) ^ 2)]
  have hconj : ∀ (w : InfinitePlace K) (g : Fin q) (i : Fin N) (b : Fin (N - 1)),
      w (finPlaceMatrixSumDef B g i (fun j => ((y b j : 𝓞 K) : K))) ≤ Q * Real.exp J := by
    intro w g i b
    rw [hQ]
    exact witt_subspace_le_of_inf_place_finrank_lem_4 B (h_eq_hyp_2504 w) (hB (h_eq_hyp_2504 w)) hd w _ (Real.exp_pos J).le
      (fun i' => (hw w i' b).trans (Real.exp_le_exp.2 (mul_le_of_le_one_left h_lt_hyp_600.le (hc1 w i'))))
      g i
  have hR1 : 1 ≤ Q * Real.exp J := one_le_mul_of_one_le_of_one_le h_step_hyp_9322 (Real.one_le_exp h_lt_hyp_600.le)
  have h_step_hyp_33862 : (Q * Real.exp J) ^ d ≤ Real.exp (((d : ℝ) + 1) * J) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc Q ^ d * Real.exp (d * J) ≤ Real.exp J * Real.exp (d * J) :=
          mul_le_mul_of_nonneg_right h_step_hyp_19510 (Real.exp_pos _).le
      _ = Real.exp (((d : ℝ) + 1) * J) := by rw [← Real.exp_add]; congr 1; ring
  have norm_le_lem_26 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i := by
    intro w i
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb⟩ := IsPolyCoeffNatDegLePred6 (h_eq_hyp_2504 w) i
    obtain ⟨wittSubspaceDef_382, hxo⟩ := witt_subspace_eq_of_matrix_lem_88 B (h_eq_hyp_2504 w) i (y b)
    have h_ne_zero_hyp_1476 : wittSubspaceDef_382 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have hc0 : c w i ≤ 0 := by
      have : (0 : ℝ) ≤ 2 * d * N := by positivity
      linarith
    have h_step_hyp_17692 : c w i * J ≤ 0 := by nlinarith
    have hwx : w (wittSubspaceDef_382 : K) ≤ Real.exp (c w i * J) := by rw [hxo]; exact hw w i b
    have h_step_hyp_59022 : w (wittSubspaceDef_382 : K) ≤ 1 := hwx.trans (Real.exp_le_one_iff.2 h_step_hyp_17692)
    have h1 := witt_subspace_le_of_inf_place_finrank_lem_2 wittSubspaceDef_382 h_ne_zero_hyp_1476 hd hR1
        (fun w' => by rw [hxo]; exact hconj w' (h_eq_hyp_2504 w) i b)
      w h_step_hyp_59022
    have h2 : (1 : ℝ) ≤ Real.exp (c w i * J + ((d : ℝ) + 1) * J) := by
      rw [Real.exp_add]
      exact h1.trans (mul_le_mul hwx h_step_hyp_33862 (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
    have h3 : 0 ≤ c w i * J + ((d : ℝ) + 1) * J := Real.one_le_exp_iff.1 h2
    have h_le_hyp_7720 : (d : ℝ) + 1 ≤ 2 * d * N := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3410 (by linarith : (0 : ℝ) ≤ d)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < -(2 * (d : ℝ) * N) - c w i) h_lt_hyp_600,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (d : ℝ) * N - ((d : ℝ) + 1)) h_lt_hyp_600.le]
  have hex : ∃ n, ∃ a' : FinitePlace K → Fin N → ℕ, (∀ v i, a' v i ≤ a v i) ∧
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) ∧ ∑ v ∈ T, ∑ i, a' v i = n :=
    ⟨_, a, fun _ _ => le_rfl, hvol, rfl⟩
  obtain ⟨a', h_le_hyp_8774, h_step_hyp_19796, h_le_hyp_7034⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ a'' : FinitePlace K → Fin N → ℕ, (∀ v i, a'' v i ≤ a v i) →
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1)) → ∑ v ∈ T, ∑ i, a' v i ≤ ∑ v ∈ T, ∑ i, a'' v i := by
    intro a'' h1 h2
    rw [h_le_hyp_7034]
    exact Nat.find_min' hex ⟨a'', h1, h2, rfl⟩
  have h_eq_hyp_322 : ∀ v ∈ T, 2 ≤ ∑ i, a' v i → finPlaceIdealNormIdealDef_10 T a' <
      (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J + (d : ℝ) * J / ((t : ℝ) + 1) +
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro v h_step_hyp_43026 h2
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨r, hr⟩ : ∃ r : Fin N → ℕ, r = Function.update (a' v) i (a' v i - 1) := ⟨_, rfl⟩
    obtain ⟨a'', ha''⟩ : ∃ a'' : FinitePlace K → Fin N → ℕ, a'' = Function.update a' v r :=
      ⟨_, rfl⟩
    have artin_galois_le_lem_3434 : ∑ j, r j + 1 = ∑ j, a' v j := by rw [hr]; exact sum_eq_lem_544 _ hi
    have h_step_hyp_40222 : ∀ x j, a'' x j ≤ a x j := by
      intro x j
      rw [ha'']
      by_cases hx : x = v
      · subst hx
        rw [Function.update_self, hr]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact (Nat.sub_le _ _).trans (h_le_hyp_8774 _ _)
        · rw [Function.update_of_ne hj]
          exact h_le_hyp_8774 _ _
      · rw [Function.update_of_ne hx]
        exact h_le_hyp_8774 x j
    have h_sum_mem_hyp_94 : ∑ x ∈ T, ∑ j, a'' x j + 1 = ∑ x ∈ T, ∑ j, a' x j := by
      have h := sum_mem_lem_1702 T (fun _ n => n) a' h_step_hyp_43026 r
      rw [← ha''] at h
      omega
    have h_step_hyp_41356 : finPlaceIdealNormIdealDef_10 T a'' + Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
        finPlaceIdealNormIdealDef_10 T a' := by
      have h := sum_mem_lem_1702 T
        (fun x n => (((n - 1 : ℕ) : ℝ)) * Real.log (Ideal.absNorm x.maximalIdeal.asIdeal)) a' h_step_hyp_43026 r
      rw [← ha''] at h
      have hc : (∑ j, a' v j) - 1 = ((∑ j, r j) - 1) + 1 := by omega
      rw [hc] at h
      push_cast at h
      unfold finPlaceIdealNormIdealDef_10
      linear_combination h
    have hnot : ¬ ((∑ w : InfinitePlace K, ∑ i : Fin N,
        (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T a'' ≤
        -((d : ℝ) * J / ((t : ℝ) + 1))) := by
      intro hV
      have := artin_galois_exists_of_submodule_matrix_lem a'' h_step_hyp_40222 hV
      omega
    push_neg at hnot
    linarith
  obtain ⟨T', hT'⟩ : ∃ T' : Finset (FinitePlace K), T' = T.filter (fun v => 2 ≤ ∑ i, a' v i) :=
    ⟨_, rfl⟩
  have h_step_hyp_11488 : ∀ v, v ∈ T' ↔ v ∈ T ∧ 2 ≤ ∑ i, a' v i := fun v => by rw [hT', Finset.mem_filter]
  have h_step_hyp_59880 : finPlaceIdealNormIdealDef_10 T' a' = finPlaceIdealNormIdealDef_10 T a' := by
    rw [hT']
    unfold finPlaceIdealNormIdealDef_10
    refine Finset.sum_filter_of_ne fun v _ core_arithmetic_eq_lem_15176 => ?_
    by_contra h
    push_neg at h
    apply core_arithmetic_eq_lem_15176
    have h0 : (∑ i, a' v i) - 1 = 0 := by omega
    simp [h0]
  have h_step_hyp_38658 : ∀ v : FinitePlace K, (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
  have h_log_le_hyp_632 : ∀ v ∈ T', Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤ ((d : ℝ) + 1) * J := by
    intro v hvm
    obtain ⟨h_step_hyp_43026, h2⟩ := (h_step_hyp_11488 v).1 hvm
    obtain ⟨i, hi⟩ : ∃ i, a' v i ≠ 0 := by
      by_contra h
      push_neg at h
      simp [h] at h2
    obtain ⟨b, hb⟩ := IsPolyCoeffNatDegLePred6 (IsArtinGaloisExistsPred252 v) i
    obtain ⟨wittSubspaceDef_382, hxo⟩ := witt_subspace_eq_of_matrix_lem_88 B (IsArtinGaloisExistsPred252 v) i (y b)
    have h_ne_zero_hyp_1476 : wittSubspaceDef_382 ≠ 0 := by
      rintro rfl
      exact hb (by rw [← hxo]; simp)
    have h_le_hyp_1950 : (0 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := by linarith [h_step_hyp_38658 v]
    have hai : a v i ≠ 0 := by have := h_le_hyp_8774 v i; omega
    have hvx : v (wittSubspaceDef_382 : K) ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ := by
      rw [hxo]
      exact (core_arithmetic_eq_lem_15176 v h_step_hyp_43026 i b).trans (inv_anti₀ h_le_hyp_1950 (le_self_pow₀ (h_step_hyp_38658 v) hai))
    have h1 := witt_subspace_le_of_inf_place_fin_place_lem_12 wittSubspaceDef_382 h_ne_zero_hyp_1476 hd (by linarith : (0 : ℝ) ≤ Q * Real.exp J)
      (fun w' => by rw [hxo]; exact hconj w' (IsArtinGaloisExistsPred252 v) i b) v
    have h3 : 1 ≤ Real.exp (((d : ℝ) + 1) * J) * (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)⁻¹ :=
      h1.trans (mul_le_mul h_step_hyp_33862 hvx (apply_nonneg _ _) (Real.exp_pos _).le)
    have h4 : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ Real.exp (((d : ℝ) + 1) * J) := by
      have h5 := mul_le_mul_of_nonneg_right h3 h_le_hyp_1950.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ h_le_hyp_1950.ne', mul_one] at h5
    exact (Real.log_le_iff_le_exp h_le_hyp_1950).2 h4
  have h_sum_hyp_240 : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) ≤ d * N := by
    calc (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i)
        ≤ ∑ w : InfinitePlace K, ∑ _i : Fin N, (w.mult : ℝ) * 1 :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hc1 w i) (Nat.cast_nonneg _)
      _ = ∑ w : InfinitePlace K, (N : ℝ) * (w.mult : ℝ) := Finset.sum_congr rfl fun w _ => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = d * N := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, hd]
          ring
  have horder : idealNormIdealLogDef T' a' ≤ 6 * (d : ℝ) * N * J := by
    have h_le_hyp_892 : idealNormIdealLogDef T' a' ≤ 2 * finPlaceIdealNormIdealDef_10 T' a' := by
      unfold idealNormIdealLogDef finPlaceIdealNormIdealDef_10
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
      have h2 := ((h_step_hyp_11488 v).1 core_arithmetic_eq_lem_15176).2
      have hL := Real.log_natCast_nonneg (Ideal.absNorm v.maximalIdeal.asIdeal)
      obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, a' v i := ⟨_, rfl⟩
      rw [← hs] at h2 ⊢
      have det_eq_lem_132 : (2 : ℝ) ≤ s := by exact_mod_cast h2
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      calc (s : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
          2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) -
            ((s : ℝ) - 2) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by ring
        _ ≤ 2 * (((s : ℝ) - 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) :=
          sub_le_self _ (mul_nonneg (by linarith) hL)
    by_cases h_eq_hyp_3430 : T'.Nonempty
    · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_eq_hyp_3430
      obtain ⟨h_step_hyp_43026, h2⟩ := (h_step_hyp_11488 v).1 core_arithmetic_eq_lem_15176
      have hk := h_eq_hyp_322 v h_step_hyp_43026 h2
      have h_step_hyp_62280 := h_log_le_hyp_632 v core_arithmetic_eq_lem_15176
      have hdt : (d : ℝ) * J / ((t : ℝ) + 1) ≤ d * J :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_600.le)
          (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
      have h_step_hyp_17692 := mul_le_mul_of_nonneg_right h_sum_hyp_240 h_lt_hyp_600.le
      have e1 : 2 * (d : ℝ) * J ≤ d * N * J := by
        calc 2 * (d : ℝ) * J = (d * J) * 2 := by ring
          _ ≤ (d * J) * N := mul_le_mul_of_nonneg_left h_le_hyp_3410
              (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_600.le)
          _ = d * N * J := by ring
      have e2 : J ≤ (d : ℝ) * J := by
        calc J = 1 * J := by ring
          _ ≤ d * J := mul_le_mul_of_nonneg_right h_le_hyp_242 h_lt_hyp_600.le
      have matrix_linear_eq_lem_9940 : 0 ≤ (d : ℝ) * N * J := mul_nonneg (by positivity) h_lt_hyp_600.le
      rw [h_step_hyp_59880] at h_le_hyp_892
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at h_eq_hyp_3430
      rw [h_eq_hyp_3430]
      simp only [idealNormIdealLogDef, Finset.sum_empty]
      exact mul_nonneg (by positivity) h_lt_hyp_600.le
  have hv' : ∀ v ∈ T', ∀ i b, v (finPlaceMatrixSumDef B (IsArtinGaloisExistsPred252 v) i fun j => ((y b j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v i)⁻¹ := by
    intro v hvm i b
    have h_step_hyp_43026 := ((h_step_hyp_11488 v).1 hvm).1
    exact (core_arithmetic_eq_lem_15176 v h_step_hyp_43026 i b).trans
      (inv_anti₀ (pow_pos (by linarith [h_step_hyp_38658 v]) _) (pow_le_pow_right₀ (h_step_hyp_38658 v) (h_le_hyp_8774 v i)))
  have h_inf_place_sum_hyp : (∑ w : InfinitePlace K, ∑ i : Fin N, (w.mult : ℝ) * c w i) * J - finPlaceIdealNormIdealDef_10 T' a' ≤
      -((d : ℝ) * J / ((t : ℝ) + 1)) := by rw [h_step_hyp_59880]; exact h_step_hyp_19796
  have hsub : Real.log (finPlaceIdealNormIdealDef_4 T') ≤ Real.log (finPlaceIdealNormIdealDef_4 T) := by
    have e : ∀ S : Finset (FinitePlace K), Real.log (finPlaceIdealNormIdealDef_4 S) = _ := fun S =>
      Real.log_prod fun v _ => (one_pos.trans_le (h_step_hyp_38658 v)).ne'
    rw [e, e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => ((h_step_hyp_11488 v).1 core_arithmetic_eq_lem_15176).1) fun v _ _ =>
        Real.log_nonneg (h_step_hyp_38658 v)
  exact hR N q d t u hN K hd B hB T' h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hy c a' J hc1 norm_le_lem_26 IsPolyCoeffNatDegLePred6
    (fun v core_arithmetic_eq_lem_15176 => ((h_step_hyp_11488 v).1 core_arithmetic_eq_lem_15176).2) h_log_le_hyp_632 horder hw hv' h_inf_place_sum_hyp h_le_hyp_11546
    (le_trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)) h_card_hyp_30.down) ξ hξ h_step_hyp_50086

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
