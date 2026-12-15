import Proofs.CoreArithmetic.PositivityInjNeZero
import Proofs.CoreArithmetic.PositivityCoreArithmetic1368
import Proofs.WittSubspace.Subspace2WittSubspaceLePart7

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

private theorem exp_le_lem_622 (N : ℕ) : Real.exp N ≤ (3 : ℝ) ^ N := by
  rw [← Real.exp_one_pow]
  have h1 := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at h1 ⊢; linarith) N

theorem combinatorics_graph_exists_of_inj_lem (h_step_hyp_26658 : IsInjNeZeroPred4) {s t : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} {β' : Fin t → ℂ} {Q' : Fin t → ℂ[X]} (hβ : Function.Injective β)
    (h_ne_zero_hyp_1696 : ∀ i, β i ≠ 0) (hQ : ∀ i, Q i ≠ 0) (hβ' : Function.Injective β')
    (h_le_hyp_8058 : ∀ j, β' j ≠ 0) (hsum : ∀ m, expPolySum β Q m = expPolySum β' Q' m) (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  set S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β' with hS
  have h_log_le_hyp_288 : ∀ i', β i' ∈ S := fun i' =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have h_mem_hyp_3156 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ[X], P = fun b =>
      (∑ i' ∈ Finset.univ.filter (fun i' => β i' = b), Q i') -
        ∑ j ∈ Finset.univ.filter (fun j => β' j = b), Q' j := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin S.card → ℂ, γ = fun a => ((S.equivFin.symm a : S) : ℂ) := ⟨_, rfl⟩
  have h_inj_hyp_192 : Function.Injective γ := fun a b h =>
    S.equivFin.symm.injective (Subtype.ext (by rw [hγ] at h; exact h))
  have h_le_hyp_8336 : ∀ a, γ a ≠ 0 := by
    intro a
    have hmem : γ a ∈ S := by rw [hγ]; exact (S.equivFin.symm a).2
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨i', _, hi'⟩ | ⟨j, _, hj⟩
    · rw [← hi']; exact h_ne_zero_hyp_1696 i'
    · rw [← hj]; exact h_le_hyp_8058 j
  have h_step_hyp_26934 : ∀ {u : ℕ} (b' : Fin u → ℂ) (R' : Fin u → ℂ[X]), (∀ j, b' j ∈ S) → ∀ m : ℕ,
      ∑ b ∈ S, (∑ j ∈ Finset.univ.filter (fun j => b' j = b), R' j).eval (m : ℂ) * b ^ m =
        expPolySum b' R' m := by
    intro u b' R' hb' m
    rw [expPolySum, ← Finset.sum_fiberwise_of_maps_to (g := b') (t := S) (fun j _ => hb' j)
      (fun j => (R' j).eval (m : ℂ) * b' j ^ m)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.eval_finset_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hP0 : ∀ m : ℕ, expPolySum γ (fun a => P (γ a)) m = 0 := by
    intro m
    have h1 : expPolySum γ (fun a => P (γ a)) m = ∑ b ∈ S, (P b).eval (m : ℂ) * b ^ m := by
      rw [expPolySum, hγ]
      exact (Equiv.sum_comp S.equivFin.symm
        (fun x : S => (P x).eval (m : ℂ) * (x : ℂ) ^ m)).trans
        (Finset.sum_coe_sort S (fun b => (P b).eval (m : ℂ) * b ^ m))
    rw [h1, hP]
    simp only [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h_step_hyp_26934 β Q h_log_le_hyp_288 m, h_step_hyp_26934 β' Q' h_mem_hyp_3156 m, hsum m, sub_self]
  have hz := h_step_hyp_26658 S.card γ (fun a => P (γ a)) h_inj_hyp_192 h_le_hyp_8336 hP0
  have hPi : P (β i) = 0 := by
    have h1 := hz (S.equivFin ⟨β i, h_log_le_hyp_288 i⟩)
    rw [hγ] at h1
    simpa only [Equiv.symm_apply_apply] using h1
  have hQi : ∑ i' ∈ Finset.univ.filter (fun i' => β i' = β i), Q i' = Q i := by
    rw [Finset.sum_eq_single i]
    · intro i' hi' coeff_ne_zero_of_val_lem
      exact absurd (hβ (Finset.mem_filter.1 hi').2) coeff_ne_zero_of_val_lem
    · intro hi
      exact absurd (by simp : i ∈ Finset.univ.filter fun i' => β i' = β i) hi
  have heq : ∑ j ∈ Finset.univ.filter (fun j => β' j = β i), Q' j = Q i := by
    have h1 := hPi
    rw [hP] at h1
    simp only at h1
    rw [hQi, sub_eq_zero] at h1
    exact h1.symm
  by_cases hex : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [← heq, Finset.sum_eq_single j]
    · intro j' hj' coeff_ne_zero_of_val_lem
      exact absurd (hβ' ((Finset.mem_filter.1 hj').2.trans hj.symm)) coeff_ne_zero_of_val_lem
    · intro hj'
      exact absurd (by simp [hj] : j ∈ Finset.univ.filter fun j' => β' j' = β i) hj'
  · exfalso
    push Not at hex
    rw [Finset.filter_false_of_mem (fun j _ => hex j), Finset.sum_empty] at heq
    exact hQ i heq.symm

theorem combinatorics_graph_prop_lem_64 (h_step_hyp_26658 : IsInjNeZeroPred4) (h_step_hyp_58228 : IsNatDegSumExistsPred2)
    {B N : ℕ → ℕ → ℕ} (hF : IsFinrankCoeffExistsPred8 B) (hS : SignThresholdWith N) :
    IsCoreArithmeticExistsPred362 (coreArithmeticDef_642 B N) (coreArithmeticDef_1368 B) := by
  intro k H a u hu r hr s β Q sumDef_264 h_not_hyp_198 M hM
  classical
  obtain ⟨K, _, _, σ, τ, IsPolyCoeffNatDegLePred6, hτ, polynomial_rings_eq_lem_148⟩ := hF k H a u hu
  obtain ⟨t, h_eq_hyp_2962, IsContExistsPred12, IsSchemesCurvesEqPred226, hD0, h_step_hyp_52604, h_log_hyp_264, hQb, h_step_hyp_12510⟩ := polynomial_rings_eq_lem_148 r hr
  obtain ⟨h_card_hyp_132, -, -⟩ := h_step_hyp_58228 k H a u hu r hr s β Q sumDef_264
  have h_step_hyp_10114 : ∀ i, ∃ j, σ (h_eq_hyp_2962 j) = β i ∧ C (σ IsSchemesCurvesEqPred226)⁻¹ * (IsContExistsPred12 j).map σ = Q i := fun i =>
    combinatorics_graph_exists_of_inj_lem h_step_hyp_26658 sumDef_264.1 sumDef_264.2.1 sumDef_264.2.2.1 h_step_hyp_12510.1 h_step_hyp_12510.2.1
      (fun m => (sumDef_264.2.2.2 m).symm.trans (h_step_hyp_12510.2.2.2 m)) i
  choose f h_lt_hyp_1162 h_mem_hyp_2654 using h_step_hyp_10114
  have h_step_hyp_26120 : ∀ i j, (Q i).coeff j = σ ((IsContExistsPred12 (f i)).coeff j * IsSchemesCurvesEqPred226⁻¹) := by
    intro i j
    rw [← h_mem_hyp_2654 i, coeff_C_mul, coeff_map, map_mul, map_inv₀]
    ring
  have h_eq_hyp_7622 : ∀ x : K, IsNormLePred10 (B k H) x → wittSubspaceDef_416 x ≤ B k H := by
    intro x hx
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    have h1 : IsNormLePred10 ((B k H : ℝ) + 1) x :=
      ⟨hx.1, fun σ' => (hx.2 σ').trans (by linarith)⟩
    have h2 := witt_subspace_eq_lem_1016 K 1 ((B k H : ℝ) + 1) ![x] (by linarith)
      (fun j => by fin_cases j; exact h1)
    have h3 : wittSubspaceDef_416 x = formHeight ![x] := rfl
    have h4 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < B k H + 1)
    rw [h3]
    linarith
  have hmul : ∀ x y : K, wittSubspaceDef_416 (x * y) ≤ wittSubspaceDef_416 x + wittSubspaceDef_416 y :=
    fun x y => (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K x y).1
  have hinv : ∀ x : K, wittSubspaceDef_416 x⁻¹ = wittSubspaceDef_416 x := fun x => by
    simpa using log_height_eq_lem_18 abelian_heights_eq_lem_248 K x (-1)
  have h_le_hyp_13670 : ∀ i j, wittSubspaceDef_416 ((IsContExistsPred12 (f i)).coeff j * IsSchemesCurvesEqPred226⁻¹) ≤ 2 * (B k H : ℝ) := by
    intro i j
    have h1 := hmul ((IsContExistsPred12 (f i)).coeff j) IsSchemesCurvesEqPred226⁻¹
    rw [hinv] at h1
    have h2 := h_eq_hyp_7622 _ (hQb (f i) j)
    have h3 := h_eq_hyp_7622 _ h_step_hyp_52604
    linarith
  obtain ⟨h_step_hyp_62296, h_step_hyp_31946⟩ : ∃ h_step_hyp_62296 : Fin s → K, h_step_hyp_62296 = fun i => h_eq_hyp_2962 (f i) := ⟨_, rfl⟩
  obtain ⟨eK, h_le_hyp_2834⟩ : ∃ eK : Fin s → K,
      eK = fun i => (IsContExistsPred12 (f i)).coeff (dominantDegree β Q) * IsSchemesCurvesEqPred226⁻¹ := ⟨_, rfl⟩
  have h_step_hyp_62212 : ∀ i, σ (h_step_hyp_62296 i) = β i := fun i => by rw [h_step_hyp_31946]; exact h_lt_hyp_1162 i
  have h_zmod_eq_hyp_50 : ∀ i, σ (eK i) = (Q i).coeff (dominantDegree β Q) := fun i => by
    rw [h_le_hyp_2834, h_step_hyp_26120]
  have hlead : ∀ m, dominantLead β Q m =
      (normSumDef_4 (fun i => σ (eK i)) (fun i => σ (h_step_hyp_62296 i)) (dominantModulus β) m).re := by
    intro m
    simp only [dominantLead, normSumDef_4, dominantIndices, h_step_hyp_62212, h_zmod_eq_hyp_50]
  have hα0 : ∀ i, h_step_hyp_62296 i ≠ 0 := fun i h0 => sumDef_264.2.1 i (by rw [← h_step_hyp_62212 i, h0, map_zero])
  have h_log_height_hyp_10 : ∀ i, wittSubspaceDef_416 (h_step_hyp_62296 i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    have h1 := h_eq_hyp_7622 _ (h_log_hyp_264 (f i))
    have hB0 : (0 : ℝ) ≤ B k H := Nat.cast_nonneg _
    rw [h_step_hyp_31946]; push_cast; linarith
  have h_step_hyp_53952 : ∀ i, wittSubspaceDef_416 (eK i) ≤ ((2 * B k H : ℕ) : ℝ) := fun i => by
    rw [h_le_hyp_2834]; push_cast; exact h_le_hyp_13670 i _
  have hneg : ∃ m₁, (normSumDef_4 (fun i => σ (eK i)) (fun i => σ (h_step_hyp_62296 i))
      (dominantModulus β) m₁).re < 0 := by
    obtain ⟨m₁, hm₁⟩ := h_not_hyp_198
    exact ⟨m₁, by rw [← hlead]; exact hm₁⟩
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508, h_supp_subset_hyp_12⟩ := finrank_exists_lem_12 σ τ hτ s (2 * B k H) h_step_hyp_62296 eK
    (dominantModulus β) hα0 h_log_height_hyp_10 h_step_hyp_53952 hneg M
  rw [← hlead] at h_supp_subset_hyp_12
  have hs : s ≤ k := by
    have h1 : ∑ _i : Fin s, 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_left 1 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  have h_le_hyp_12408 : dominantDegree β Q ≤ k := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : (Q i).natDegree + 1 ≤ ∑ i, ((Q i).natDegree + 1) :=
      Finset.single_le_sum (f := fun i => (Q i).natDegree + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hcard : (dominantIndices β).card ≤ k :=
    (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; exact hs)
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      obtain ⟨m₁, hm₁⟩ := h_not_hyp_198
      rw [dominantLead, dominantIndices, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, Complex.zero_re] at hm₁
      exact absurd hm₁ (lt_irrefl 0)
    · exact h0
  refine ⟨m, hm1, ?_, ?_⟩
  · refine lt_of_lt_of_le matrix_linear_eq_zero_lem_508 (Nat.add_le_add_left ?_ M)
    unfold coreArithmeticDef_1368
    exact le_trans (Finset.le_sup (f := fun d => abelianHeightsDef_464 s d (2 * B k H))
      (Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        abelianHeightsDef_464 n d (2 * B k H)) (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  have h_step_hyp_27176 : coreArithmeticDef_642 B N k H ≤ m := hM.trans hm1
  have h_eq_hyp_1912 : N k H ≤ m := (le_max_left _ _).trans h_step_hyp_27176
  have hTm : abelianHeightsDef_372 s (Module.finrank ℚ K) (2 * B k H) * k * k *
      3 ^ (Module.finrank ℚ K * (2 * B k H)) + 1 ≤ m := by
    refine le_trans (Nat.add_le_add_right ?_ 1) ((le_max_right _ _).trans h_step_hyp_27176)
    exact le_trans (Finset.le_sup (f := fun d => abelianHeightsDef_372 s d (2 * B k H) * k * k *
        3 ^ (d * (2 * B k H))) (Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)))
      (Finset.le_sup (f := fun n => (Finset.range (k.factorial + 1)).sup fun d =>
        abelianHeightsDef_372 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H)))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
  set e := dominantDegree β Q with he
  set ρ := dominantModulus β with hρ
  set MatrixLinearNs1858 := abelianHeightsDef_372 s (Module.finrank ℚ K) (2 * B k H) with hMg
  set Cb : ℝ := (3 : ℝ) ^ (Module.finrank ℚ K * (2 * B k H)) with h_step_hyp_9860
  have h_le_hyp_14280 : (0 : ℝ) < MatrixLinearNs1858 := by
    rw [hMg]
    exact Nat.cast_pos.2 (by unfold abelianHeightsDef_372 linearRecurrenceDef_18; positivity)
  have h_eq_hyp_6070 : (MatrixLinearNs1858 : ℝ) * k * k * Cb + 1 ≤ m := by
    rw [h_step_hyp_9860]; exact_mod_cast hTm
  have h_le_hyp_7378 : 0 ≤ Cb := by rw [h_step_hyp_9860]; positivity
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) ≤ (MatrixLinearNs1858 : ℝ) * k * k * Cb := by positivity
    linarith
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) ≤ (MatrixLinearNs1858 : ℝ) * k * k * Cb := by positivity
    linarith
  have h_ideal_mem_hyp_26 : ∀ i ∈ dominantIndices β, ‖β i‖ = ρ := fun i hi => (Finset.mem_filter.1 hi).2
  have h_lt_hyp_894 : 0 < ρ := by
    have h1 : ‖β ⟨0, hs0⟩‖₊ ≤ Finset.univ.sup fun i => ‖β i‖₊ :=
      Finset.le_sup (f := fun i => ‖β i‖₊) (Finset.mem_univ _)
    have h2 : ‖β ⟨0, hs0⟩‖ ≤ ρ := by
      rw [hρ, dominantModulus]; exact_mod_cast h1
    exact lt_of_lt_of_le (norm_pos_iff.2 (sumDef_264.2.1 _)) h2
  have h_norm_hyp_36 : ∀ i j, ‖(Q i).coeff j‖ ≤ Cb := by
    intro i j
    rw [h_step_hyp_26120, h_step_hyp_9860]
    refine ((witt_subspace_eq_lem_1154 K).2.2.2.2.2 σ _).trans ?_
    refine (Real.exp_le_exp.2 ?_).trans
      (exp_le_lem_622 (Module.finrank ℚ K * (2 * B k H)))
    push_cast
    exact mul_le_mul_of_nonneg_left (h_le_hyp_13670 i j) (Nat.cast_nonneg _)
  obtain ⟨IsCombinatoricsGraphLtPred14, h_step_hyp_54656⟩ : ∃ IsCombinatoricsGraphLtPred14 : ℂ, IsCombinatoricsGraphLtPred14 = ∑ i ∈ dominantIndices β,
      ∑ j ∈ Finset.range e, (Q i).coeff j * (m : ℂ) ^ j * β i ^ m := ⟨_, rfl⟩
  have core_arithmetic_prop_of_abs_lem_6 : dominantPart β Q m m = (m : ℝ) ^ e * dominantLead β Q m + IsCombinatoricsGraphLtPred14.re := by
    have hsplit : ∑ i ∈ dominantIndices β, (Q i).eval ((m : ℝ) : ℂ) * β i ^ m =
        ((m : ℝ) ^ e : ℝ) * ∑ i ∈ dominantIndices β, (Q i).coeff e * β i ^ m + IsCombinatoricsGraphLtPred14 := by
      rw [h_step_hyp_54656, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : (Q i).natDegree < e + 1 := by
        rw [he]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (Q i).natDegree) hi)
      rw [Complex.ofReal_natCast, eval_eq_sum_range' hdi, Finset.sum_range_succ, add_mul,
        Finset.sum_mul]
      push_cast
      ring
    rw [dominantPart, hsplit, Complex.add_re, Complex.re_ofReal_mul]
    rfl
  have h_abs_hyp_36 : ∀ i ∈ dominantIndices β, ∀ j ∈ Finset.range e,
      (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    intro i hi j hj
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, h_ideal_mem_hyp_26 i hi]
    have h_le_hyp_3750 : (m : ℝ) * (m : ℝ) ^ j ≤ (m : ℝ) ^ e := by
      rw [← pow_succ']; exact pow_le_pow_right₀ h_le_hyp_4530 (Finset.mem_range.1 hj)
    have h1 : ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) ≤ Cb * (m : ℝ) ^ e :=
      mul_le_mul (h_norm_hyp_36 i j) h_le_hyp_3750 (by positivity) h_le_hyp_7378
    calc (m : ℝ) * (‖(Q i).coeff j‖ * (m : ℝ) ^ j * ρ ^ m)
        = ‖(Q i).coeff j‖ * ((m : ℝ) * (m : ℝ) ^ j) * ρ ^ m := by ring
      _ ≤ Cb * (m : ℝ) ^ e * ρ ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg h_lt_hyp_894.le _)
      _ = Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have h_prod_mem_hyp_4 : (m : ℝ) * ‖IsCombinatoricsGraphLtPred14‖ ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by
    have hX : 0 ≤ Cb * ((m : ℝ) ^ e * ρ ^ m) := by positivity
    have hce : ((dominantIndices β).card : ℝ) * e ≤ k * k := by
      exact_mod_cast Nat.mul_le_mul hcard h_le_hyp_12408
    calc (m : ℝ) * ‖IsCombinatoricsGraphLtPred14‖
        ≤ (m : ℝ) * ∑ i ∈ dominantIndices β, ∑ j ∈ Finset.range e,
            ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          refine mul_le_mul_of_nonneg_left ?_ hm0.le
          rw [h_step_hyp_54656]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ = ∑ i ∈ dominantIndices β, ∑ j ∈ Finset.range e,
            (m : ℝ) * ‖(Q i).coeff j * (m : ℂ) ^ j * β i ^ m‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ dominantIndices β, ∑ _j ∈ Finset.range e, Cb * ((m : ℝ) ^ e * ρ ^ m) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h_abs_hyp_36 i hi j hj
      _ = ((dominantIndices β).card : ℝ) * e * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ k * k * (Cb * ((m : ℝ) ^ e * ρ ^ m)) := mul_le_mul_of_nonneg_right hce hX
      _ = k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) := by ring
  have hP0 : 0 < (m : ℝ) ^ e * ρ ^ m := by positivity
  have ideal_iff_lem_88 : (k : ℝ) * k * Cb < m / MatrixLinearNs1858 := by
    rw [lt_div_iff₀ h_le_hyp_14280]
    linarith
  have h1 : (m : ℝ) * dominantLead β Q m ≤ -(ρ ^ m) * (m / MatrixLinearNs1858) := by
    have h2 : (m : ℝ) * (-(ρ ^ m) / MatrixLinearNs1858) = -(ρ ^ m) * (m / MatrixLinearNs1858) := by ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left h_supp_subset_hyp_12 hm0.le
  have h3 : (m : ℝ) * IsCombinatoricsGraphLtPred14.re ≤ k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hm0.le).trans h_prod_mem_hyp_4
  have h4 : (m : ℝ) ^ e * ((m : ℝ) * dominantLead β Q m) ≤
      (m : ℝ) ^ e * (-(ρ ^ m) * (m / MatrixLinearNs1858)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg hm0.le _)
  have h5 : (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / MatrixLinearNs1858) < 0 :=
    mul_neg_of_pos_of_neg hP0 (by linarith)
  have e1 : (m : ℝ) * dominantPart β Q m m =
      (m : ℝ) ^ e * ((m : ℝ) * dominantLead β Q m) + (m : ℝ) * IsCombinatoricsGraphLtPred14.re := by
    rw [core_arithmetic_prop_of_abs_lem_6]; ring
  have e2 : (m : ℝ) ^ e * (-(ρ ^ m) * (m / MatrixLinearNs1858)) + k * k * Cb * ((m : ℝ) ^ e * ρ ^ m) =
      (m : ℝ) ^ e * ρ ^ m * (k * k * Cb - m / MatrixLinearNs1858) := by ring
  have hV : dominantPart β Q m m < 0 := by
    have core_arithmetic_eq_lem_23628 : (m : ℝ) * dominantPart β Q m m < 0 := by linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg hm0.le hcon]
  have h_step_hyp_63322 := hS k H a u hu r hr s β Q sumDef_264 hs0 m h_eq_hyp_1912
  by_contra hcon
  push Not at hcon
  have hu0 : (0 : ℝ) ≤ u (skolemPeriod k * m + r) := by exact_mod_cast hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hV.le]

theorem combinatorics_graph_prop_lem_538 (h_step_hyp_26658 : IsInjNeZeroPred4) (h_step_hyp_58228 : IsNatDegSumExistsPred2)
    (hF : IsComputableExistsPred228) (hS : SignThresholdEffective) : IsComputableExistsPred28 := by
  obtain ⟨B, hBc, hB⟩ := hF
  obtain ⟨N, h_le_hyp_4490, hN⟩ := hS
  exact ⟨coreArithmeticDef_642 B N, coreArithmeticDef_1368 B, computable_prop_lem_132 hBc h_le_hyp_4490,
    computable_prop_lem_128 hBc, combinatorics_graph_prop_lem_64 h_step_hyp_26658 h_step_hyp_58228 hB hN⟩

end Arithmetic2.Roth.Positivity
