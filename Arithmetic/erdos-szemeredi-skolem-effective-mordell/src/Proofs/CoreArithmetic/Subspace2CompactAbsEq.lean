module
public import Proofs.WittSubspace.Subspace2NormExistsPred8

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Complex

private lemma compact_abs_eq_lem (n : ℕ) : IsCompact {x : Fin n → ℂ | IsNormEqPred x} := by
  have h : {x : Fin n → ℂ | IsNormEqPred x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [IsNormEqPred, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma cont_abs_eq_lem_12 {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | IsNormEqPred x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma cont_abs_eq_lem_14 {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => prodDef_58 x b) {x | IsNormEqPred x} := by
  unfold prodDef_58
  exact continuousOn_finsetProd _ fun k _ => cont_abs_eq_lem_12 k (b k)

private lemma cont_abs_eq_lem_6 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (sumDef_626 c e x).re + t * sumDef_182 D x) {x | IsNormEqPred x} := by
  unfold sumDef_626 sumDef_182
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (cont_abs_eq_lem_14 _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((cont_abs_eq_lem_12 k _).add (cont_abs_eq_lem_12 k _))

private def coreArithmeticDef_1712 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma core_arithmetic_prop_lem_2504 {n : ℕ} {x : Fin n → ℂ} (hx : IsNormEqPred x) (δ : Fin n → ℤ)
    (θ : ℝ) : IsNormEqPred (coreArithmeticDef_1712 x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma core_arithmetic_eq_lem_22762 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : coreArithmeticDef_1712 x δ 0 = x := by
  funext k
  simp [coreArithmeticDef_1712]

private lemma core_arithmetic_eq_lem_23716 {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : coreArithmeticDef_1712 x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma sum_eq_lem_2516 {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    prodDef_58 (coreArithmeticDef_1712 x δ θ) b =
      prodDef_58 x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [prodDef_58, core_arithmetic_eq_lem_23716, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma has_deriv_sum_mem_lem {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma sum_eq_lem_2030 {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    sumDef_626 c e (coreArithmeticDef_1712 x δ θ) = ∑ i, c i * prodDef_58 x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [sumDef_626, sum_eq_lem_2516, mul_assoc]

private lemma sum_eq_lem_1860 {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    sumDef_182 D (coreArithmeticDef_1712 x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [sumDef_182, core_arithmetic_eq_lem_23716, ← Finset.sum_add_distrib, re_sum]

private lemma core_arithmetic_eq_of_norm_lem_10 {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma core_arithmetic_eq_lem_14700 (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem abs_eq_lem_910 : IsSumExistsPred150 := by
  intro s m c e h_eq_hyp_6764 D t ht
  have coeff_ne_zero_of_val_lem : ({x | IsNormEqPred x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, h_step_hyp_16180, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    (compact_abs_eq_lem s).exists_isMinOn coeff_ne_zero_of_val_lem (cont_abs_eq_lem_6 c e D t)
  refine ⟨x, h_step_hyp_16180, fun y hy => artin_galois_exists_of_submodule_matrix_lem hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * prodDef_58 x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => sumDef_626 c e (coreArithmeticDef_1712 x δ θ) with hF
  have h_diff_hyp_104 : HasDerivAt F (I * S) 0 := by
    have h := has_deriv_sum_mem_lem Finset.univ (fun i => c i * prodDef_58 x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, sum_eq_lem_2030, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have h_eq_hyp_4996 : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (has_deriv_sum_mem_lem Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (has_deriv_sum_mem_lem Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h_diff_hyp_104.add (h_eq_hyp_4996.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (sumDef_626 c e (coreArithmeticDef_1712 x δ θ')).re + t * sumDef_182 D (coreArithmeticDef_1712 x δ θ') := by
      intro θ'
      simp only [hF, hP, sum_eq_lem_1860, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, core_arithmetic_eq_lem_22762]
    exact artin_galois_exists_of_submodule_matrix_lem (core_arithmetic_prop_lem_2504 h_step_hyp_16180 δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h_diff_hyp_104
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact h_eq_hyp_6764 _ (core_arithmetic_prop_lem_2504 h_step_hyp_16180 δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [core_arithmetic_eq_of_norm_lem_10 (h_step_hyp_16180 j)] at h2 ⊢
  exact core_arithmetic_eq_lem_14700 S _ D ht hD.ne' h1 h2

end Arithmetic2.Roth.Subspace2
