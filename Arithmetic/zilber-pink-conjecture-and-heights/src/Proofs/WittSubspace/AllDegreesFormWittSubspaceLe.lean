import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticAbs
import Proofs.WittSubspace.AllDegreesFormWitt26
import Proofs.CoreArithmetic.AllDegreesFormLogNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart3
import Proofs.CoreArithmetic.CombinatoricsGraphNs812AbsLe2342

namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville Arithmetic2.E Arithmetic2.E.CoreArithmeticNs2322
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem witt_subspace_le_lem_1042 : IsCoreArithmeticEqPred2650 := by
  intro D P hD hP F _ _ T J h_le_hyp_2188 h_step_hyp_14294 hτ matrix_eq_zero_lem_168
  have hk : 1 ≤ T.k := h_le_hyp_2188.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := hD T.dep T.n k' h_le_hyp_2188.ne h_le_hyp_2188.dep
    (by have := h_le_hyp_2188.card.1; omega) (by have := h_le_hyp_2188.card.2.1; omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ := core_arithmetic_lt_lem_844 T.k (D k') m s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  have hH : MatrixLinearNs104 T s m := ⟨h_le_hyp_2188, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩
  intro M hM h_matrix_hyp_10
  have h_lt_hyp_1466 : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((log_ne_zero_lem_22 M).trans h_matrix_hyp_10) (by exact_mod_cast hk)
  have h_step_hyp_27176 : logNorm M ≤ (m : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, norm_le_lem_540, hy⟩ := hP F T s m J hH h_step_hyp_14294 matrix_eq_zero_lem_168 M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, h_step_hyp_39300, h_step_hyp_40530, hU, h_step_hyp_39358, h_eq_hyp_9184, h_le_hyp_3124,
    hR⟩ := hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_step_hyp_31792⟩ := core_arithmetic_lt_lem_570 T.k (D k') m p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, wittDef_2 p T.n τ, s.N * σ, hpq, witt_subspace_prop_lem_608 h_step_hyp_39300, hkp, h_le_hyp_13218, prop_fld_854,
    fun y' hy' => ?_⟩
  have h_step_hyp_10548 : ∀ v l', (q : WittSubspaceNs46 p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    witt_eq_lem_56 (h_le_hyp_2188.dep l').1 (h_le_hyp_2188.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have h_mem_hyp_2608 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_step_hyp_10548 T.o l'
    rw [hV.zero, hV.small T.o h_le_hyp_2188.zero] at h
    simpa using h
  have h_eq_hyp_5212 := core_arithmetic_mem_lem_792 hτ h_lt_hyp_600 hV
  have h_eq_hyp_3988 := core_arithmetic_prop_of_abs_zmod_lem L hH h_eq_hyp_5212 ξ Z w σ _ h_mem_hyp_2608 (hR _ h_step_hyp_10548)
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ ξ σ l Z w y' h_step_hyp_40530 hU h_step_hyp_39358 h_step_hyp_31792 h_le_hyp_3124
  have h_lt_hyp_936 : 0 < wittSubspaceDef_712 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h_ne_zero_hyp_608) (Nat.cast_nonneg _)
  have hatom : ∀ a : CoreArithmeticNs2806 T.ι T.V, absDef_456 (ArtinGaloisJoinNs.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T h_le_hyp_2188 k' (by omega) r hr
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧
      logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨core_arithmetic_exists_lem_828, core_arithmetic_eq_lem_3242⟩ := h_eq_hyp_5212 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := matrix_linear_eq_lem_8968 f hf
    have prop_fld_1940 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg core_arithmetic_exists_lem_828 hg0,
      ((mul_le_mul core_arithmetic_eq_lem_3242 hgk hg0 zero_le_one).trans_eq (one_mul _)).trans prop_fld_1940⟩
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_le_lem_3812 T.k (D k') m _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have ht := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19132 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S) (wittSubspaceDef_966 ξ Z w σ s _ f.P))
    (fun f => ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S)
      (wittSubspaceDef_966 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => finrankDef_26 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => finrankDef_26 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (wittSubspaceDef_966 ξ Z w σ s _ r.S) (wittSubspaceDef_966 ξ Z w σ s _ (r.K T.o)))
    (finrankDef_26 p T.dep (s.N * σ) y' r.S (r.K T.o)) (wittSubspaceDef_712 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => by
      obtain ⟨-, -, h_step_hyp_22166, h_le_hyp_9422, h_step_hyp_35426⟩ := matrix_linear_eq_lem_8968 f hf
      exact ⟨h_step_hyp_43110 _ _ hS h_step_hyp_22166 (by rw [h_step_hyp_46938]; omega),
        h_step_hyp_43110 _ _ hS h_step_hyp_35426 (by rw [h_step_hyp_46938, hatom]; omega)⟩)
    (h_eq_hyp_3988 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

end Arithmetic2.AllDegreesForm
