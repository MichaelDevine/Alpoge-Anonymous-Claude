module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasurableMeasureIntegrableEq59
public import Proofs.Measure.MeasureFilterDistLe23
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_284 (w : AuxNs1686 L) {σ : Type} (u : σ → w.W.M.F) (l : List σ) :
    aux_sym_2804 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => aux_sym_2804 (u i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_4249.aux_sym_1256.AuxNs4126.aux_le_lem_3726 _ _).trans (add_le_add le_rfl ih)

theorem le_of_finset_lem_146 (w : AuxNs1686 L) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) :
    aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ i ∈ s, aux_sym_2804 (u i) := by
  unfold aux_sym_4518
  refine (aux_le_lem_284 w u s.toList).trans (le_of_eq ?_)
  exact Finset.sum_map_toList s fun i => aux_sym_2804 (u i)

theorem le_of_alg_hom_log_lem_2 (w : AuxNs1686 L) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3532 sc q a) (ha : ∀ τ', a τ' = 0) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) {Γ : Type} [Fintype Γ]
    (Z : aux_sym_1797 → Γ) (aux_sym_5944 : Loc Z) (hcard : Real.log (Fintype.card Γ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ 8)⁻¹)
    (hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T) :
    aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W Z) ≤ 1 / sc.T := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.aux_sym_1729.le
  have aux_sym_5952 : ∀ τ', aux_sym_2804 ((J τ').Y X) ≤ √(100 * sc.e * sc.T) := by
    intro τ'
    have hg := AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J τ') hX
    have h_step_44196 : integralNnrealFinsetDef sc.n (a τ') (a τ') = 0 := by rw [ha τ']; simp [integralNnrealFinsetDef]
    rw [h_step_44196, sub_zero] at hg
    rw [← Real.sqrt_sq (aux_sym_6881 ((J τ').Y X))]
    exact Real.sqrt_le_sqrt (le_trans (le_abs_self _) hg)
  have hM : aux_sym_2804 (w.aux_sym_8035 J X) ≤ sc.T * √(100 * sc.e * sc.T) := by
    unfold AuxNs1686.aux_sym_8035
    refine (le_of_finset_lem_146 w _ _).trans ?_
    refine (Finset.sum_le_sum fun τ' _ => aux_sym_5952 τ').trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _)
  have hF : aux_sym_2804 (aux_sym_9505 w.W Z) ≤ √sc.T := by
    rw [← Real.sqrt_sq (aux_sym_6881 (aux_sym_9505 w.W Z)), aux_eq_lem_12804 aux_sym_5944]
    exact Real.sqrt_le_sqrt ((aux_sym_9833.log_card_le_lem_38 aux_sym_5944).trans hcard)
  have h_step_14050 : sc.e * sc.T ^ 8 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have aux_sym_10464 : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have key : 100 * sc.e * sc.T * sc.T ≤ (1 / sc.T ^ 2) ^ 2 := by
    rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
    calc 100 * sc.e * sc.T * sc.T * sc.T ^ (2 * 2) = 100 * (sc.e * sc.T ^ 6) := by ring
      _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 6) := mul_le_mul_of_nonneg_right aux_sym_10464 (by positivity)
      _ = sc.e * sc.T ^ 8 := by ring
      _ ≤ 1 := h_step_14050
  have hs : √(100 * sc.e * sc.T) * √sc.T ≤ 1 / sc.T ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    calc √(100 * sc.e * sc.T * sc.T) ≤ √((1 / sc.T ^ 2) ^ 2) := Real.sqrt_le_sqrt key
      _ = 1 / sc.T ^ 2 := Real.sqrt_sq (by positivity)
  calc aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W Z) ≤ |aux_sym_6129 (w.aux_sym_8035 J X) (aux_sym_9505 w.W Z)| := le_abs_self _
    _ ≤ aux_sym_2804 (w.aux_sym_8035 J X) * aux_sym_2804 (aux_sym_9505 w.W Z) := aux_le_lem_2748 _ _
    _ ≤ (sc.T * √(100 * sc.e * sc.T)) * √sc.T :=
        mul_le_mul hM hF (aux_sym_6881 _) (by positivity)
    _ = sc.T * (√(100 * sc.e * sc.T) * √sc.T) := by ring
    _ ≤ sc.T * (1 / sc.T ^ 2) := mul_le_mul_of_nonneg_left hs h_step_41466.le
    _ = 1 / sc.T := by field_simp

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs129
