module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMemPart2
public import Proofs.ConvexMeasure.HeightsAbsPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666 ConvexMeasureNs2062

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} {S : ConvexMeasureNs30 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.MatrixLinearNs1734}
variable {w w' Θ : S.X}

theorem WittSubspaceNs282.convex_measure_le_lem_4264 (h : S.WittSubspaceNs282 T) (hz : S.matrixLinearDef_14.Top (P₀ R) z) : S.ArtinGaloisNs2456 z T ≤ 0 := by
  unfold ArtinGaloisNs2456 convexMeasureDef_440; linarith [hz (S.core_arithmetic_eq_lem_154 T), h.convex_measure_le_lem_1394]

theorem CoreArithmeticNs236.convex_measure_eq_zero_lem_4 (hz : S.matrixLinearDef_14.Top (P₀ R) z) (h : S.CoreArithmeticNs236 z T) (h' : S.CoreArithmeticNs236 z T') :
    S.CoreArithmeticNs236 z (T ⊔ T') ∧ S.CoreArithmeticNs236 z (T ⊓ T') ∧ S.logPrimeSumDef T T' = 0 := by
  have hs := h.1.convex_measure_le_lem_3336 h'.1 z
  have h₁ := (h.1.abs_eq_lem_14 h'.1).convex_measure_le_lem_4264 hz
  have h₂ := (h.1.convex_measure_prop_lem_8 h'.1).convex_measure_le_lem_4264 hz
  have h₃ := h.1.convex_measure_le_lem_1680 h'.1
  rw [h.2, h'.2] at hs
  exact ⟨⟨h.1.abs_eq_lem_14 h'.1, by linarith⟩, ⟨h.1.convex_measure_prop_lem_8 h'.1, by linarith⟩, by linarith⟩

theorem convex_measure_iff_lem_238 (e : S.matrixLinearDef_14.ν (P₀ R) w = S.matrixLinearDef_14.ν (P₀ R) w') :
    S.CoreArithmeticNs236 w T ↔ S.CoreArithmeticNs236 w' T := by
  unfold CoreArithmeticNs236 ArtinGaloisNs2456 convexMeasureDef_440; rw [e]

theorem convex_measure_le_lem_2924 (hw : S.matrixLinearDef_14.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ ConvexMeasureNs1358.tensorLiouvilleDef_126 w Θ)
    (r : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w Θ) (r' : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.CoreArithmeticNs236 w' T) (h' : S.CoreArithmeticNs236 w T') {c₀ c₁ : ℝ} (lo : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 Θ).step c₀)
    (hi' : (S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') ⊓ (S.IsCoreArithmeticEqPred10 Θ).step c₁ ≤ S.IsSubmoduleIffPred T') :
    S.logPrimeSumDef T T' ≤ (c₁ - c₀) * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') := by
  obtain ⟨h_step_hyp_7150, h_lin_indep_not_hyp⟩ := witt_subspace_eq_lem_2346 (R := R)
  have up : ∀ {V : S.MatrixLinearNs1734}, S.WittSubspaceNs282 V → S.ArtinGaloisNs2456 (w ⊞ Θ) V ≤ ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 V) Θ := fun {V} hV => by
    unfold ArtinGaloisNs2456 convexMeasureDef_440; linarith [ConvexMeasureNs1562.Top.IsAbsPropPred h_step_hyp_7150 h_lin_indep_not_hyp hw hD hi (S.core_arithmetic_eq_lem_154 V), hV.convex_measure_le_lem_1394]
  have deriv_norm_integral_le_lem_2 : ∀ {z V}, S.CoreArithmeticNs236 z V → S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) z Θ →
      ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 V) Θ ≤ S.ArtinGaloisNs2456 (z ⊞ Θ) V := fun {z V} hV separable_eq_lem_16 => by
    have := hV.2; unfold ArtinGaloisNs2456 convexMeasureDef_440 at this ⊢; linarith [separable_eq_lem_16 (S.core_arithmetic_eq_lem_154 V)]
  have h_le_hyp_13528 := deriv_norm_integral_le_lem_2 h r'
  rw [e, h.1.convex_measure_le_lem_3492] at h_le_hyp_13528
  have h_eq_hyp_8110 := deriv_norm_integral_le_lem_2 h' r
  rw [h'.1.convex_measure_le_lem_3492] at h_eq_hyp_8110
  have us := up (h.1.abs_eq_lem_14 h'.1)
  rw [(h.1.abs_eq_lem_14 h'.1).convex_measure_le_lem_3492, S.convex_measure_eq_lem_4752] at us
  have tensor_liouville_eq_lem_620 := up (h.1.convex_measure_prop_lem_8 h'.1)
  rw [(h.1.convex_measure_prop_lem_8 h'.1).convex_measure_le_lem_3492, S.convex_measure_eq_lem_2728] at tensor_liouville_eq_lem_620
  have a₁ := FilteredRingGrading.convex_measure_le_lem_2190 (le_sup_right : S.IsSubmoduleIffPred T' ≤ S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') hi'
  have a₀ : c₀ * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') ≤ _ - _ := FilteredRingGrading.convex_measure_le_lem_3450 inf_le_left lo
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T')
  rw [show val (S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') - val (S.IsSubmoduleIffPred T') = rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') by
    unfold rel; linarith] at a₁
  linarith [h.1.convex_measure_le_lem_3336 h'.1 (w ⊞ Θ), sub_mul c₁ c₀ (rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T'))]

theorem sum_le_lem_1176 (hw : S.matrixLinearDef_14.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ ConvexMeasureNs1358.tensorLiouvilleDef_126 w Θ)
    (r : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w Θ) (r' : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ)
    (h : S.CoreArithmeticNs236 w' T) (h' : S.CoreArithmeticNs236 w T') {c₀ c₁ : ℝ} (lo : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 Θ).step c₀)
    (hi' : (S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') ⊓ (S.IsCoreArithmeticEqPred10 Θ).step c₁ ≤ S.IsSubmoduleIffPred T') {ι : Type} [Fintype ι]
    {u : ι → ℕ → ℕ} {g : ι → ℝ} (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) :
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') ≤
      ∑ f, S.mvpolyPolySuppDef (u f) (g f) T T' := by
  have h₂ := h.1.sum_le_lem_496 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith [convex_measure_le_lem_2924 hw hD hi r r' e h h' lo hi']

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
