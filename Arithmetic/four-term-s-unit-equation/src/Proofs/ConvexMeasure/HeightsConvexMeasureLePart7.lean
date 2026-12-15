module

public import Proofs.ConvexMeasure.HeightsIndexLogSumMem
public import Proofs.ConvexMeasure.HeightsAbs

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
  have h₁ : S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 T) z ≤ S.D (S.core_arithmetic_eq_lem_154 T) := hz _
  have h₂ := h.convex_measure_le_lem_1394
  rw [ArtinGaloisNs2456]
  linarith

theorem CoreArithmeticNs236.convex_measure_eq_zero_lem_4 (hz : S.matrixLinearDef_14.Top (P₀ R) z) (h : S.CoreArithmeticNs236 z T) (h' : S.CoreArithmeticNs236 z T') :
    S.CoreArithmeticNs236 z (T ⊔ T') ∧ S.CoreArithmeticNs236 z (T ⊓ T') ∧ S.logPrimeSumDef T T' = 0 := by
  have h₁ := h.1.convex_measure_le_lem_3336 h'.1 z
  have h₂ := (h.1.abs_eq_lem_14 h'.1).convex_measure_le_lem_4264 hz
  have h₃ := (h.1.convex_measure_prop_lem_8 h'.1).convex_measure_le_lem_4264 hz
  have h₄ := h.1.convex_measure_le_lem_1680 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.abs_eq_lem_14 h'.1, by linarith⟩, ⟨h.1.convex_measure_prop_lem_8 h'.1, by linarith⟩, by linarith⟩

theorem convex_measure_iff_lem_238 (e : S.matrixLinearDef_14.ν (P₀ R) w = S.matrixLinearDef_14.ν (P₀ R) w') : S.CoreArithmeticNs236 w T ↔ S.CoreArithmeticNs236 w' T := by
  unfold CoreArithmeticNs236 ArtinGaloisNs2456 convexMeasureDef_440
  rw [e]

theorem convex_measure_le_lem_2924 (hw : S.matrixLinearDef_14.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ ConvexMeasureNs1358.tensorLiouvilleDef_126 w Θ)
    (r : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w Θ) (r' : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.CoreArithmeticNs236 w' T)
    (h' : S.CoreArithmeticNs236 w T') {c₀ c₁ : ℝ} (lo : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 Θ).step c₀)
    (hi' : (S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') ⊓ (S.IsCoreArithmeticEqPred10 Θ).step c₁ ≤ S.IsSubmoduleIffPred T') :
    S.logPrimeSumDef T T' ≤ (c₁ - c₀) * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') := by
  have up : ∀ {V : S.MatrixLinearNs1734}, S.WittSubspaceNs282 V → S.ArtinGaloisNs2456 (w ⊞ Θ) V ≤ CoreArithmeticNs3666.tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred V)) (S.IsCoreArithmeticEqPred10 Θ) := fun {V} hV => by
    have h₁ : S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 V) (w ⊞ Θ) ≤ S.D (S.core_arithmetic_eq_lem_154 V) + ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 V) Θ :=
      hw.IsAbsPropPred witt_subspace_eq_lem_2346.1 witt_subspace_eq_lem_2346.2 hD hi (S.core_arithmetic_eq_lem_154 V)
    have h₂ := hV.convex_measure_le_lem_1394
    rw [ArtinGaloisNs2456, ← hV.convex_measure_le_lem_3492]
    linarith
  have low : ∀ {v : S.X} {V : S.MatrixLinearNs1734}, S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) v Θ → S.CoreArithmeticNs236 v V →
      CoreArithmeticNs3666.tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S.IsSubmoduleIffPred V)) (S.IsCoreArithmeticEqPred10 Θ) ≤ S.ArtinGaloisNs2456 (v ⊞ Θ) V := fun {v V} hr hV => by
    have h₁ : S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 V) v + ConvexMeasureNs1358.tensorLiouvilleDef_126 (S.core_arithmetic_eq_lem_154 V) Θ ≤ S.convexMeasureDef_440 (S.core_arithmetic_eq_lem_154 V) (v ⊞ Θ) := hr _
    have h₂ := hV.2
    rw [ArtinGaloisNs2456] at h₂ ⊢
    rw [← hV.1.convex_measure_le_lem_3492]
    linarith
  have h₁ := h.1.convex_measure_le_lem_3336 h'.1 (w ⊞ Θ)
  have h₂ := up (h.1.abs_eq_lem_14 h'.1)
  have h₃ := up (h.1.convex_measure_prop_lem_8 h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := FilteredRingGrading.convex_measure_le_lem_2190 le_sup_right hi'
  have h₇ := FilteredRingGrading.convex_measure_le_lem_3450 (inf_le_left (b := S.IsSubmoduleIffPred T')) lo
  rw [e] at h₄
  rw [convex_measure_eq_lem_4752] at h₂
  rw [convex_measure_eq_lem_2728] at h₃
  rw [← convex_measure_eq_zero_lem_872] at h₆
  rw [← rel] at h₇
  linarith

theorem sum_le_lem_1176 (hw : S.matrixLinearDef_14.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ ConvexMeasureNs1358.tensorLiouvilleDef_126 w Θ)
    (r : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w Θ) (r' : S.matrixLinearDef_14.ConvexMeasureNs108 (P₀ R) w' Θ) (e : (w' ⊞ Θ : S.X) = w ⊞ Θ) (h : S.CoreArithmeticNs236 w' T)
    (h' : S.CoreArithmeticNs236 w T') {c₀ c₁ : ℝ} (lo : S.IsSubmoduleIffPred T ≤ (S.IsCoreArithmeticEqPred10 Θ).step c₀)
    (hi' : (S.IsSubmoduleIffPred T ⊔ S.IsSubmoduleIffPred T') ⊓ (S.IsCoreArithmeticEqPred10 Θ).step c₁ ≤ S.IsSubmoduleIffPred T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (CoreArithmeticNs226.fin (u f)).ConvexMeasureSitesNs2 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (CoreArithmeticNs226.fin (u f)).ArtinGaloisNs2326 R (.fin (u f'))) :
    (∑ f, (CoreArithmeticNs226.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.IsSubmoduleIffPred T) (S.IsSubmoduleIffPred T') ≤ ∑ f, S.mvpolyPolySuppDef (u f) (g f) T T' := by
  have h₁ := convex_measure_le_lem_2924 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.sum_le_lem_496 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith

end ConvexMeasureNs30
end PlacedTensorLiouville.Heights
