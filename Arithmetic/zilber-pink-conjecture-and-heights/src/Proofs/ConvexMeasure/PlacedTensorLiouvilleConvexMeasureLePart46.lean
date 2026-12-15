module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R}
open CoreArithmeticNs3666

private theorem convex_measure_le_lem_456 {L : Type*} [CoreArithmeticExtendNs4 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [Or.inr le_top, Or.inl bot_le, h]

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem abs_le_lem_2006 (x : M.F) : tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 V) = tensorLiouvilleDef_126 x V := by
  refine C.matrix_linear_eq_lem_7500 x fun j a => ?_
  rcases hC j with h | h | ⟨b, h⟩ <;> rw [h]
  exacts [Or.inr le_top, Or.inl bot_le, (le_total a b).imp (V.anti ·) (V.anti ·)]

private theorem convex_measure_le_lem_640 {x : M.F} {A : ℝ≥0} (hx : FilteredRingGrading.ConvexMeasureNs78 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) := by
  have hg : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a := fun j => by
    rcases hC j with h | h | ⟨a, h⟩
    exacts [⟨0, .inl h⟩, ⟨0, .inr (.inl h)⟩, ⟨a, .inr (.inr h)⟩]
  choose g hg using hg
  set s := Finset.univ.image g
  set W := FilteredRingGrading.comp _ (FilteredRingGrading.convex_measure_le_lem_1352 s (2 * A)) V
  have hxW : ∀ j a, C.c j ≤ (x ⊞₂ W).step a ∨ (x ⊞₂ W).step a ≤ C.c j := fun j a =>
    convex_measure_le_lem_456 (hg j) (FilteredRingGrading.convex_measure_le_lem_3462 s hx V (by simp [s]) a)
  have hW : ∀ j a, C.c j ≤ W.step a ∨ W.step a ≤ C.c j := fun j a =>
    convex_measure_le_lem_456 (hg j) (FilteredRingGrading.convex_measure_le_lem_4368 _ V (g j) a)
  have prod_prop_lem (z : M.F) : C.convex_measure_eq_lem_2172 (z ⊞₂ W) = C.convex_measure_eq_lem_2172 z ⊞₂ C.convex_measure_eq_lem_2172 W := by
    simpa [tensor_liouville_eq_lem_750] using
      C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_24402 (x := z) (y := W) (by simpa [tensor_liouville_eq_lem_750] using C.matrix_linear_eq_lem_7500 z hW)
  have hn (z : M.F) : norm_integral_eq_of_measurable_lem (C.convex_measure_eq_lem_2172 z) = norm_integral_eq_of_measurable_lem z := by simpa [tensor_liouville_eq_lem_750] using C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_6048 z
  have hdist : dist (x ⊞₂ W) (y ⊞₂ W) = dist (C.convex_measure_eq_lem_2172 (x ⊞₂ W)) (C.convex_measure_eq_lem_2172 (y ⊞₂ W)) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, hn, hn, convex_measure_eq_lem_500 (C.convex_measure_eq_lem_2172 _),
      C.matrix_linear_eq_lem_7500 _ hxW, convex_measure_eq_lem_500]
  refine (FilteredRingGrading.convex_measure_le_lem_3726 s (2 * A) V x y).trans ?_
  rw [hdist, prod_prop_lem, prod_prop_lem]
  simpa using convex_measure_eq_lem_7224 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 W) (C.convex_measure_eq_lem_2172 y) (C.convex_measure_eq_lem_2172 W)

theorem convex_measure_le_lem_832 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, A, -, hz, hxz⟩ := FilteredRingGrading.convex_measure_exists_lem_16 x (half_pos hε)
  have hshift : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x z ≤
      ⨅ t : ℝ≥0, dist (z ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have h := convex_measure_eq_lem_7224 x (t • V) z (t • V)
    rw [dist_self, add_zero] at h
    refine sub_le_iff_le_add.2 ((ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ t).trans ?_)
    linarith [dist_triangle (x ⊞₂ t • V) (z ⊞₂ t • V) (y ⊞₂ t • V)]
  linarith [C.convex_measure_le_lem_640 hC hz y, dist_triangle (C.convex_measure_eq_lem_2172 z) (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y),
    dist_comm x z, (by simpa [tensor_liouville_eq_lem_750] using C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul z x :
      dist (C.convex_measure_eq_lem_2172 z) (C.convex_measure_eq_lem_2172 x) ≤ dist z x)]
end ConvexMeasureClassesNs

theorem convex_measure_exists_lem_264 {W : M.F} (hW : (Set.range W.step).Finite) :
    ∃ (C : M.ConvexMeasureClassesNs) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.convex_measure_eq_lem_2172 W = C.matrixLinearDef_390 v := by
  obtain ⟨n, β, hβ, htop, hrep⟩ := FilteredRingGrading.convex_measure_le_lem_3354 hW
  let c : Fin (n + 2) → M.Sub Unit := fun k => ⨆ i : Fin (n + 1), ⨆ _ : (k : ℕ) ≤ i, W.step (β i)
  have core_arithmetic_le_lem_1066 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (k : ℕ) ≤ i → W.step (β i) ≤ c k :=
    fun k i h => le_iSup₂ (f := fun (i : Fin (n + 1)) (_ : (k : ℕ) ≤ i) => W.step (β i)) i h
  have log_abs_le_lem_110 : ∀ (k : Fin (n + 2)) (i : Fin (n + 1)), (i : ℕ) ≤ k → c k ≤ W.step (β i) :=
    fun k i h => iSup₂_le fun i' h' => W.anti (hβ.monotone (Fin.le_def.2 (h.trans h')))
  let C : M.ConvexMeasureClassesNs :=
    { n := n + 1, c := c
      anti := fun k k' h =>
        iSup₂_mono' fun i hi => ⟨i, (Fin.le_def.1 h).trans hi, le_rfl⟩
      first := top_unique (htop ▸ core_arithmetic_le_lem_1066 0 0 (by simp))
      last := bot_unique (iSup₂_le fun i hi => by simp at hi; omega) }
  refine ⟨C, β, fun k => ?_, C.matrix_linear_eq_lem_13276 (fun j => log_abs_le_lem_110 _ j (by simp)) fun j a h => ?_⟩
  · by_cases hk : (k : ℕ) ≤ n
    · refine Or.inr ⟨β ⟨k, by omega⟩, le_antisymm (log_abs_le_lem_110 _ _ le_rfl) ?_⟩
      rw [hrep]
      exact iSup₂_le fun i hi => core_arithmetic_le_lem_1066 k i (hβ.le_iff_le.1 hi)
    · exact Or.inl (bot_unique (iSup₂_le fun i hi => by omega))
  · rw [hrep a]
    exact iSup₂_le fun i hi => core_arithmetic_le_lem_1066 _ i (by simpa using hβ.lt_iff_lt.1 (h.trans_le hi))

theorem convex_measure_exists_lem_218 (V : M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : M.ConvexMeasureClassesNs) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.convex_measure_eq_lem_2172 V) (C.matrixLinearDef_390 v) < ε := by
  obtain ⟨W, hfin, hW, hVW⟩ := FilteredRingGrading.convex_measure_exists_lem_60 V hε
  obtain ⟨C, v, hC, hgr⟩ := convex_measure_exists_lem_264 hfin
  refine ⟨C, v, fun j => (hC j).elim (.inr ∘ .inl) fun ⟨a, h⟩ => h ▸ hW a, ?_⟩
  rw [← hgr]
  simpa [ConvexMeasureClassesNs.tensor_liouville_eq_lem_750] using (C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul V W).trans_lt (by simpa using hVW)
end ConvexMeasureNs826

end PlacedTensorLiouville
