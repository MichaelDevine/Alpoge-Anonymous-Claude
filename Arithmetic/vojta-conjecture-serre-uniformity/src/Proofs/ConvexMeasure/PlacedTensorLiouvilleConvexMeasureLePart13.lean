module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R}
open CoreArithmeticNs3666

private theorem convex_measure_le_lem_3000 (V x y : M.F) : BddBelow (Set.range fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

private theorem convex_measure_le_lem_456 {L : Type*} [CoreArithmeticExtendNs4 L] {c d S : L} (hc : c = ⊤ ∨ c = ⊥ ∨ c = d)
    (h : d ≤ S ∨ S ≤ d) : c ≤ S ∨ S ≤ c := by
  rcases hc with rfl | rfl | rfl
  exacts [.inr le_top, .inl bot_le, h]

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs) {V : M.F} (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
include hC

theorem abs_le_lem_2006 (x : M.F) : tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 V) = tensorLiouvilleDef_126 x V :=
  C.matrix_linear_eq_lem_7500 x fun j a => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    exacts [.inr le_top, .inl bot_le, (le_total a t).imp (V.anti ·) (V.anti ·)]

private theorem convex_measure_le_lem_640 {x : M.F} {A : ℝ≥0} (hx : FilteredRingGrading.ConvexMeasureNs78 x A) (y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) := by
  classical
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = V.step a by
    simpa only [exists_or, exists_const] using hC j
  refine (FilteredRingGrading.convex_measure_le_lem_3726 (Finset.univ.image g) (2 * A) V x y).trans ?_
  have IsConvexMeasureExistsPred82 := fun j a => convex_measure_le_lem_456 (hg j)
    (FilteredRingGrading.convex_measure_le_lem_4368 (FilteredRingGrading.convex_measure_le_lem_1352 (Finset.univ.image g) (2 * A)) V (g j) a)
  have hX := fun j a => convex_measure_le_lem_456 (hg j)
    (FilteredRingGrading.convex_measure_le_lem_3462 _ hx V (Finset.mem_image_of_mem g (Finset.mem_univ j)) a)
  generalize FilteredRingGrading.comp _ (FilteredRingGrading.convex_measure_le_lem_1352 (Finset.univ.image g) (2 * A)) V = Z at IsConvexMeasureExistsPred82 hX ⊢
  have iso : dist (C.convex_measure_eq_lem_2172 (y ⊞₂ Z)) (C.convex_measure_eq_lem_2172 (x ⊞₂ Z)) = dist (y ⊞₂ Z) (x ⊞₂ Z) :=
    FilteredRingGrading.convex_measure_eq_lem_2630 _ _ _ (C.matrix_linear_eq_lem_7500 _ hX)
  have box : ∀ z, C.convex_measure_eq_lem_2172 (z ⊞₂ Z) = C.convex_measure_eq_lem_2172 z ⊞₂ C.convex_measure_eq_lem_2172 Z := fun z =>
    C.core_arithmetic_le_of_poly_lem_2.core_arithmetic_eq_lem_24402 (C.matrix_linear_eq_lem_7500 z IsConvexMeasureExistsPred82)
  rw [dist_comm, ← iso, box, box, dist_comm]
  simpa only [dist_self, add_zero] using convex_measure_eq_lem_7224 _ (C.convex_measure_eq_lem_2172 Z) _ (C.convex_measure_eq_lem_2172 Z)

theorem convex_measure_le_lem_832 (x y : M.F) :
    ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤ dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) := by
  have lim : Tendsto (fun n : ℕ => dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) + 2 * dist x (x.convex_measure_le_lem_8 n)) atTop
      (𝓝 (dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y))) := by
    simpa using ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 x).const_mul 2).const_add (dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y))
  refine ge_of_tendsto' lim fun n => ?_
  have h₁ := convex_measure_le_lem_640 C hC (FilteredRingGrading.convex_measure_prop_lem_1338 x n) y
  have h₂ : (⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V)) - dist x (x.convex_measure_le_lem_8 n) ≤
      ⨅ t : ℝ≥0, dist (x.convex_measure_le_lem_8 n ⊞₂ t • V) (y ⊞₂ t • V) := le_ciInf fun t => by
    have := convex_measure_eq_lem_7224 x (t • V) (x.convex_measure_le_lem_8 n) (t • V)
    rw [dist_self, add_zero] at this
    linarith [ciInf_le (convex_measure_le_lem_3000 V x y) t, dist_triangle (x ⊞₂ t • V) (x.convex_measure_le_lem_8 n ⊞₂ t • V) (y ⊞₂ t • V)]
  have h₃ : dist (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 (x.convex_measure_le_lem_8 n)) ≤ dist x (x.convex_measure_le_lem_8 n) := by
    simpa [ConvexMeasureClassesNs.tensor_liouville_eq_lem_750] using C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul x (x.convex_measure_le_lem_8 n)
  linarith [dist_triangle_left (C.convex_measure_eq_lem_2172 (x.convex_measure_le_lem_8 n)) (C.convex_measure_eq_lem_2172 y) (C.convex_measure_eq_lem_2172 x)]
end ConvexMeasureClassesNs

theorem convex_measure_exists_lem_264 {W : M.F} (hW : (Set.range W.step).Finite) : ∃ (C : M.ConvexMeasureClassesNs) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊥ ∨ ∃ a, C.c j = W.step a) ∧ C.convex_measure_eq_lem_2172 W = C.matrixLinearDef_390 v := by
  obtain ⟨n, β, mono, top, eq⟩ := FilteredRingGrading.convex_measure_le_lem_3354 hW
  let c : Fin (n + 2) → M.Sub Unit := Fin.snoc (fun i => W.step (β i)) ⊥
  have cast : ∀ i, c i.castSucc = W.step (β i) := fun i => Fin.snoc_castSucc ..
  have last : c (Fin.last _) = ⊥ := Fin.snoc_last ..
  have anti : Antitone c := fun i j h => by
    induction j using Fin.lastCases with
    | last => rw [last]; exact bot_le
    | cast j =>
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (h.trans_lt (Fin.castSucc_lt_last j)).ne
      rw [cast, cast]
      exact W.anti (mono.monotone (Fin.castSucc_le_castSucc_iff.1 h))
  refine ⟨⟨n + 1, c, anti, (cast 0).trans top, last⟩, β, fun j => ?_,
    ConvexMeasureClassesNs.matrix_linear_eq_lem_13276 _ (fun j => (cast j).le) fun j a ha => ?_⟩
  · induction j using Fin.lastCases with
    | last => exact .inl last
    | cast j => exact .inr ⟨_, cast j⟩
  · rw [eq a]
    refine iSup₂_le fun i hi => (cast i).ge.trans (anti ?_)
    exact Fin.succ_le_castSucc_iff.2 (mono.lt_iff_lt.1 (ha.trans_le hi))

theorem convex_measure_exists_lem_218 (V : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ (C : M.ConvexMeasureClassesNs) (v : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ dist (C.convex_measure_eq_lem_2172 V) (C.matrixLinearDef_390 v) < ε := by
  obtain ⟨W, fin, steps, sum_ne_zero_of_abs_lem⟩ := V.convex_measure_exists_lem_60 hε
  obtain ⟨C, v, hC, e⟩ := convex_measure_exists_lem_264 fin
  refine ⟨C, v, fun j => ?_, ?_⟩
  · rcases hC j with h | ⟨a, h⟩
    · exact .inr (.inl h)
    · rw [h]; exact steps a
  · rw [← e]
    exact lt_of_le_of_lt (by simpa [ConvexMeasureClassesNs.tensor_liouville_eq_lem_750] using C.core_arithmetic_le_of_poly_lem_2.convex_measure_le_lem_844.dist_le_mul V W) sum_ne_zero_of_abs_lem
end ConvexMeasureNs826

end PlacedTensorLiouville
