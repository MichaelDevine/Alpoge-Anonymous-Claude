module

public import Proofs.ConvexMeasure.ConvexMeasureNs534ConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

def ConvexMeasureSetsNs (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def cardDef_6 (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem convex_measure_mem_lem_278 (N : Finset (OnePoint K)) : ConvexMeasureSetsNs (cardDef_6 N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [cardDef_6]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem ConvexMeasureSetsNs.convex_measure_mem_lem_12 (h : ConvexMeasureSetsNs nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem ConvexMeasureSetsNs.sum_mem_lem_2 (h : ConvexMeasureSetsNs nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem ConvexMeasureSetsNs.convex_measure_prop_lem_12 [DecidableEq (OnePoint K)] (h : ConvexMeasureSetsNs nd N) (r : OnePoint K ↪ OnePoint K) :
    ConvexMeasureSetsNs (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem ConvexMeasureSetsNs.core_arithmetic_exists_lem_738 {k' : ℕ} {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : ConvexMeasureSetsNs nd N)
    (h' : ConvexMeasureSetsNs matrix_linear_eq_zero_lem_434 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, matrix_linear_eq_zero_lem_434 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.convex_measure_mem_lem_12 v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (h _).1 hN
  exact hw ⟨v, matrix_linear_eq_zero_lem_434.injective ((he v).trans core_arithmetic_eq_lem_15176)⟩
end Sets

variable [Infinite K] (h : ConvexMeasureSetsNs nd N) (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
include h

theorem ConvexMeasureSetsNs.convex_measure_eq_lem_220 (R : ℕ) : cardDef_78 N z R s = IsArtinGaloisEqZeroPred12 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, combinatorics_graph_eq_lem_462⟩ := h.core_arithmetic_exists_lem_738 (convex_measure_mem_lem_278 N) subset_rfl
  exact artin_galois_eq_lem_9698 (matrix_linear_eq_zero_lem_434 := cardDef_6 N) (y' := fun v => z (cardDef_6 N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (combinatorics_graph_eq_lem_462 w hw ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 w)).elim

theorem ConvexMeasureSetsNs.convex_measure_eq_lem_2654 (Λ : ConvexMeasureNs412 K) : primeDef_116 Λ N z s = convexMeasureDef_512 Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.convex_measure_prop_lem_12 (convexMeasureDef_408 Λ f)).convex_measure_eq_lem_220 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.matrix_linear_exists_of_poly_lem f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, convexMeasureDef_408, Function.Embedding.coeFn_mk, Λ.abs_eq_lem_736] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    convexMeasureDef_844 p N z s = convexMeasureDef_170 p nd (fun v => z (nd v)) s := by
  rw [convexMeasureDef_844, h.convex_measure_eq_lem_2654, convexMeasureDef_170]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
