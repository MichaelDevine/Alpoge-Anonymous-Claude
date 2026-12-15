module
public import Proofs.ConvexMeasure.ConvexMeasureNs534ConvexMeasureEqPart2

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
  ⟨fun core_arithmetic_eq_lem_15176 => ⟨N.equivFin ⟨v, core_arithmetic_eq_lem_15176⟩, by simp [cardDef_6]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem ConvexMeasureSetsNs.convex_measure_mem_lem_12 (h : ConvexMeasureSetsNs nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem ConvexMeasureSetsNs.sum_mem_lem_2 (h : ConvexMeasureSetsNs nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem ConvexMeasureSetsNs.convex_measure_prop_lem_12 [DecidableEq (OnePoint K)] (h : ConvexMeasureSetsNs nd N) (r : OnePoint K ↪ OnePoint K) :
    ConvexMeasureSetsNs (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem ConvexMeasureSetsNs.core_arithmetic_exists_lem_738 {k' : ℕ} {matrix_linear_eq_zero_lem_434 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : ConvexMeasureSetsNs nd N)
    (h' : ConvexMeasureSetsNs matrix_linear_eq_zero_lem_434 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, matrix_linear_eq_zero_lem_434 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, matrix_linear_eq_zero_lem_434 w ∉ N := by
  have hx : ∀ v, ∃ w, matrix_linear_eq_zero_lem_434 w = nd v := fun v => (h' (nd v)).1 (sub (h.convex_measure_mem_lem_12 v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, matrix_linear_eq_zero_lem_434.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : ConvexMeasureSetsNs nd N) (z : OnePoint K → CoreArithmeticNs2402 M) (s : OnePoint K)
include h

theorem ConvexMeasureSetsNs.convex_measure_eq_lem_220 (R : ℕ) : cardDef_78 N z R s = IsArtinGaloisEqZeroPred12 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.core_arithmetic_exists_lem_738 (convex_measure_mem_lem_278 N) subset_rfl
  refine (artin_galois_eq_lem_7720 (cardDef_6 N) (fun v => z (cardDef_6 N v)) R s (cardDef_34 N z R)
    (fun v => artin_galois_eq_zero_lem_36 (cardDef_6 N) (fun v => z (cardDef_6 N v)) R v) fun _ => rfl).trans ?_
  refine artin_galois_eq_lem_9698 nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((convex_measure_mem_lem_278 N).convex_measure_mem_lem_12 w) (hout w hw)

theorem ConvexMeasureSetsNs.convex_measure_eq_lem_2654 (Λ : ConvexMeasureNs412 K) : primeDef_116 Λ N z s = convexMeasureDef_512 Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.convex_measure_prop_lem_12 (convexMeasureDef_408 Λ f)).convex_measure_eq_lem_220 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.matrix_linear_exists_of_poly_lem f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => IsArtinGaloisEqZeroPred12 (nd.trans (convexMeasureDef_408 Λ f)) y (f * Λ.q ^ f) (Λ.matrix_linear_exists_of_poly_lem f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.matrix_linear_exists_of_poly_lem f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.abs_eq_lem_736]

theorem ConvexMeasureSetsNs.convex_measure_eq_of_prime_lem_8 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    convexMeasureDef_844 p N z s = convexMeasureDef_170 p nd (fun v => z (nd v)) s := by
  unfold convexMeasureDef_844 convexMeasureDef_170
  rw [h.convex_measure_eq_lem_2654 z s]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs534
