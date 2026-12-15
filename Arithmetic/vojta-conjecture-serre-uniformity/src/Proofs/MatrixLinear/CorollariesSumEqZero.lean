module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part2
import Proofs.CombinatoricsGraph.ModularFormCombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma sum_eq_zero_of_has_sum_lem_2 {p A r : ℕ} (hp : 0 < p) {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → ℂ}
    (hb : ∀ i (τ : ℍ), HasSum (fun k => β i k * Function.Periodic.qParam p τ ^ k)
      (Function.Periodic.qParam p τ ^ A * b i τ))
    {c : Fin r → ℂ} (h : ∀ τ, ∑ i, c i * b i τ = 0) (k : ℕ) : ∑ i, c i * β i k = 0 := by
  refine ModularForm.combinatorics_graph_eq_zero_of_has_sum_lem hp (d := fun k => ∑ i, c i * β i k)
    (fun τ => ?_) k
  have hs := hasSum_sum (s := Finset.univ) fun i _ => (hb i τ).mul_left (c i)
  have he : ∑ i, c i * (Function.Periodic.qParam p τ ^ A * b i τ) =
      Function.Periodic.qParam p τ ^ A * ∑ i, c i * b i τ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he, h τ, mul_zero] at hs
  convert hs using 1
  funext n
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ConvexMeasureNs256.sum_eq_of_matrix_det_lem_22 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det = t) (a a' : ℕ) :
    ∑ i, ∑ i', m (-ψ) i i' * β i a * β i' a' = ∑ i, ∑ i', m ψ i i' * β i a * β i' a' := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have diff_det_eq_of_matrix_lem_6 : (-ψ).det = t := by
    rw [Matrix.det_neg, Fintype.card_fin, hψ]
    ring
  have h_eq_hyp_1778 : ∀ τ₁ τ₂, R (-ψ) τ₁ τ₂ = R ψ τ₁ τ₂ := by
    intro τ₁ τ₂
    have h := (hR.convex_measure_eq_of_cont_lem_46 ψ 1 (-1) τ₁ τ₂ hψ).1
    simpa [Matrix.map_neg, Matrix.map_one, Int.cast_zero, Int.cast_one] using h
  set c : Fin r → Fin r → ℂ := fun i i' => (m (-ψ) i i' : ℂ) - m ψ i i' with hc
  have h_eq_hyp_9734 : ∀ τ₁ τ₂, ∑ i, ∑ i', c i i' * b i τ₁ * b i' τ₂ = 0 := by
    intro τ₁ τ₂
    have h1 := hR.tensor (-ψ) τ₁ τ₂ diff_det_eq_of_matrix_lem_6
    have h2 := hR.tensor ψ τ₁ τ₂ hψ
    rw [h_eq_hyp_1778] at h1
    simp only [hc, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
  have matrix_linear_eq_lem_5150 : ∀ i (τ : ℍ), HasSum (fun k => (β i k : ℂ) * Function.Periodic.qParam p τ ^ k)
      (Function.Periodic.qParam p τ ^ A * b i τ) := fun i => (hR.expansion i).2
  have core_arithmetic_exists_lem_630 : ∀ τ₂, ∑ i, (∑ i', c i i' * b i' τ₂) * (β i a : ℂ) = 0 := fun τ₂ =>
    sum_eq_zero_of_has_sum_lem_2 hp matrix_linear_eq_lem_5150 (fun τ₁ => by
      rw [← h_eq_hyp_9734 τ₁ τ₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i' _ => by ring) a
  have h2 : ∑ i', (∑ i, c i i' * (β i a : ℂ)) * (β i' a' : ℂ) = 0 :=
    sum_eq_zero_of_has_sum_lem_2 hp matrix_linear_eq_lem_5150 (fun τ₂ => by
      rw [← core_arithmetic_exists_lem_630 τ₂]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring) a'
  have h3 : ∑ i, ∑ i', c i i' * (β i a : ℂ) * (β i' a' : ℂ) = 0 := by
    rw [← h2]
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  apply Subtype.ext
  push_cast
  simp only [hc, sub_mul, Finset.sum_sub_distrib] at h3
  exact sub_eq_zero.mp h3

end Corollaries
