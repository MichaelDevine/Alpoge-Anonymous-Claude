module

public import Proofs.Measure.MeasurePolyMatrixDefs2
public import Proofs.Measure.MeasurePolyMatrixEq10
public import Proofs.Measure.MeasurePolyFilterLe
import Proofs.Polynomial.PolyMatrixRingHomMem2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : aux_sym_3844.{0} K}

theorem AuxNs2888.aux_lem_30961 (S : AuxNs2888 M) {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) {k : ℕ} (D D' : AuxStruct29 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = aux_sym_439 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.AuxNs99 ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.aux_sym_1808 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_step_6270 : ∀ f' g', IsCoprime f' g' → auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.aux_sym_228.aux_sym_347 (s, 1) = ((auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.aux_sym_1808 (polyCoeffEvalDef_11 f g s) ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    AuxNs5370.aux_injective_lem_197 hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := poly_sum_le_of_finset_lem n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @AuxNs5370.nnreal_eq_of_poly_finset_lem _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have aux_sym_10411 := le_of_poly_finset_lem_9 hb hG h h' hd hfg
  by_cases aux_sym_5649 : f * y = g * x
  · rw [aux_sym_10411.1 aux_sym_5649, split hfg aux_sym_5649 s]
    congr 3
  ·
    obtain ⟨f', g', hc, h_step_12140⟩ := AuxNs5370.aux_lem_52 (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, AuxNs5370.finset_eq_lem_11, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (AuxNs5370.aux_ne_zero_lem_532 b n) (AuxNs5370.aux_ne_zero_lem_532 b n) hd.symm
    have aux_sym_9131 := h_step_6270 f' g' hc
    rw [(le_of_poly_finset_lem_9 hb hG h h' hd hc).1 h_step_12140] at aux_sym_9131
    have low := aux_sym_10411.2 aux_sym_5649
    obtain rfl : G = 0 := by omega
    rw [split hc h_step_12140 s, Int.toNat_eq_zero.2 (by omega)]
    simp
end aux_sym_4249.aux_sym_1256
