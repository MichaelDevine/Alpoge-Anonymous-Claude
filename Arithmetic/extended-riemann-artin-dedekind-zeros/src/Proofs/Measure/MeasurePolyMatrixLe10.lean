module
public import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Polynomial.PolyMatrixDetEq36
import Proofs.Measure.MeasurePolyMatrixEq17
import Proofs.Polynomial.PolyDetPrimeEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem aux_le_lem_2016 (D : AuxStruct29 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.aux_sym_10349 (aux_sym_1536 g)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (c : AuxStruct209 M) :
    D.aux_sym_228.auxDef_7978 c / ξ ≤ c.aux_sym_281 g (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) :=
  AuxNs231.aux_le_lem_2016 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) c
theorem aux_sym_1771 (hM : M.aux_sym_127 = 1) (D : AuxStruct29 M k) (hk : 2 ≤ k) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0)
    (hoff : D.aux_sym_10349 (-g 0 1, g 0 0)) (ξ : ℝ≥0) (hξ : (k : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0) (z' : M.F) (R' : ℕ)
    (hz : AuxNs2652 z' R') : let x := (D.aux_sym_347 (-g 0 1, g 0 0)).aux_sym_2728
    aux_sym_2804 x ^ 2 / ξ - dist z'.aux_sym_2728 (ξ⁻¹ • x) * aux_sym_2804 x ≤
      (D.h hM).matrixDef_241 g z' R' - z'.aux_sym_181 * ∑ v, (D.z v).aux_sym_181 := by
  intro x
  have h_step_23817 : D.aux_sym_228.aux_sym_347 (aux_sym_1536 g) = D.aux_sym_347 (-g 0 1, g 0 0) := D.aux_eq_lem_13012 hoff
  have h_step_47938 : (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_181 = ∑ v, (D.z v).aux_sym_181 := D.sum_eq_lem_765 hoff.1
  have key := AuxNs231.dist_le_lem_313 (hg := hg) (D := D) (hk := hk) (hoff := hoff) (hξ := hξ) (h0 := h0) hM z'
  rw [AuxStruct209.aux_eq_lem_10030 hg _ hz, h_step_47938, h_step_23817] at key
  change _ ≤ D.aux_sym_228.matrixDef_241 g z' R' - _
  linarith
theorem nnreal_eq_lem_23 (Λ : AuxNs1460 K) (D D' : AuxStruct29 M k) (hg : ∀ v a, D.g v 0 a = Λ.φ (D'.g v 0 a))
    (hz : ∀ v, D'.z v = (Λ.q : ℝ≥0) • D.z v) (p : K × K) (hp : p ≠ 0) :
    D'.aux_sym_228.aux_sym_347 p = (Λ.q : ℝ≥0) • D.aux_sym_228.aux_sym_347 (Λ.φ p.1, Λ.φ p.2) := by
  simpa only [Λ.aux_sym_5963] using
    AuxNs231.nnreal_eq_lem_81 (AuxNs231.aux_lem_21326 Λ) D D' (fun v a => (hg v a).trans (Λ.aux_sym_5963 _)) hz hp
theorem aux_decl_111 (P i : ℕ) [Fact P.Prime] [CharP K P] [PerfectRing K P] (D D' : AuxStruct29 M k) (p : K × K) (hp : p ≠ 0)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ P ^ i) (hz : ∀ v, D'.z v = ((P : ℝ≥0) ^ i) • D.z v) :
    D'.aux_sym_228.aux_sym_347 p = ((P : ℝ≥0) ^ i) • D.aux_sym_228.aux_sym_347 (p.1 ^ P ^ i, p.2 ^ P ^ i) := by
  rw [AuxNs231.nnreal_eq_lem_81 (AuxNs231.of_prime_lem_41 (K := K) P i) D D' hg
    (fun v => by rw [hz v]; push_cast; rfl) hp]
  push_cast
  rfl
end aux_sym_10033
end aux_sym_4249
