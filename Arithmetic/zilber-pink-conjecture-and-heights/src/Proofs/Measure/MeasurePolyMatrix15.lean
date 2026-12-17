module

public import Proofs.Measure.MeasurePolyMatrixDefs7
public import Proofs.Matrix.MatrixSubgroupEq
public import Proofs.Measure.MeasurePolyFilterLe5
import Proofs.Polynomial.PolyMatrixSubmoduleMem2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : aux_sym_3844.{0} K}

theorem AuxNs2888.aux_lem_30961 (S : AuxNs2888 M) {m : ℕ} (hS : S.toAuxStruct56.AuxNs1071 m) {k : ℕ} (D D' : AuxStruct29 M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = aux_sym_439 (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.AuxNs99 ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.aux_sym_1808 (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_step_6270 : ∀ f' g', IsCoprime f' g' →
      auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.aux_sym_228.aux_sym_347 (s, 1) =
      ((auxDef_1133 (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.aux_sym_1808 (polyCoeffEvalDef_11 f g s) ⊞₂ D.aux_sym_228.aux_sym_347 (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (AuxNs5370.aux_injective_lem_197 hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := poly_sum_le_of_finset_lem n Finset.univ _ l hb
  have key {f g} := le_of_poly_finset_lem_9 (f := f) (g := g) hb hG h h' hd
  have fib {f g} := AuxNs5370.nnreal_eq_of_poly_finset_lem (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases aux_sym_5649 : f * y = g * x
  · rw [(key hfg).1 aux_sym_5649, fib hfg aux_sym_5649 s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := h_step_6270 f₀ g₀ h₀; have h2 := (key hfg).2 aux_sym_5649
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [aux_sym_10020.zero_smul']

end aux_sym_4249.aux_sym_1256
