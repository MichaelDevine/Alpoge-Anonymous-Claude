import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10
import Proofs.MatrixLinear.LinearRecurrenceNs130MatrixLinearNs1936

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {k : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩} {φ : A}

theorem LinearRecurrenceNs4.witt_subspace_exists_lem_6 {b : Fin k → A} (hb : LinearRecurrenceNs4 φ b) (h : A) (β : ℂ) (ρ : ℝ) :
    ∃ M : ℝ, ∀ x : A →ₐ[ℂ] ℂ, x φ ∈ ball β ρ → ‖x h‖ ≤ M := by
  obtain ⟨C, N, hC, hM⟩ := hb.abelian_heights_le_lem_190 h
  refine ⟨C * (1 + (‖β‖ + ρ) ^ 2) ^ N, fun x hx => (hM x).trans ?_⟩
  have h₁ : ‖x φ‖ ≤ ‖β‖ + ρ := norm_le_of_mem_closedBall (ball_subset_closedBall hx)
  gcongr

theorem ncard_eq_of_separable_nat_deg_lem {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable) (hk : p.natDegree = k)
    (hb : BijOn (fun x => x f) (matrix_linear_nonempty_lem_12 φ T) (p.rootSet ℂ)) : (matrix_linear_nonempty_lem_12 φ T).ncard = k := by
  rw [← hb.injOn.ncard_image, hb.image_eq, ← hk,
    ← card_rootSet_eq_natDegree (K := ℂ) hp (IsAlgClosed.splits _), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem matrix_det_eq_of_separable_lem {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable)
    (hb : BijOn (fun x => x f) (matrix_linear_nonempty_lem_12 φ T) (p.rootSet ℂ)) (h : Fin k → A) (v : ℂ → Fin k → ℂ)
    (core_arithmetic_eq_lem_15176 : ∀ x ∈ matrix_linear_nonempty_lem_12 φ T, ∀ a, v (x f) a = x (h a)) :
    (Matrix.of fun a a' => (p.roots.map fun Y => v Y a * v Y a').sum).det = matrixMatrixDef_4 φ h T := by
  classical
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, finsum_mem_eq_of_bijOn (g := fun Y => v Y a * v Y a') _ hb
    fun x hx => by rw [core_arithmetic_eq_lem_15176 x hx, core_arithmetic_eq_lem_15176 x hx], rootSet_def, finsum_mem_coe_finset, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, (nodup_roots hp).dedup]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
