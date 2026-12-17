import Proofs.Polynomial.PolyLaurentLinearMapEq
import Proofs.Polynomial.PolyLaurentSubmodule6

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

variable {k : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩} {φ : A}

theorem AuxNs146.aux_sym_385 {b : Fin k → A} (hb : AuxNs146 φ b) (h : A) (β : ℂ) (ρ : ℝ) :
    ∃ M : ℝ, ∀ x : A →ₐ[ℂ] ℂ, x φ ∈ ball β ρ → ‖x h‖ ≤ M := by
  obtain ⟨C, N, hC, hM⟩ := hb.aux_sym_1741 h
  refine ⟨C * (1 + (‖β‖ + ρ) ^ 2) ^ N, fun x hx => (hM x).trans ?_⟩
  have h₁ : ‖x φ‖ ≤ ‖β‖ + ρ := norm_le_of_mem_closedBall (ball_subset_closedBall hx)
  gcongr

theorem eq_of_poly_complex_lem_12 {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable) (hk : p.natDegree = k)
    (hb : BijOn (fun x => x f) (aux_sym_8060 φ T) (p.rootSet ℂ)) : (aux_sym_8060 φ T).ncard = k := by
  rw [← hb.injOn.ncard_image, hb.image_eq, ← hk,
    ← card_rootSet_eq_natDegree (K := ℂ) hp (IsAlgClosed.splits _), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card]

theorem matrix_det_eq_of_poly_lem_4 {f : A} {T : ℂ} {p : ℂ[X]} (hp : p.Separable)
    (hb : BijOn (fun x => x f) (aux_sym_8060 φ T) (p.rootSet ℂ)) (h : Fin k → A) (v : ℂ → Fin k → ℂ)
    (aux_sym_6589 : ∀ x ∈ aux_sym_8060 φ T, ∀ a, v (x f) a = x (h a)) :
    (Matrix.of fun a a' => (p.roots.map fun Y => v Y a * v Y a').sum).det = aux_decl_156 φ h T := by
  classical
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  rw [Matrix.of_apply, Matrix.of_apply, finsum_mem_eq_of_bijOn (g := fun Y => v Y a * v Y a') _ hb
    fun x hx => by rw [aux_sym_6589 x hx, aux_sym_6589 x hx], rootSet_def, finsum_mem_coe_finset, aroots_def, Algebra.algebraMap_self,
    Polynomial.map_id, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, (nodup_roots hp).dedup]

end aux_sym_5167.aux_sym_7962.AuxNs5282
