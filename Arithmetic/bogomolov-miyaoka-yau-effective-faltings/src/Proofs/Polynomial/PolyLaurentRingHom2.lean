import Proofs.Polynomial.PolyLaurentSubmoduleLt
import Proofs.Polynomial.PolyLaurentSubmodule4
import Proofs.Polynomial.PolyLaurentSubmodule2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_14048 : auxDef_6367 := by
  intro cl aux_sym_8265 fl aux_sym_7835 dg g k C hC hn hk
  obtain ⟨e, he⟩ := aux_lem_44 cl hC
  have hA := aux_sym_8265.1 g C hC
  have aux_sym_3898 : ∀ j, 2 * g ≤ j → j ∉ C.aux_sym_7455 := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have h_step_16576 : ∀ j (hj : 2 * g ≤ j), AuxNs2916 j (e ⟨j, aux_sym_3898 j hj⟩).1 := fun j hj => by
    simpa using sum_of_finset_lem_9 cl hC e he hj (aux_sym_3898 j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (h_step_16576 k (by omega)) (h_step_16576 (k + 1) (by omega))
  obtain ⟨a, ha⟩ := aux_lem_9777 aux_sym_7835 e _ hb₀.aux_lem_5575 ((Finset.range k).subtype (· ∉ C.aux_sym_7455))
    ⟨k, aux_sym_3898 k (by omega)⟩
  have hφ := sum_of_finset_lem_9 cl hC e he (by omega) (aux_sym_3898 k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (h_step_16576 (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (submodule_subalgebra_eq_lem cl aux_sym_8265 hC e he _ (subalgebra_complex_eq_of_ideal_lem h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (submodule_subalgebra_eq_lem cl aux_sym_8265 hC e he _ (subalgebra_complex_eq_of_ideal_lem h₄) (by omega) (by omega)) β h

end aux_sym_5167.aux_sym_7962.AuxNs5282
