module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs3894

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module


theorem artin_galois_eq_of_rep_lem {G : Type*} [Group G] [Fintype G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (H : Subgroup G) (g : G) :
    ρ.character g * artinGaloisDef_1276 H 1 g = combinatorics_graph_prop_lem_596 H (fun h => ρ.character (h : G)) g := by
  have hc : ∀ x : G, ρ.character (x⁻¹ * g * x) = ρ.character g := by
    intro x; rw [mul_assoc, Representation.char_mul_comm, mul_inv_cancel_right]
  simp only [artinGaloisDef_1276, combinatorics_graph_prop_lem_596, MonoidHom.one_apply, Units.val_one]
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [hc]

end ArtinDedekindLSeries
