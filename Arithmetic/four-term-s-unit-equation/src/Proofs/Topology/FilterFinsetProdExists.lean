module

public import Proofs.Matrix.MatrixFilterLogLe
public import Proofs.Topology.TendstoNhdsFilter10
public import Proofs.Topology.PrimeTendstoEventuallyExists
public import Proofs.Topology.PrimeFilterLogMem
public import Proofs.Topology.PrimeEventuallyFilter3
public import Proofs.Topology.TendstoEventuallyNhdsNonempty

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65

theorem aux_exists_lem_587 (C : MinimalFlatLiouvilleBundle) (Z : AuxNs3874 C.F) : ∃ Δ, AuxNs6835 aux_sym_1917.AuxNs423 (integralCardDef Z.F) Δ := by
  refine exists_of_prime_finset_lem _ fun I E P hP => ?_
  refine aux_lem_29288 I E _ (Z.aux_lem_3318 I E) (Z.of_finset_lem_36 I E) P hP (primeFinsetDef_3 C Z I E) (fun ℓ hℓ => ?_)
    (of_prime_finset_lem C Z P hP)
  have hp := hP ℓ hℓ
  rw [aux_eq_lem_10191 C hp Z]
  set Φ := finsetDef_350 C hp Z I E
  exact ⟨⟨Φ.aux_lem_27985, Φ.aux_lem_10726, Φ.aux_lem_10318 hp.ne_zero (aux_eq_lem_10208 C hp), Φ.aux_lem_28255, Φ.aux_lem_4057, Φ.aux_lem_5193,
    Φ.aux_sym_2672 Z⟩, Φ.aux_lem_975, Φ.aux_lem_3918⟩

theorem aux_lem_22691 (C : MinimalFlatLiouvilleBundle) (Z : AuxNs3874 C.F) : auxDef_520 :=
  let ⟨Δ, hΔ⟩ := aux_exists_lem_587 C Z
  ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

theorem aux_decl_200 (C : MinimalFlatLiouvilleBundle) : auxDef_520 :=
  let ⟨Z⟩ := aux_nonempty_lem_88 C.F (C.aux_sym_5556 _ C.mem)
  aux_lem_22691 C Z

end aux_sym_4249.AuxNs65
