import Proofs.General.AuxDefs10
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapEq11
import Proofs.MvPolynomial.MvpolySubmoduleIdealEq4

open MvPolynomial Set IsLocalRing

namespace aux_sym_7646.D

theorem aux_lem_29007 : AuxStruct216 → submoduleIdealCardDef → auxDef_3958 := by
  intro o aux_sym_6786 N n d a b K _ _ O I aux_sym_1403 _ q D G hG e
  have hI := ((o.aux_sym_8186 N n K I).1 d a b aux_sym_1403).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have h_step_13270 : aux_decl_279 I = I := by
    have e : I = aux_decl_279 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext aux_sym_1403.cut
    exact (congrArg aux_decl_279 e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := AuxNs76.aux_sym_9646 ((o.gen N _ _ (aux_sym_10091 (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (h_step_13270.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := aux_sym_6786 N (t + i) K O I
  refine aux_sym_5345.aux_sym_10211 (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, aux_sym_5345.aux_decl_427]
  exact I.mul_mem_left _ (hI _ hf i)

end aux_sym_7646.D
