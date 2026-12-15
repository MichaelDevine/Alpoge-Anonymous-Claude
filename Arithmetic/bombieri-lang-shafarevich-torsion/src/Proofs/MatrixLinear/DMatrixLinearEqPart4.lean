import Proofs.CoreArithmetic.DCoreArithmeticStruct316
import Proofs.MatrixLinear.CombinatoricsGraphNs6ContEq
import Proofs.MatrixLinear.ArtinGaloisNs1548PolyCoeffNat

open MvPolynomial Set IsLocalRing

namespace ProjectiveVarieties.D

theorem matrix_linear_eq_lem_12236 : CoreArithmeticStruct316 → IsIdealSubmoduleCardIffPred → IsArtinGaloisMemPred18 := by
  intro o mvpoly_poly_ideal_mem_lem_34 N n d a b K _ _ O I mvpolyPolyDef_182 _ q D G hG e
  have hI := ((o.witt_subspace_eq_of_mvpoly_poly_lem_350 N n K I).1 d a b mvpolyPolyDef_182).2.1
  have le : gen G ≤ I.comap (map O.subtype) := Ideal.span_le.2 (range_subset_iff.2 fun j => (hG j).1)
  have h_step_hyp_15034 : IsAbsExistsPred10 I = I := by
    have e : I = IsAbsExistsPred10 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext mvpolyPolyDef_182.cut
    exact (congrArg IsAbsExistsPred10 e).trans ((o.sat N K _).2.1.trans e.symm)
  obtain ⟨t, ht⟩ := CombinatoricsGraphNs6.abs_le_lem_2164 ((o.gen N _ _ (complexAnalyticDef_134 (residue O) G)).2.1 (fun _ => D) fun j => (hG j).2.map _).1
  refine le_antisymm (fun f hf => Ideal.mem_comap.2 (h_step_hyp_15034.le fun l => ?_)) fun f hf l => ⟨t, ?_⟩
  · obtain ⟨r, hr⟩ := hf l
    exact ⟨r, by simpa using Ideal.mem_comap.1 (le hr)⟩
  rw [← sum_homogeneousComponent f, Finset.mul_sum]
  refine Ideal.sum_mem _ fun i _ => ?_
  obtain ⟨⟨W, hW⟩, -⟩ := mvpoly_poly_ideal_mem_lem_34 N (t + i) K O I
  refine ArtinGaloisNs1548.matrix_linear_mem_of_ideal_submodule_lem_2 (Submodule.fg_span (finite_range W)) hW (fun g m => ⟨le m, ((o.gen N _ _ G).2.1 (fun _ => D) fun j => (hG j).2).1 g m _⟩) (fun g m => hI g m _)
    (fun g m => ((o.gen N _ _ G).2.2.2 _ (residue O)).1.le (ht _ (Nat.le_add_right t i) _ (e.ge ((o.sat N _ _).1 (Ideal.mem_map_of_mem _ ((hW g).1 m).1))) (((hW g).1 m).2.map _))) _
    ((hW _).2 ⟨?_, (isHomogeneous_X_pow l t).mul (homogeneousComponent_isHomogeneous i f)⟩)
  rw [map_mul, ArtinGaloisNs1548.IsPolyCoeffNatDegNeZeroPred]
  exact I.mul_mem_left _ (hI _ hf i)

end ProjectiveVarieties.D
