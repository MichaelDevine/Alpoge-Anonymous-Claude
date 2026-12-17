module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly25

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry

attribute [-instance] AuxNs4306.witt_lem_2

private lemma number_field_mvpoly_lem {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (mvpolyDef_128.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [mvpolyDef_128]

private lemma aux_lem_5307 :
    algHomAevalDef_6 0 = auxDef_2334 * (auxDef_2334 - 1) := by
  refine (number_field_mvpoly_lem (A := matrixDef_191.K)
    (fun i => aux_sym_8884 i / aux_sym_8884 0)).trans ?_
  change (1 : matrixDef_191.K) / 1 * (auxDef_2334 / 1) * (auxDef_2334 / 1 - 1 / 1) = _
  ring

private lemma eq_zero_of_alg_hom_lem_35 (h_step_12015 : idealAlgHomDef_4)
    (y : aux_sym_3157) (hy : y ∈ schemeSheafDef_31.support)
    (s : aux_sym_3157.presheaf.stalk y)
    (hs : algebraMap (aux_sym_3157.presheaf.stalk y) aux_sym_3157.functionField s =
      auxDef_1694) :
    (aux_sym_3157.residue y).hom s * ((aux_sym_3157.residue y).hom s - 1) = 0 := by
  have h_step_206 : y ∈ auxDef_10157 0 := (aux_lem_16601 y).1.2 ⟨s, hs⟩
  obtain ⟨h, h_step_26873, h_step_41252⟩ := h_step_12015 0
  have hh : h ∈ schemeSheafDef_31.ideal (auxDef_5081 0) := by
    rw [h_step_26873]
    exact Ideal.subset_span rfl
  have aux_sym_6647 := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := auxDef_5081 0) h_step_206).1 hy
  have h_step_13830 : ¬ IsUnit (aux_sym_3157.presheaf.germ (auxDef_10157 0) y h_step_206 h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 aux_sym_6647 h hh
      ((Scheme.mem_basicOpen aux_sym_3157 h y h_step_206).2 hu)
  have hg : aux_sym_3157.presheaf.germ (auxDef_10157 0) y h_step_206 h = s * (s - 1) := by
    apply IsFractionRing.injective (aux_sym_3157.presheaf.stalk y)
      aux_sym_3157.functionField
    rw [h_step_41252, aux_lem_5307, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (aux_sym_3157.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h_step_13830)

theorem aux_lem_3707 : algHomDef_53 := by
  intro h_step_12015 F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (matrixDef_191.X.residue P.pt).hom s *
      ((matrixDef_191.X.residue P.pt).hom s - 1) = 0 :=
    eq_zero_of_alg_hom_lem_35 h_step_12015 P.pt hmem s hs
  have aux_sym_1515 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at aux_sym_1515
  rcases mul_eq_zero.1 aux_sym_1515 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end aux_sym_5167.V.aux_sym_956
