module
public import Proofs.General.AuxLemmas750

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance h_step_42168 : IsIntegral aux_sym_3157 := aux_lem_6085

instance h_step_3814 : IsProper schemeAlgHomDef_15 := aux_lem_29884

instance h_step_49317 : SmoothOfRelativeDimension 1 schemeAlgHomDef_15 := aux_lem_31353

instance h_step_12660 : Nonempty (auxDef_10157 0) := aux_lem_27615 0

noncomputable def aux_sym_8884 : Fin 2 → aux_sym_3157.functionField :=
  ![1, auxDef_1694]

noncomputable def auxDef_5081 (b : Fin 2) : aux_sym_3157.affineOpens :=
  ⟨auxDef_10157 b, Proj.isAffineOpen_basicOpen _ _ (aux_sym_3373 b) one_pos⟩

private lemma aux_lem_1710 (x : aux_sym_3157) : AuxNs1037 x 1 :=
  ⟨1, map_one _⟩

private lemma aux_eq_lem_12364 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def matrixDef_191 : AuxNs4306 ℚ where
  X := aux_sym_3157
  toBase := schemeAlgHomDef_15
  dim := 1
  algebra := schemeRingHomDef_11
  algebraMap_eq := rfl
  M := 1
  coord := aux_sym_8884
  aux_sym_10820 i := by
    have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_lem_12798
    fin_cases i
    · simp [aux_sym_8884]
    · simpa [aux_sym_8884] using ht
  aux_sym_7565 := auxDef_5081
  aux_sym_5640 b x := by
    fin_cases b
    · refine (aux_lem_16601 x).1.trans ?_
      simp [Fin.forall_fin_two, aux_sym_8884, aux_lem_1710]
    · have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_lem_12798
      refine (aux_lem_16601 x).2.trans ?_
      simp [Fin.forall_fin_two, aux_sym_8884, aux_lem_1710, div_self ht]
  fld_1630 x := (aux_sym_5552 x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  aux_sym_7518 b y := by
    let _ := schemeRingHomDef_11
    have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_lem_12798
    fin_cases b
    · refine (aux_lem_3871 y).1.trans ?_
      have : (Set.range fun i => aux_sym_8884 i / aux_sym_8884 0) =
          insert 1 {auxDef_1694} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, aux_sym_8884, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, aux_eq_lem_12364]
    · refine (aux_lem_3871 y).2.trans ?_
      have : (Set.range fun i => aux_sym_8884 i / aux_sym_8884 1) =
          insert 1 {auxDef_1694⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, aux_sym_8884, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, aux_eq_lem_12364]

section

attribute [-instance] AuxNs4306.witt_lem_2

noncomputable abbrev auxDef_2334 : matrixDef_191.K :=
  matrixDef_191.coord 1

noncomputable def mvpolyDef_128 : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def aux_decl_1020 : TopologicalSpace.Closeds aux_sym_3157 :=
  ⟨ProjectiveSpectrum.zeroLocus aux_sym_8591 {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def schemeSheafDef_31 : aux_sym_3157.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal aux_decl_1020

noncomputable def algHomAevalDef_6 (b : Fin 2) : matrixDef_191.K :=
  aeval (fun i => matrixDef_191.coord i / matrixDef_191.coord b)
    (mvpolyDef_128.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def kaehlerDef_4 :
    Fin 2 → ⋀[matrixDef_191.K]^matrixDef_191.dim
      Ω[matrixDef_191.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (auxDef_2334 * (auxDef_2334 - 1))⁻¹ •
      KaehlerDifferential.D ℚ matrixDef_191.K auxDef_2334,
    exteriorPower.ιMulti _ _ fun _ => (auxDef_2334 - 1)⁻¹ •
      KaehlerDifferential.D ℚ matrixDef_191.K auxDef_2334]

end

end aux_sym_5167.V.aux_sym_956
