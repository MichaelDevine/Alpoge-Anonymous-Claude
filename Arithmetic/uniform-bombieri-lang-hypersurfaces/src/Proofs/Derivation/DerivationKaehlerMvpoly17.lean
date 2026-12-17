module
public import Proofs.Scheme.SchemeKaehlerMvpoly

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open AlgebraicGeometry CategoryTheory MvPolynomial AuxNs4306

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def auxDef_5747 [IsIntegral aux_sym_3157] [Nonempty (auxDef_10157 0)] :
    Fin 2 → aux_sym_3157.functionField :=
  ![1, auxDef_1694]

private lemma aux_lem_1710 [IsIntegral aux_sym_3157] (x : aux_sym_3157) :
    AuxNs1037 x 1 :=
  ⟨1, map_one _⟩

private lemma aux_eq_lem_12364 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def matrixDef_98 [IsIntegral aux_sym_3157] [IsProper schemeAlgHomDef_15]
    [SmoothOfRelativeDimension 1 schemeAlgHomDef_15] [Nonempty (auxDef_10157 0)]
    (aux_sym_8036 : auxDef_793) (hcov : auxDef_3691) (hmem : auxDef_4988)
    (hreg : auxDef_11996) : AuxNs4306 ℚ where
  X := aux_sym_3157
  toBase := schemeAlgHomDef_15
  dim := 1
  algebra := schemeRingHomDef_11
  algebraMap_eq := rfl
  M := 1
  coord := auxDef_5747
  aux_sym_10820 i := by
    fin_cases i
    · simp [auxDef_5747]
    · simpa [auxDef_5747] using aux_sym_8036
  aux_sym_7565 i := ⟨auxDef_10157 i, Proj.isAffineOpen_basicOpen _ _ (aux_sym_3373 i) one_pos⟩
  aux_sym_5640 b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, auxDef_5747, aux_lem_1710]
    · have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_sym_8036
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, auxDef_5747, aux_lem_1710, div_self ht]
  fld_1630 x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  aux_sym_7518 b y := by
    let _ := schemeRingHomDef_11
    have ht : (auxDef_1694 : aux_sym_3157.functionField) ≠ 0 := aux_sym_8036
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => auxDef_5747 i / auxDef_5747 0) = insert 1 {auxDef_1694} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, auxDef_5747, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, aux_eq_lem_12364]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => auxDef_5747 i / auxDef_5747 1) = insert 1 {auxDef_1694⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, auxDef_5747, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, aux_eq_lem_12364]

private lemma kaehler_lem_11 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] AuxNs4306.witt_lem_2

variable [IsIntegral aux_sym_3157] [IsProper schemeAlgHomDef_15] [SmoothOfRelativeDimension 1 schemeAlgHomDef_15]
  [Nonempty (auxDef_10157 0)] (aux_sym_8036 : auxDef_793) (hcov : auxDef_3691)
  (hmem : auxDef_4988) (hreg : auxDef_11996)

private lemma aux_eq_lem_15404 : (matrixDef_98 aux_sym_8036 hcov hmem hreg).coord 0 = 1 := rfl

private lemma aux_eq_lem_11048 :
    (matrixDef_98 aux_sym_8036 hcov hmem hreg).coord 1 = auxDef_1694 := rfl

private noncomputable def auxDef_618 :
    ⋀[(matrixDef_98 aux_sym_8036 hcov hmem hreg).K]^(matrixDef_98 aux_sym_8036 hcov hmem hreg).dim
      Ω[(matrixDef_98 aux_sym_8036 hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (matrixDef_98 aux_sym_8036 hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (matrixDef_98 aux_sym_8036 hcov hmem hreg).K auxDef_1694

private lemma aux_ne_zero_lem_1099 (hdiff : kaehlerDef_2) :
    auxDef_618 aux_sym_8036 hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (matrixDef_98 aux_sym_8036 hcov hmem hreg).K
    Ω[(matrixDef_98 aux_sym_8036 hcov hmem hreg).K⁄ℚ]) h
  dsimp only [auxDef_618] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma aux_lem_10143 :
    (matrixDef_98 aux_sym_8036 hcov hmem hreg).sheafIdealAlgHomDef ⊤ 2 (auxDef_618 aux_sym_8036 hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : AuxNs1037 (X := (matrixDef_98 aux_sym_8036 hcov hmem hreg).X) x auxDef_1694 :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (matrixDef_98 aux_sym_8036 hcov hmem hreg).aux_sym_7565 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [aux_eq_lem_15404, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : AuxNs1037 (X := (matrixDef_98 aux_sym_8036 hcov hmem hreg).X) x auxDef_1694⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (matrixDef_98 aux_sym_8036 hcov hmem hreg).aux_sym_7565 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [aux_eq_lem_15404, aux_eq_lem_11048, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact kaehler_lem_11 (k := ℚ) (K := (matrixDef_98 aux_sym_8036 hcov hmem hreg).K) auxDef_1694

end

theorem aux_lem_28228 : auxDef_2220 := by
  intro h_step_52080 h_step_1732 hsmooth hnon hcov aux_sym_8036 hmem hreg hdiff aux_sym_2202
  have : IsIntegral aux_sym_3157 := h_step_52080
  have : IsProper schemeAlgHomDef_15 := h_step_1732
  have : SmoothOfRelativeDimension 1 schemeAlgHomDef_15 := hsmooth
  have : Nonempty (auxDef_10157 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := aux_sym_2202
  exact ⟨matrixDef_98 aux_sym_8036 hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, auxDef_618 aux_sym_8036 hcov hmem hreg,
    aux_ne_zero_lem_1099 aux_sym_8036 hcov hmem hreg hdiff, aux_lem_10143 aux_sym_8036 hcov hmem hreg⟩

end aux_sym_5167.V.aux_sym_956
