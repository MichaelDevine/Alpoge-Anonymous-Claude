module
public import Proofs.ArtinGalois.CurveReductionDegLe
public import Proofs.ArtinGalois.CurveReductionArtinGaloisMemPart7

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem matrix_linear_eq_lem_11988 (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem MatrixLinearNs2368.sum_iff_lem_42 {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.MatrixLinearNs2368 fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [matrix_linear_eq_lem_11988 (k := k)]
  rw [hu.sum_iff_lem_46 Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]
  {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380} {D : CoreArithmeticNs1746 k L}

variable (F) in
theorem ArtinGaloisNs1092.matrix_linear_mem_of_submodule_deg_lem_6 (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20)
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ matrixDef_200 D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : matrixDef_200 (D.mapDomain sp) ≤ Submodule.span coreArithmeticDef_352 (Set.range fun i => R.combinatoricsGraphDef_30 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ matrixDef_200 D) (h_mem_hyp_3396 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hli⟩ :=
    exists_linearIndependent' coreArithmeticDef_352 fun i => R.combinatoricsGraphDef_30 (algebraMap K L (u i))
  have hon : R.MatrixLinearNs2368 fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have h_le_hyp_13786 : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ matrixDef_200 D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le h_le_hyp_13786
  have hres : R.submoduleSubmoduleDef_6 (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      matrixDef_200 (D.mapDomain sp) := by
    rw [hon.submodule_eq_lem_462]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq h_mem_hyp_2074.symm)
    rintro _ ⟨j, rfl⟩
    exact mvpoly_poly_submodule_exists_lem_6 D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = matrixDef_200 D := by
    refine Submodule.eq_of_le_of_finrank_eq h_le_hyp_13786 ?_
    obtain ⟨t, ht⟩ := h.prop_fld_1206
    rw [← (ht.finrank_eq_of_submodule_lem_2 _).2, hres]
    exact h.artin_galois_eq_of_deg_lem_18 hD
  have h_mem_hyp_1680 : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    submodule_mem_lem_246 (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h_mem_hyp_1680
  have mvpoly_poly_coeff_eq_lem_106 : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => matrix_linear_eq_lem_11988 _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.matrixLinearDef_1540 :=
    (hon.sum_iff_lem_46 _ _).mp (mvpoly_poly_coeff_eq_lem_106 ▸ h_mem_hyp_3396)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem ArtinGaloisNs1092.matrix_linear_mem_of_submodule_deg_lem (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs20)
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ matrixDef_200 D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : matrixDef_200 (D.mapDomain sp) ≤ Submodule.span coreArithmeticDef_352 (Set.range fun i => R.combinatoricsGraphDef_30 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ matrixDef_200 D) (h_mem_hyp_3396 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := mvpoly_poly_submodule_exists_lem_6.matrix_linear_mem_of_submodule_deg_lem_6 F h hD hu hW hs hf h_mem_hyp_3396
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem ArtinGaloisNs1092.finrank_submodule_eq_of_deg_lem (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs2934 K)
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = matrixDef_200 D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.MatrixLinearNs2368 fun a => algebraMap K L (e a)) ∧
      Submodule.span coreArithmeticDef_352 (Set.range fun a => R.combinatoricsGraphDef_30 (algebraMap K L (e a))) = matrixDef_200 (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ matrixDef_200 D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      lin_indep_eq_lem_74 k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have h_lin_indep_hyp_58 : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : matrixDef_200 D) :=
      LinearIndependent.of_comp (matrixDef_200 D).subtype hli
    have := h_lin_indep_hyp_58.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.finrank_eq_of_submodule_lem_30 E
  have h_mem_hyp_2074 : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = matrixDef_200 D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [matrix_linear_eq_lem_11988 (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.submodule_eq_lem_462, h_mem_hyp_2074, mvpoly_poly_submodule_exists_lem_6.artin_galois_eq_of_deg_lem_6 h.core_arithmetic_prop_lem_38 hD]

theorem ArtinGaloisNs1092.submodule_eq_of_deg_lem (mvpoly_poly_submodule_exists_lem_6 : R.ArtinGaloisNs1092 sp) (h : R.ArtinGaloisNs2934 K)
    (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = matrixDef_200 D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span coreArithmeticDef_352 (Set.range fun i => R.combinatoricsGraphDef_30 (algebraMap K L (u i))) = matrixDef_200 (D.mapDomain sp) := by
  obtain ⟨e, he, h_mem_hyp_2074⟩ := mvpoly_poly_submodule_exists_lem_6.finrank_submodule_eq_of_deg_lem h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact mvpoly_poly_submodule_exists_lem_6 D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← h_mem_hyp_2074, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.combinatoricsGraphDef_30 (algebraMap K L (c i • u i)) =
        R.submoduleDef_212 (algebraMap F k (c i)) • R.combinatoricsGraphDef_30 (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact artin_galois_mem_lem_708 (val_iff_lem_396.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, sum_mem_lem_1140 fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end MatrixLinearNs112

end Arithmetic2.CurveReduction
