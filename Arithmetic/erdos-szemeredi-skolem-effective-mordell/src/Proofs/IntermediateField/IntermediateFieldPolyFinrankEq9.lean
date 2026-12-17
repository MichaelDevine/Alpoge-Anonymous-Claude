module
public import Proofs.IntermediateField.IntermediateFieldPolyFinsuppEq2
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankEq11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem alg_hom_eq_lem_353 (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem AuxNs5679.alg_hom_sum_iff_lem_2 {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.AuxNs5679 fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [alg_hom_eq_lem_353 (k := k)]
  rw [hu.sum_iff_lem_15 Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [aux_sym_6047 k L] [IsAlgClosed aux_sym_1352] [aux_sym_6047 aux_sym_1352 aux_sym_1288]
  {sp : aux_sym_360 k L → aux_sym_360 aux_sym_1352 aux_sym_1288} {D : aux_sym_4569 k L}

variable (F) in
theorem AuxNs2483.alg_hom_sum_eq_of_submodule_lem_4 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168)
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ aux_sym_2217 D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : aux_sym_2217 (D.mapDomain sp) ≤ Submodule.span aux_sym_1352 (Set.range fun i => R.aux_sym_269 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ aux_sym_2217 D) (h_step_44254 : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, h_step_26873, hli⟩ :=
    exists_linearIndependent' aux_sym_1352 fun i => R.aux_sym_269 (algebraMap K L (u i))
  have hon : R.AuxNs5679 fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have h_step_49971 : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ aux_sym_2217 D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le h_step_49971
  have hres : R.submoduleDef_56 (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      aux_sym_2217 (D.mapDomain sp) := by
    rw [hon.submodule_lem_28]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq h_step_26873.symm)
    rintro _ ⟨j, rfl⟩
    exact aux_sym_2720 D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = aux_sym_2217 D := by
    refine Submodule.eq_of_le_of_finrank_eq h_step_49971 ?_
    obtain ⟨t, ht⟩ := h.fld_1539
    rw [← (ht.finrank_eq_of_submodule_lem _).2, hres]
    exact h.aux_eq_lem_15696 hD
  have h_step_20863 : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    submodule_mem_of_alg_hom_lem_4 (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h_step_20863
  have aux_sym_5060 : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => alg_hom_eq_lem_353 _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.algHomComapDef_15 :=
    (hon.sum_iff_lem_15 _ _).mp (aux_sym_5060 ▸ h_step_44254)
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
theorem AuxNs2483.alg_hom_sum_eq_of_submodule_lem (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs168)
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ aux_sym_2217 D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : aux_sym_2217 (D.mapDomain sp) ≤ Submodule.span aux_sym_1352 (Set.range fun i => R.aux_sym_269 (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ aux_sym_2217 D) (h_step_44254 : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := aux_sym_2720.alg_hom_sum_eq_of_submodule_lem_4 F h hD hu hW hs hf h_step_44254
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem AuxNs2483.finrank_submodule_eq_lem_8 (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs6404 K)
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = aux_sym_2217 D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.AuxNs5679 fun a => algebraMap K L (e a)) ∧
      Submodule.span aux_sym_1352 (Set.range fun a => R.aux_sym_269 (algebraMap K L (e a))) = aux_sym_2217 (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ aux_sym_2217 D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      lin_indep_alg_hom_lem_2 k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have h_step_21558 : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : aux_sym_2217 D) :=
      LinearIndependent.of_comp (aux_sym_2217 D).subtype hli
    have := h_step_21558.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.finrank_alg_hom_exists_of_submodule_lem E
  have h_step_26873 : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = aux_sym_2217 D := by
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
      rw [alg_hom_eq_lem_353 (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.submodule_lem_28, h_step_26873, aux_sym_2720.aux_eq_lem_6212 h.aux_lem_417 hD]

theorem AuxNs2483.submodule_alg_hom_eq_of_sum_lem (aux_sym_2720 : R.AuxNs2483 sp) (h : R.AuxNs6404 K)
    (hD : 2 * (aux_sym_2928 k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = aux_sym_2217 D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span aux_sym_1352 (Set.range fun i => R.aux_sym_269 (algebraMap K L (u i))) = aux_sym_2217 (D.mapDomain sp) := by
  obtain ⟨e, he, h_step_26873⟩ := aux_sym_2720.finrank_submodule_eq_lem_8 h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact aux_sym_2720 D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← h_step_26873, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.aux_sym_269 (algebraMap K L (c i • u i)) =
        R.auxDef_8635 (algebraMap F k (c i)) • R.aux_sym_269 (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact alg_hom_eq_lem_211 (aux_iff_lem_1694.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, sum_eq_of_finset_lem_95 fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end AuxNs353

end aux_sym_5167.aux_sym_3096
