import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs2678

open Polynomial IsLocalRing

variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

lemma aux_sym_4779 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) : Irreducible h :=
  hm.irreducible_of_irreducible_map (residue O) h hr

lemma ne_zero_of_poly_lem_5 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) :
    h.degree ≠ 0 := by
  have := Polynomial.degree_pos_of_irreducible hr
  rw [hm.degree_map] at this
  exact this.ne'

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma aux_decl_440 {h : O[X]} (hm : h.Monic) : Algebra.IsIntegral O (AdjoinRoot h) := by
  have := (AdjoinRoot.powerBasis' hm).finite
  infer_instance

def aux_decl_310 (h : O[X]) :
    AdjoinRoot h ⧸ (maximalIdeal O).map (AdjoinRoot.of h) ≃+* AdjoinRoot (h.map (residue O)) :=
  AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal O) h

lemma of_poly_lem_2 {h : O[X]} (hr : Irreducible (h.map (residue O))) :
    ((maximalIdeal O).map (AdjoinRoot.of h)).IsMaximal := by
  have : Fact (Irreducible (h.map (residue O))) := ⟨hr⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField _) (aux_decl_310 h).toMulEquiv

lemma aux_lem_392 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O)))
    (M : Ideal (AdjoinRoot h)) (hM : M.IsMaximal) :
    M = (maximalIdeal O).map (AdjoinRoot.of h) := by
  have := aux_decl_440 hm
  have hc : (M.comap (algebraMap O (AdjoinRoot h))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
  have he := IsLocalRing.eq_maximalIdeal hc
  have hle : (maximalIdeal O).map (AdjoinRoot.of h) ≤ M := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq, he]
  exact ((of_poly_lem_2 hr).eq_of_le hM.ne_top hle).symm

end AuxNs2678

theorem AuxNs2678 : AuxNs354 := by
  intro O F _ _ _ _ _ _ h hm hr
  have hI := AuxNs2678.aux_sym_4779 hm hr
  refine ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hI, ?_⟩
  have hdom : IsDomain (AdjoinRoot h) := AdjoinRoot.isDomain_of_prime hI.prime
  set J := (IsLocalRing.maximalIdeal O).map (AdjoinRoot.of h) with aux_sym_5952
  have h_step_45809 : J.IsMaximal := AuxNs2678.of_poly_lem_2 hr
  have hloc : IsLocalRing (AdjoinRoot h) :=
    IsLocalRing.of_unique_max_ideal ⟨J, h_step_45809, fun M hM => AuxNs2678.aux_lem_392 hm hr M hM⟩
  have h_step_33929 : J = IsLocalRing.maximalIdeal (AdjoinRoot h) := IsLocalRing.eq_maximalIdeal h_step_45809
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (AuxNs2678.ne_zero_of_poly_lem_5 hm hr)
  have hmem : AdjoinRoot.of h ϖ ∈ J := Ideal.mem_map_of_mem _ hϖ.not_isUnit
  have aux_sym_6672 : ¬IsField (AdjoinRoot h) := by
    intro hf
    have aux_sym_8036 : AdjoinRoot.of h ϖ ≠ 0 := by
      rw [← map_zero (AdjoinRoot.of h)]
      exact hinj.ne hϖ.ne_zero
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel aux_sym_8036
    exact h_step_45809.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.of_mul_eq_one _ hy))
  have h_step_16802 : (IsLocalRing.maximalIdeal (AdjoinRoot h)).IsPrincipal := by
    rw [← h_step_33929, aux_sym_5952, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have h_step_14422 : IsDiscreteValuationRing (AdjoinRoot h) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot h) aux_sym_6672).out 5 1).1 h_step_16802
  refine ⟨hdom, h_step_14422, h_step_33929, fun hp => ?_⟩
  have : Fact (Irreducible (h.map (IsLocalRing.residue O))) := ⟨hr⟩
  have := (AdjoinRoot.powerBasis hr.ne_zero).finite
  have : PerfectField (AdjoinRoot (h.map (IsLocalRing.residue O))) :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField O)
  exact PerfectField.of_ringEquiv
    ((AuxNs2678.aux_decl_310 h).symm.trans (Ideal.quotEquivOfEq h_step_33929))

end aux_sym_5167.AuxNs2369
