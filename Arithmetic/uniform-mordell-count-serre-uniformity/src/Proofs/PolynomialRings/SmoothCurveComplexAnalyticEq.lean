import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace PolynomialRingsNs868

open Polynomial IsLocalRing

variable {O F : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F]

lemma complex_analytic_eq_zero_of_mvpoly_poly_lem_12 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) : Irreducible h :=
  hm.irreducible_of_irreducible_map (residue O) h hr

lemma deg_ne_zero_of_irred_lem {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O))) :
    h.degree ≠ 0 := by
  have := Polynomial.degree_pos_of_irreducible hr
  rw [hm.degree_map] at this
  exact this.ne'

omit [IsDomain O] [IsDiscreteValuationRing O] in
lemma witt_subspace_eq_lem_48 {h : O[X]} (hm : h.Monic) : Algebra.IsIntegral O (AdjoinRoot h) := by
  have := (AdjoinRoot.powerBasis' hm).finite
  infer_instance

def coreArithmeticDef_68 (h : O[X]) :
    AdjoinRoot h ⧸ (maximalIdeal O).map (AdjoinRoot.of h) ≃+* AdjoinRoot (h.map (residue O)) :=
  AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (maximalIdeal O) h

lemma ideal_prop_of_irred_lem {h : O[X]} (hr : Irreducible (h.map (residue O))) :
    ((maximalIdeal O).map (AdjoinRoot.of h)).IsMaximal := by
  have : Fact (Irreducible (h.map (residue O))) := ⟨hr⟩
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact MulEquiv.isField (Field.toIsField _) (coreArithmeticDef_68 h).toMulEquiv

lemma convex_measure_mem_lem_14 {h : O[X]} (hm : h.Monic) (hr : Irreducible (h.map (residue O)))
    (M : Ideal (AdjoinRoot h)) (hM : M.IsMaximal) :
    M = (maximalIdeal O).map (AdjoinRoot.of h) := by
  have := witt_subspace_eq_lem_48 hm
  have hc : (M.comap (algebraMap O (AdjoinRoot h))).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (Algebra.IsIntegral.isIntegral) M
  have he := IsLocalRing.eq_maximalIdeal hc
  have hle : (maximalIdeal O).map (AdjoinRoot.of h) ≤ M := by
    rw [Ideal.map_le_iff_le_comap, ← AdjoinRoot.algebraMap_eq, he]
  exact ((ideal_prop_of_irred_lem hr).eq_of_le hM.ne_top hle).symm

end PolynomialRingsNs868

theorem PolynomialRingsNs868 : ArtinGaloisCoreNs2 := by
  intro O F _ _ _ _ _ _ h hm hr
  have hI := PolynomialRingsNs868.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 hm hr
  refine ⟨(hm.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hI, ?_⟩
  have hdom : IsDomain (AdjoinRoot h) := AdjoinRoot.isDomain_of_prime hI.prime
  set J := (IsLocalRing.maximalIdeal O).map (AdjoinRoot.of h) with matrix_eq_zero_lem_168
  have h_step_hyp_51740 : J.IsMaximal := PolynomialRingsNs868.ideal_prop_of_irred_lem hr
  have hloc : IsLocalRing (AdjoinRoot h) :=
    IsLocalRing.of_unique_max_ideal ⟨J, h_step_hyp_51740, fun M hM => PolynomialRingsNs868.convex_measure_mem_lem_14 hm hr M hM⟩
  have h_step_hyp_38426 : J = IsLocalRing.maximalIdeal (AdjoinRoot h) := IsLocalRing.eq_maximalIdeal h_step_hyp_51740
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (PolynomialRingsNs868.deg_ne_zero_of_irred_lem hm hr)
  have hmem : AdjoinRoot.of h ϖ ∈ J := Ideal.mem_map_of_mem _ hϖ.not_isUnit
  have submodule_le_lem_172 : ¬IsField (AdjoinRoot h) := by
    intro hf
    have coeff_ne_zero_of_val_lem : AdjoinRoot.of h ϖ ≠ 0 := by
      rw [← map_zero (AdjoinRoot.of h)]
      exact hinj.ne hϖ.ne_zero
    obtain ⟨y, hy⟩ := hf.mul_inv_cancel coeff_ne_zero_of_val_lem
    exact h_step_hyp_51740.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsUnit.of_mul_eq_one _ hy))
  have h_eq_hyp_2918 : (IsLocalRing.maximalIdeal (AdjoinRoot h)).IsPrincipal := by
    rw [← h_step_hyp_38426, matrix_eq_zero_lem_168, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
      Ideal.map_span, Set.image_singleton]
    exact ⟨⟨_, rfl⟩⟩
  have h_step_hyp_16378 : IsDiscreteValuationRing (AdjoinRoot h) :=
    ((IsDiscreteValuationRing.TFAE (AdjoinRoot h) submodule_le_lem_172).out 5 1).1 h_eq_hyp_2918
  refine ⟨hdom, h_step_hyp_16378, h_step_hyp_38426, fun hp => ?_⟩
  have : Fact (Irreducible (h.map (IsLocalRing.residue O))) := ⟨hr⟩
  have := (AdjoinRoot.powerBasis hr.ne_zero).finite
  have : PerfectField (AdjoinRoot (h.map (IsLocalRing.residue O))) :=
    Algebra.IsAlgebraic.perfectField (IsLocalRing.ResidueField O)
  exact PerfectField.of_ringEquiv
    ((PolynomialRingsNs868.coreArithmeticDef_68 h).symm.trans (Ideal.quotEquivOfEq h_step_hyp_38426))

end Arithmetic2.SmoothCurve
