module
public import Proofs.PolynomialRings.RationalValuesDefsNoRatPairing

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.RationalValues
open Polynomial IntermediateField

namespace SchemesCurvesConstructionNs

section Construction

local instance (priority := 10000) h_step_hyp_2 : Algebra ℚ E := OreLocalization.instAlgebra

theorem poly_deriv_supp_eq_lem_6 (g : BinaryPolynomial) (n : ℕ) : (mvpoly_poly_tot_deg_le_lem g).coeff n = derivative (g.coeff n) := by
  rw [mvpoly_poly_tot_deg_le_lem, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem coeff_lt_lem_42 : mvpoly_poly_tot_deg_le_lem (C X) = 1 := by
  ext n : 1
  rw [poly_deriv_supp_eq_lem_6, coeff_C, coeff_one]
  split_ifs <;> simp

def schemesCurvesDef_686 : Derivation ℚ BinaryPolynomial BinaryPolynomial :=
  Derivation.mk'
    { toFun := mvpoly_poly_tot_deg_le_lem
      map_add' := fun a b => by ext n : 1; simp [poly_deriv_supp_eq_lem_6]
      map_smul' := fun q a => by ext n : 1; simp [poly_deriv_supp_eq_lem_6] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, poly_deriv_supp_eq_lem_6, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def derivDef_22 : Derivation ℚ BinaryPolynomial BinaryPolynomial := (derivative' : Derivation ℚ[X] BinaryPolynomial BinaryPolynomial).restrictScalars ℚ

theorem deriv_eq_lem_238 (g : BinaryPolynomial) : derivDef_22 g = derivative g := rfl

def extend_2 (d : Derivation ℚ BinaryPolynomial BinaryPolynomial) : Derivation ℚ E E :=
  (((Algebra.linearMap BinaryPolynomial E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ BinaryPolynomial E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem schemes_curves_eq_lem_1496 (d : Derivation ℚ BinaryPolynomial BinaryPolynomial) (g : BinaryPolynomial) : extend_2 d (ι g) = ι (d g) := by
  simp [extend_2, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def abs_le_lem_6 (f : BinaryPolynomial) : Derivation ℚ E E :=
  extend_2 schemesCurvesDef_686 - (ι (mvpoly_poly_tot_deg_le_lem f) / ι (derivative f)) • extend_2 derivDef_22

theorem deriv_eq_lem_722 (f g : BinaryPolynomial) :
    abs_le_lem_6 f (ι g) = ι (mvpoly_poly_tot_deg_le_lem g) - ι (mvpoly_poly_tot_deg_le_lem f) / ι (derivative f) * ι (derivative g) := by
  simp [abs_le_lem_6, schemes_curves_eq_lem_1496, schemesCurvesDef_686, deriv_eq_lem_238]

end Construction

theorem schemes_curves_eq_lem_1892 {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def artinGaloisDef_1020 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem schemes_curves_eq_zero_lem_154 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
    (hk : ∀ c ∈ k, D c = 0) {z : E} (hz : IsAlgebraic k z) : D z = 0 := by
  let D' : Derivation k E E := Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c a => by simp [Algebra.smul_def, D.leibniz, hk c c.2] }
    (fun a b => D.leibniz a b)
  have h := D'.map_aeval (minpoly k z) z
  rw [minpoly.aeval, D'.map_zero, smul_eq_mul] at h
  have hsep : aeval z (derivative (minpoly k z)) ≠ 0 :=
    (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k z)
  exact (mul_eq_zero.mp h.symm).resolve_left hsep

theorem schemes_curves_eq_lem_66 : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul BinaryPolynomial E :=
    (faithfulSMul_iff_algebraMap_injective BinaryPolynomial E).mpr (IsFractionRing.injective BinaryPolynomial E)
  have h1 : Algebra.trdeg ℚ BinaryPolynomial = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := BinaryPolynomial), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg BinaryPolynomial E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors BinaryPolynomial)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ BinaryPolynomial E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ BinaryPolynomial (A := E), h1, h2, add_zero]

theorem schemes_curves_eq_of_deriv_lem (f : BinaryPolynomial) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨CoreArithmeticNs834, h_step_hyp_13630⟩ := schemes_curves_eq_lem_1892 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (extend_2 derivDef_22)
  have h0 := schemes_curves_eq_zero_lem_154 CoreArithmeticNs834 ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [h_step_hyp_13630, schemes_curves_eq_lem_1496] at h0
  exact hf h0

end SchemesCurvesConstructionNs

open SchemesCurvesConstructionNs in
theorem combinatoricsGraphDef_480 : SchemesCurvesConstructionNs := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have h_step_hyp_61372 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomial E)).mpr hfy
  obtain ⟨D, h_eq_hyp_594⟩ := schemes_curves_eq_lem_1892 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (abs_le_lem_6 f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (mvpoly_poly_tot_deg_le_lem g * derivative f - derivative g * mvpoly_poly_tot_deg_le_lem f) := by
    intro g
    rw [h_eq_hyp_594, deriv_eq_lem_722]
    have h' := h_step_hyp_61372
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right h_step_hyp_61372
  have h_coeff_ne_zero_hyp_14 : D (ι (C X)) = 1 := by
    rw [h_eq_hyp_594, deriv_eq_lem_722, coeff_lt_lem_42, derivative_C]
    simp [ι]
  have det_exists_lem_30 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have h_not_hyp_96 : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have h_val_hyp_138 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (schemes_curves_eq_of_deriv_lem f h_step_hyp_61372),
            fun h => h_not_hyp_96 (h.tower_top_of_subalgebra_le h_val_hyp_138)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [schemes_curves_eq_lem_66]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (artinGaloisDef_1020 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := schemes_curves_eq_zero_lem_154 D (artinGaloisDef_1020 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [h_coeff_ne_zero_hyp_14] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ artinGaloisDef_1020 D) hz
  exact ⟨D, h_coeff_ne_zero_hyp_14, hD, det_exists_lem_30⟩

end Arithmetic2.Deduction.RationalValues
