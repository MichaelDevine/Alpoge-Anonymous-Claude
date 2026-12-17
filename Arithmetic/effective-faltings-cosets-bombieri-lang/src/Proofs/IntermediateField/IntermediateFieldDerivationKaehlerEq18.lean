module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs6887

section Construction

local instance (priority := 10000) h_step_3 : Algebra ℚ E := OreLocalization.instAlgebra

theorem coeff_eq_lem_195 (g : aux_sym_3199) (n : ℕ) : (aux_decl_278 g).coeff n = derivative (g.coeff n) := by
  rw [aux_decl_278, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem aux_eq_lem_9678 : aux_decl_278 (C X) = 1 := by
  ext n : 1
  rw [coeff_eq_lem_195, coeff_C, coeff_one]
  split_ifs <;> simp

def derivationLinearMapFinsetDef_3 : Derivation ℚ aux_sym_3199 aux_sym_3199 :=
  Derivation.mk'
    { toFun := aux_decl_278
      map_add' := fun a b => by ext n : 1; simp [coeff_eq_lem_195]
      map_smul' := fun q a => by ext n : 1; simp [coeff_eq_lem_195] }
    (fun a b => by
      rw [smul_eq_mul, smul_eq_mul, mul_comm b]
      ext n : 1
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coeff_eq_lem_195, coeff_mul, coeff_add, map_sum,
        derivative_mul, Finset.sum_add_distrib]
      rw [add_comm])

def derivationPolyDef : Derivation ℚ aux_sym_3199 aux_sym_3199 := (derivative' : Derivation ℚ[X] aux_sym_3199 aux_sym_3199).restrictScalars ℚ

theorem aux_eq_lem_3980 (g : aux_sym_3199) : derivationPolyDef g = derivative g := rfl

def aux_sym_383 (d : Derivation ℚ aux_sym_3199 aux_sym_3199) : Derivation ℚ E E :=
  (((Algebra.linearMap aux_sym_3199 E).compDer d).liftKaehlerDifferential.liftBaseChange E ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ aux_sym_3199 E).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ E)

theorem eq_of_derivation_lem_261 (d : Derivation ℚ aux_sym_3199 aux_sym_3199) (g : aux_sym_3199) : aux_sym_383 d (ι g) = ι (d g) := by
  simp [aux_sym_383, ι, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def aux_sym_124 (f : aux_sym_3199) : Derivation ℚ E E :=
  aux_sym_383 derivationLinearMapFinsetDef_3 - (ι (aux_decl_278 f) / ι (derivative f)) • aux_sym_383 derivationPolyDef

theorem aux_eq_lem_12970 (f g : aux_sym_3199) :
    aux_sym_124 f (ι g) = ι (aux_decl_278 g) - ι (aux_decl_278 f) / ι (derivative f) * ι (derivative g) := by
  simp [aux_sym_124, eq_of_derivation_lem_261, derivationLinearMapFinsetDef_3, aux_eq_lem_3980]

end Construction

theorem derivation_eq_lem_21 {a₁ a₂ : Algebra ℚ E} {m₁ m₂ : Module ℚ E}
    (D : @Derivation ℚ E E _ _ _ a₁ _ m₁) :
    ∃ D' : @Derivation ℚ E E _ _ _ a₂ _ m₂, ∀ z, D' z = D z := by
  obtain rfl : a₁ = a₂ := Subsingleton.elim _ _
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

def intermediateFieldDef_47 (D : Derivation ℚ E E) : IntermediateField ℚ E where
  carrier := {z | D z = 0}
  mul_mem' {a b} ha hb := by simp_all [D.leibniz]
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := D.map_zero
  algebraMap_mem' q := D.map_algebraMap q
  inv_mem' a ha := by simp_all [D.leibniz_inv]

theorem eq_zero_of_derivation_lem_96 (D : Derivation ℚ E E) (k : IntermediateField ℚ E)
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

theorem aux_eq_lem_426 : Algebra.trdeg ℚ E = 2 := by
  have : FaithfulSMul aux_sym_3199 E :=
    (faithfulSMul_iff_algebraMap_injective aux_sym_3199 E).mpr (IsFractionRing.injective aux_sym_3199 E)
  have h1 : Algebra.trdeg ℚ aux_sym_3199 = 2 := by
    rw [← trdeg_add_eq ℚ ℚ[X] (A := aux_sym_3199), Polynomial.trdeg_of_isDomain,
      Polynomial.trdeg_of_isDomain]
    norm_num
  have h2 : Algebra.trdeg aux_sym_3199 E = 0 := by
    have := IsLocalization.isAlgebraic (S := E) (nonZeroDivisors aux_sym_3199)
    exact trdeg_eq_zero
  have : @IsScalarTower ℚ aux_sym_3199 E _ Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  rw [← trdeg_add_eq ℚ aux_sym_3199 (A := E), h1, h2, add_zero]

theorem aux_lem_4939 (f : aux_sym_3199) (hf : ι (derivative f) ≠ 0) : Transcendental ℚ (ι f) := by
  intro h
  obtain ⟨aux_sym_2073, h_step_12033⟩ := derivation_eq_lem_21 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (aux_sym_383 derivationPolyDef)
  have h0 := eq_zero_of_derivation_lem_96 aux_sym_2073 ⊥
    (fun c hc => by obtain ⟨q, rfl⟩ := mem_bot.mp hc; exact Derivation.map_algebraMap _ q)
    (h.extendScalars (algebraMap ℚ (⊥ : IntermediateField ℚ E)).injective)
  rw [h_step_12033, eq_of_derivation_lem_261] at h0
  exact hf h0

end AuxNs6887

open AuxNs6887 in
theorem aux_sym_7453 : AuxNs6887 := by
  intro f hf hc
  have hfy : derivative f ≠ 0 := fun h => by
    have := derivative_eq_zero.mp h
    omega
  have h_step_54301 : ι (derivative f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective aux_sym_3199 E)).mpr hfy
  obtain ⟨D, h_step_3639⟩ := derivation_eq_lem_21 (a₂ := DivisionRing.toRatAlgebra)
    (m₂ := OreLocalization.instModuleOfIsScalarTower) (aux_sym_124 f)
  have hD : ∀ g, D (ι g) * ι (derivative f) = ι (aux_decl_278 g * derivative f - derivative g * aux_decl_278 f) := by
    intro g
    rw [h_step_3639, aux_eq_lem_12970]
    have h' := h_step_54301
    simp only [ι, map_sub, map_mul] at h' ⊢
    field_simp
  have hDf : D (ι f) = 0 := by
    have : D (ι f) * ι (derivative f) = 0 := by
      rw [hD f]
      simp [ι, mul_comm]
    exact (mul_eq_zero.mp this).resolve_right h_step_54301
  have h_step_14152 : D (ι (C X)) = 1 := by
    rw [h_step_3639, aux_eq_lem_12970, aux_eq_lem_9678, derivative_C]
    simp [ι]
  have aux_sym_5181 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := by
    intro z
    constructor
    · intro hz
      by_contra hnot
      have h_step_21743 : ¬ IsAlgebraic ℚ⟮ι f⟯ z := fun h => hnot (hc z h)
      have h_step_22516 : Algebra.adjoin ℚ (Set.range fun _ : Unit => ι f) ≤ ℚ⟮ι f⟯.toSubalgebra :=
        Algebra.adjoin_le (by rintro _ ⟨_, rfl⟩; exact mem_adjoin_simple_self ℚ (ι f))
      have hind : AlgebraicIndependent ℚ (fun o : Option Unit => o.elim z fun _ => ι f) :=
        AlgebraicIndependent.option_iff.mpr
          ⟨algebraicIndependent_unique_type_iff.mpr (aux_lem_4939 f h_step_54301),
            fun h => h_step_21743 (h.tower_top_of_subalgebra_le h_step_22516)⟩
      have hb := hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [aux_eq_lem_426]; simp)
      have halg := hb.isAlgebraic
      have hle : Algebra.adjoin ℚ (Set.range fun o : Option Unit => o.elim z fun _ => ι f) ≤
          (intermediateFieldDef_47 D).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨o, rfl⟩
        cases o
        exacts [hz, hDf]
      have h0 := eq_zero_of_derivation_lem_96 D (intermediateFieldDef_47 D) (fun c hc => hc)
        ((Algebra.IsAlgebraic.isAlgebraic (ι (C X))).tower_top_of_subalgebra_le hle)
      rw [h_step_14152] at h0
      exact one_ne_zero h0
    · intro hz
      exact (adjoin_simple_le_iff.mpr hDf : ℚ⟮ι f⟯ ≤ intermediateFieldDef_47 D) hz
  exact ⟨D, h_step_14152, hD, aux_sym_5181⟩

end aux_sym_5167.AuxNs288.AuxNs2543
