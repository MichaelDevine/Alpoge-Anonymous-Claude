import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def intermediateFieldSubgroupDef_2 (σ : Gal(L/K)) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers σ)

def intermediateFieldSubgroupDef (σ : Gal(L/K)) : Gal(L/intermediateFieldSubgroupDef_2 σ) :=
  IntermediateField.fixingSubgroupEquiv (intermediateFieldSubgroupDef_2 σ) ⟨σ, by
    rw [intermediateFieldSubgroupDef_2, IntermediateField.fixingSubgroup_fixedField]; exact Subgroup.mem_zpowers σ⟩

def idealDef_38 (F : Type) [Field F] [NumberField F] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := Q.asIdeal.under (𝓞 F)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 F) Q.ne_bot

theorem aux_eq_lem_9547 (σ : Gal(L/K)) (x : L) : intermediateFieldSubgroupDef σ x = σ x := by
  rfl

theorem card_eq_lem_69 (σ : Gal(L/K)) : Nat.card Gal(L/intermediateFieldSubgroupDef_2 σ) = orderOf σ := by
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (intermediateFieldSubgroupDef_2 σ)).toEquiv]
  show Nat.card (IntermediateField.fixingSubgroup
    (IntermediateField.fixedField (Subgroup.zpowers σ))) = orderOf σ
  rw [IntermediateField.fixingSubgroup_fixedField, Nat.card_zpowers]

theorem finrank_eq_lem_11 (σ : Gal(L/K)) : Module.finrank (intermediateFieldSubgroupDef_2 σ) L = orderOf σ := by
  rw [← IsGalois.card_aut_eq_finrank, card_eq_lem_69]

theorem aux_eq_lem_10147 (σ : Gal(L/K)) : ∀ a b : Gal(L/intermediateFieldSubgroupDef_2 σ), a * b = b * a := by
  intro a b
  have hE : (intermediateFieldSubgroupDef_2 σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  apply (IntermediateField.fixingSubgroupEquiv (intermediateFieldSubgroupDef_2 σ)).symm.injective
  rw [map_mul, map_mul]
  have hx := hE.le ((IntermediateField.fixingSubgroupEquiv (intermediateFieldSubgroupDef_2 σ)).symm a).2
  have hy := hE.le ((IntermediateField.fixingSubgroupEquiv (intermediateFieldSubgroupDef_2 σ)).symm b).2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, zpow_mul_comm]

theorem finrank_eq_lem_10 (σ : Gal(L/K)) :
    Module.finrank ℚ L = Module.finrank ℚ (intermediateFieldSubgroupDef_2 σ) * orderOf σ := by
  rw [← finrank_eq_lem_11 σ, Module.finrank_mul_finrank]

theorem subgroup_card_eq_lem {G : Type} [Group G] [Finite G] (σ : G) :
    cardDef_108 σ = 1 / (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) := by
  have h_step_10179 : {τ | IsConj σ τ} = MulAction.orbit (ConjAct G) σ := by
    ext τ
    rw [Set.mem_ofPred_eq, ConjAct.mem_orbit_conjAct, isConj_comm]
  have hidx := MulAction.index_stabilizer (ConjAct G) σ
  have hmul := (MulAction.stabilizer (ConjAct G) σ).index_mul_card
  have hcard : Nat.card (MulAction.stabilizer (ConjAct G) σ) =
      Nat.card (Subgroup.centralizer ({σ} : Set G)) :=
    Nat.card_congr (Equiv.subtypeEquiv ConjAct.ofConjAct.toEquiv (fun x => by
      rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, Subgroup.mem_centralizer_singleton_iff,
        mul_inv_eq_iff_eq_mul]
      rfl))
  have hG : Nat.card (ConjAct G) = Nat.card G := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have key : ((MulAction.orbit (ConjAct G) σ).ncard : ℝ) *
      (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) = (Nat.card G : ℝ) := by
    rw [← hidx, ← hcard, ← hG]
    exact_mod_cast hmul
  have hC : (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Nat.card_pos).ne'
  have h_step_41509 : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold cardDef_108
  rw [h_step_10179, div_eq_div_iff h_step_41509 hC, one_mul]
  exact key

theorem card_eq_lem_97 {G : Type} [Group G] [Finite G] (hab : ∀ a b : G, a * b = b * a)
    (σ : G) : cardDef_108 σ = 1 / (Nat.card G : ℝ) := by
  have h_step_10179 : {τ | IsConj σ τ} = {σ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc, hab c σ, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  unfold cardDef_108
  rw [h_step_10179, Set.ncard_singleton, Nat.cast_one]

theorem subgroup_card_lem_2 {G : Type} [Group G] [Finite G] (σ : G) :
    orderOf σ ∣ Nat.card (Subgroup.centralizer ({σ} : Set G)) := by
  rw [← Nat.card_zpowers]
  apply Subgroup.card_dvd_of_le
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]

end

end AuxNs4586
end AuxNs288
