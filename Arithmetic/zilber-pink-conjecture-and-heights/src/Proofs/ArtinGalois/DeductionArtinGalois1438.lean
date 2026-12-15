import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def artinGaloisDef_1438 (σ : Gal(L/K)) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers σ)

def primeSpectrumDef_8 (σ : Gal(L/K)) : Gal(L/artinGaloisDef_1438 σ) :=
  IntermediateField.fixingSubgroupEquiv (artinGaloisDef_1438 σ) ⟨σ, by
    rw [artinGaloisDef_1438, IntermediateField.fixingSubgroup_fixedField]; exact Subgroup.mem_zpowers σ⟩

def primeSpectrumDef_26 (F : Type) [Field F] [NumberField F] [Algebra F L]
    (Q : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := Q.asIdeal.under (𝓞 F)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 F) Q.ne_bot

theorem card_eq_lem_406 (σ : Gal(L/K)) (x : L) : primeSpectrumDef_8 σ x = σ x := by
  rfl

theorem finrank_card_eq_lem_12 (σ : Gal(L/K)) : Nat.card Gal(L/artinGaloisDef_1438 σ) = orderOf σ := by
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (artinGaloisDef_1438 σ)).toEquiv]
  show Nat.card (IntermediateField.fixingSubgroup
    (IntermediateField.fixedField (Subgroup.zpowers σ))) = orderOf σ
  rw [IntermediateField.fixingSubgroup_fixedField, Nat.card_zpowers]

theorem galois_finrank_card_eq_lem_2 (σ : Gal(L/K)) : Module.finrank (artinGaloisDef_1438 σ) L = orderOf σ := by
  rw [← IsGalois.card_aut_eq_finrank, finrank_card_eq_lem_12]

theorem artin_galois_eq_lem_6368 (σ : Gal(L/K)) : ∀ a b : Gal(L/artinGaloisDef_1438 σ), a * b = b * a := by
  intro a b
  have hE : (artinGaloisDef_1438 σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  apply (IntermediateField.fixingSubgroupEquiv (artinGaloisDef_1438 σ)).symm.injective
  rw [map_mul, map_mul]
  have hx := hE.le ((IntermediateField.fixingSubgroupEquiv (artinGaloisDef_1438 σ)).symm a).2
  have hy := hE.le ((IntermediateField.fixingSubgroupEquiv (artinGaloisDef_1438 σ)).symm b).2
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hy
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hm, ← hn, zpow_mul_comm]

theorem finrank_eq_lem_26 (σ : Gal(L/K)) :
    Module.finrank ℚ L = Module.finrank ℚ (artinGaloisDef_1438 σ) * orderOf σ := by
  rw [← galois_finrank_card_eq_lem_2 σ, Module.finrank_mul_finrank]

theorem card_eq_lem_310 {G : Type} [Group G] [Finite G] (σ : G) :
    cardNcardAbsDef σ = 1 / (Nat.card (Subgroup.centralizer ({σ} : Set G)) : ℝ) := by
  have h_closed_hyp_32 : {τ | IsConj σ τ} = MulAction.orbit (ConjAct G) σ := by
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
  have h_ne_zero_hyp_1506 : (Nat.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  unfold cardNcardAbsDef
  rw [h_closed_hyp_32, div_eq_div_iff h_ne_zero_hyp_1506 hC, one_mul]
  exact key

theorem card_eq_lem_338 {G : Type} [Group G] [Finite G] (hab : ∀ a b : G, a * b = b * a)
    (σ : G) : cardNcardAbsDef σ = 1 / (Nat.card G : ℝ) := by
  have h_closed_hyp_32 : {τ | IsConj σ τ} = {σ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨c, hc⟩ := isConj_iff.mp h
      rw [← hc, hab c σ, mul_inv_cancel_right]
    · rintro rfl
      exact IsConj.refl _
  unfold cardNcardAbsDef
  rw [h_closed_hyp_32, Set.ncard_singleton, Nat.cast_one]

theorem card_dvd_lem_10 {G : Type} [Group G] [Finite G] (σ : G) :
    orderOf σ ∣ Nat.card (Subgroup.centralizer ({σ} : Set G)) := by
  rw [← Nat.card_zpowers]
  apply Subgroup.card_dvd_of_le
  rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]

end

end ArtinGaloisNs2122
end Deduction
