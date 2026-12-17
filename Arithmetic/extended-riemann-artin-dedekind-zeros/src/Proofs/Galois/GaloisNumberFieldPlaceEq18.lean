import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq30
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq22
import Proofs.NumberField.NumberFieldPlaceComplex7
import Proofs.NumberField.NumberFieldPlaceFinrankNe5
import Proofs.Galois.GaloisIntermediateFieldNumberField50
import Proofs.Galois.GaloisIntermediateFieldNumberField43
import Proofs.Galois.GaloisNumberFieldPlaceIff2
import Proofs.Galois.GaloisNumberFieldSubmoduleLe

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem eq_of_ideal_complex_lem_3 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (AuxNs4586.aux_sym_857 hr χ).toFun p = (AuxNs4586.aux_sym_857 hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with h_step_40154
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ AuxNs3766.idealDef_114 K K' p →
      ψ (AuxNs3766.aux_decl_111 K K' p) = 1 := by
    intro p hp hap h_step_5122
    obtain ⟨Q, h_step_30683, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := AuxNs3766.of_galois_number_field_lem hab hp h_step_5122 Q hQ
    have aux_sym_7472 := AuxNs3766.eq_of_galois_number_field_lem_9 h_step_5122 Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (AuxNs3766.aux_decl_111 K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (AuxNs3766.aux_decl_111 K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [aux_sym_7472] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (AuxNs3766.aux_decl_111 K K' p) = χ' (AuxNs3766.aux_decl_111 K K' p) := Units.ext hh
    rw [h_step_40154, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (AuxNs4586.aux_lem_6955 (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with h_step_20199
  have hm : m ≠ ⊥ := by
    rw [h_step_20199, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ AuxNs3766.idealDef_114 K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun h_step_5122 => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have aux_sym_6589 : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q h_step_30683 hQ
      have := h_step_30683
      change Q.under (𝓞 K) = p at hQ
      have hr' := h_step_5122
      rw [← hQ] at hr'
      exact (AuxNs3766.AuxNs428.iff_of_ideal_lem_23 Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) aux_sym_6589
  have hc : IsCyclic Gal(↥(AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ)/K) :=
    AuxNs3766.of_complex_lem_147 _ (AuxNs3766.AuxNs428.injective_of_complex_lem_2 ψ)
  have aux_sym_446 := AuxNs3766.ideal_subgroup_eq_of_galois_lem AuxNs3766.aux_lem_9672 hc m hm
  have aux_sym_5181 : ∀ g : Gal(↥(AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ)/K), AuxNs3766.AuxNs428.galoisSubgroupComplexDef ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ AuxNs3766.idealDef_114 K (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ) p ∧ IsCoprime p m ∧
        AuxNs3766.aux_decl_111 K (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ) p = g} := by
      rw [aux_sym_446]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ AuxNs3766.idealDef_114 K (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ) p ∧ IsCoprime p m ∧
        AuxNs3766.aux_decl_111 K (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ) p = g} ≤ (AuxNs3766.AuxNs428.galoisSubgroupComplexDef ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, h_step_48379, hcop, rfl⟩
      obtain ⟨hap, h_step_5122⟩ := good p hp hcop
      obtain ⟨Q, h_step_30683, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := AuxNs3766.of_galois_number_field_lem hab hp h_step_5122 Q hQ
      have hτ := AuxNs3766.AuxNs428.alg_hom_of_ideal_lem_6 (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ) hσ
      have hQF : (Q.under (𝓞 (AuxNs3766.AuxNs428.intermediateFieldDef_47 ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at h_step_48379
      have e := AuxNs3766.AuxNs428.eq_of_ideal_complex_lem_4 (AuxNs3766.AuxNs428.galoisSubgroupComplexDef ψ) h_step_48379 hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, AuxNs3766.AuxNs428.alg_hom_eq_of_complex_lem_4]
      exact key p hp hap h_step_5122
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← AuxNs3766.AuxNs428.alg_hom_eq_of_complex_lem_4 ψ σ]
    exact aux_sym_5181 _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [h_step_40154, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end AuxNs288.AuxNs3937
