import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8
import Proofs.ArtinGalois.DeductionIdealCoprimeExists
import Proofs.WittSubspace.DeductionWittSubspaceInj
import Proofs.WittSubspace.DeductionWittSubspaceNePart2
import Proofs.ArtinGalois.DeductionArtinGalois1020
import Proofs.ArtinGalois.DeductionArtinGaloisEq
import Proofs.ArtinGalois.DeductionArtinGaloisIffPart3
import Proofs.ArtinGalois.DeductionArtinGaloisLePart3

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem artin_galois_eq_of_ideal_lem_10 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun p = (ArtinGaloisNs2122.artinGaloisDef_146 hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with h_step_hyp_45494
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K K' p →
      ψ (ArtinGaloisNs1706.convexMeasureDef_12 K K' p) = 1 := by
    intro p hp hap h_sum_eq_zero_hyp
    obtain ⟨Q, h_eq_hyp_5318, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := ArtinGaloisNs1706.artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q hQ
    have core_arithmetic_prop_lem_2620 := ArtinGaloisNs1706.artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (ArtinGaloisNs1706.convexMeasureDef_12 K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (ArtinGaloisNs1706.convexMeasureDef_12 K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [core_arithmetic_prop_lem_2620] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (ArtinGaloisNs1706.convexMeasureDef_12 K K' p) = χ' (ArtinGaloisNs1706.convexMeasureDef_12 K K' p) := Units.ext hh
    rw [h_step_hyp_45494, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (ArtinGaloisNs2122.ideal_ne_lem_8 (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with h_step_hyp_22828
  have hm : m ≠ ⊥ := by
    rw [h_step_hyp_22828, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun h_sum_eq_zero_hyp => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have core_arithmetic_eq_lem_15176 : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q h_eq_hyp_5318 hQ
      have := h_eq_hyp_5318
      change Q.under (𝓞 K) = p at hQ
      have hr' := h_sum_eq_zero_hyp
      rw [← hQ] at hr'
      exact (ArtinGaloisNs1706.ArtinGaloisNs86.artin_galois_iff_of_ideal_lem_4 Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) core_arithmetic_eq_lem_15176
  have hc : IsCyclic Gal(↥(ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ)/K) :=
    ArtinGaloisNs1706.witt_subspace_prop_of_inj_lem_2 _ (ArtinGaloisNs1706.ArtinGaloisNs86.inj_eq_lem_110 ψ)
  have polynomial_rings_eq_lem_148 := ArtinGaloisNs1706.ideal_coprime_exists_of_galois_lem ArtinGaloisNs1706.witt_subspace_eq_lem_1018 hc m hm
  have det_exists_lem_30 : ∀ g : Gal(↥(ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ)/K), ArtinGaloisNs1706.ArtinGaloisNs86.galoisDef_4 ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ) p ∧ IsCoprime p m ∧
        ArtinGaloisNs1706.convexMeasureDef_12 K (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ) p = g} := by
      rw [polynomial_rings_eq_lem_148]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ) p ∧ IsCoprime p m ∧
        ArtinGaloisNs1706.convexMeasureDef_12 K (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ) p = g} ≤ (ArtinGaloisNs1706.ArtinGaloisNs86.galoisDef_4 ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, h_step_hyp_54626, hcop, rfl⟩
      obtain ⟨hap, h_sum_eq_zero_hyp⟩ := good p hp hcop
      obtain ⟨Q, h_eq_hyp_5318, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := ArtinGaloisNs1706.artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp Q hQ
      have hτ := ArtinGaloisNs1706.ArtinGaloisNs86.artin_galois_prop_of_ideal_lem_28 (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ) hσ
      have hQF : (Q.under (𝓞 (ArtinGaloisNs1706.ArtinGaloisNs86.artinGaloisDef_1020 ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at h_step_hyp_54626
      have e := ArtinGaloisNs1706.ArtinGaloisNs86.artin_galois_eq_of_ideal_lem_64 (ArtinGaloisNs1706.ArtinGaloisNs86.galoisDef_4 ψ) h_step_hyp_54626 hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, ArtinGaloisNs1706.ArtinGaloisNs86.artin_galois_eq_lem_6578]
      exact key p hp hap h_sum_eq_zero_hyp
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← ArtinGaloisNs1706.ArtinGaloisNs86.artin_galois_eq_lem_6578 ψ σ]
    exact det_exists_lem_30 _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [h_step_hyp_45494, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end Deduction.WittSubspaceNs668
