import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceIdeal13
import Proofs.Galois.GaloisNumberFieldIdeal10
import Proofs.NumberField.NumberFieldPlaceFinrank76
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq24
import Proofs.NumberField.NumberFieldPlaceFinrankLe95
import Proofs.Galois.GaloisNumberFieldSubmoduleLe
import Proofs.Galois.GaloisNumberFieldPlaceEq44

namespace AuxNs288
namespace AuxNs4586

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem of_complex_lem_582 (hr : galoisNumberFieldPlaceDef) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {ψ : Gal(L/K) →* ℂˣ} (hψ : ψ ≠ 1) : ¬ (aux_sym_857 hr ψ).aux_sym_72 := by
  classical
  intro hP
  set N : Subgroup Gal(L/K) := ψ.ker with hN
  set M : IntermediateField K L := IntermediateField.fixedField N with hM
  have hfix : M.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
  have hspec := (hr K L ψ).choose_spec.1
  set S : Finset (HeightOneSpectrum (𝓞 K)) := (aux_lem_6955 (K := K) (L := L)).toFinset with hS
  have hsplit : ∀ v ∈ ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ),
      (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ∧
      ∀ w ∈ v.asIdeal.primesOver (𝓞 M), Ideal.absNorm w = Ideal.absNorm v.asIdeal := by
    intro v aux_sym_6589
    have hv' : v ∉ idealDef_16 K L := fun h => aux_sym_6589 (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr h))
    obtain ⟨Q, h_step_30683, h_step_40344, hI⟩ : ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
        Q.inertia Gal(L/K) = ⊥ := by
      by_contra hcon
      apply hv'
      show ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥
      intro Q h_step_30683 h_step_40344 hI
      exact hcon ⟨Q, h_step_30683, h_step_40344, hI⟩
    have := h_step_30683
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have hc := hspec Q σ hσ
    have aux_sym_3246 : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 := by
      intro g hg
      rw [hI] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_of_eq_true _ _ (eq_true aux_sym_3246), h_step_40344] at hc
    have aux_sym_8036 : (aux_sym_857 hr ψ).toFun v.asIdeal ≠ 0 := by
      change (hr K L ψ).choose.toFun v.asIdeal ≠ 0
      rw [hc]
      exact Units.ne_zero _
    have hcop : IsCoprime v.asIdeal (aux_sym_857 hr ψ).modulus := by
      by_contra h
      exact aux_sym_8036 (((aux_sym_857 hr ψ).eq_zero_iff v.asIdeal v.ne_bot).mpr h)
    have h1 := hP v.asIdeal v.ne_bot hcop
    have h_step_6970 : σ ∈ N := by
      rw [hN, MonoidHom.mem_ker]
      apply Units.ext
      change ((ψ σ : ℂˣ) : ℂ) = 1
      rw [← hc]
      exact h1
    have hD : MulAction.stabilizer Gal(L/K) Q ≤ M.fixingSubgroup := by
      rw [subgroup_eq_of_ideal_lem hI hσ, hfix]
      exact (Subgroup.zpowers_le).mpr h_step_6970
    exact finrank_ideal_eq_of_galois_lem_2 hab M Q v.asIdeal h_step_40344 hD
  have aux_sym_8921 : Module.finrank K M = 1 := by
    apply finrank_eq_of_number_field_ideal_lem K M S
    intro n
    have hsum := finrank_ideal_le_of_number_field_lem_12 K M ((S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) hsplit n
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    set f : HeightOneSpectrum (𝓞 K) → ℝ := fun v => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 with hf
    have hfin : (Function.support f).Finite := by
      refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
        (fun a _ b _ h => HeightOneSpectrum.ext h)).subset ?_
      intro v aux_sym_6589
      rw [Function.mem_support] at aux_sym_6589
      obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_6589
      show Ideal.absNorm v.asIdeal ≤ n
      split_ifs at hk' with h
      · by_cases h0 : Ideal.absNorm v.asIdeal = 0
        · exact absurd (by rw [h0]; simp) hk'
        · rw [← h]
          have aux_sym_6640 := (Finset.mem_Icc.mp hk).1
          exact le_self_pow (Nat.one_le_iff_ne_zero.mpr h0) (by omega)
      · exact absurd rfl hk'
    show (∑ᶠ v, f v) - ∑ v ∈ S, f v = ∑ᶠ v ∈ (S : Set (HeightOneSpectrum (𝓞 K)))ᶜ, f v
    rw [← finsum_mem_univ, ← finsum_mem_inter_add_sdiff' (t := (S : Set (HeightOneSpectrum (𝓞 K))))
      (by simpa using hfin), Set.univ_inter, finsum_mem_coe_finset, ← Set.compl_eq_univ_sdiff]
    ring
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp aux_sym_8921
  have htop : N = ⊤ := by rw [← hfix, hbot, IntermediateField.fixingSubgroup_bot]
  apply hψ
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.one_apply]
  have hg : g ∈ N := htop ▸ Subgroup.mem_top g
  exact MonoidHom.mem_ker.mp hg

end

end AuxNs4586
end AuxNs288
