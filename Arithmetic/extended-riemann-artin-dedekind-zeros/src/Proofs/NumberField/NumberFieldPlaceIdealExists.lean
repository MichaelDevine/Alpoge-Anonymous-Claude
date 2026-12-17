import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.NumberField.NumberFieldPlaceComplex6
import Proofs.NumberField.NumberFieldPlaceSubmoduleEq7
import Proofs.Galois.GaloisNumberFieldPlaceEq16
import Proofs.NumberField.NumberFieldPlaceSubmoduleEq8
import Proofs.Galois.GaloisNumberFieldPlaceLe13
import Proofs.Galois.GaloisNumberFieldPlace14
import Proofs.NumberField.NumberFieldPlaceIdeal16
import Proofs.Galois.GaloisNumberFieldPlace12
import Proofs.Galois.GaloisNumberFieldPlaceEq30
import Proofs.General.AuxLemmas1418
import Proofs.General.AuxLemmas1430

namespace AuxNs288.AuxNs3937

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem number_field_exists_lem_4 {K : Type} [Field K] [NumberField K] (c : aux_sym_851 K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M), numberFieldComplexDerivDef_2 c M := by
  classical
  obtain ⟨n₀, hn₀, hc⟩ := ideal_lt_lem_2 c
  have hn : 3 ≤ n₀ * 3 := by omega
  obtain ⟨K', _, _, _, _, hab', hK', ζ, hζ⟩ := galois_number_field_eq_lem K hn
  obtain ⟨c', aux_sym_3024, hc'⟩ := aux_eq_lem_5601 hK' c
  have h_step_50998 : ∀ I : Ideal (𝓞 K'), I ≠ ⊥ → IsCoprime I c'.modulus → c'.toFun I ^ (n₀ * 3) = 1 := by
    intro I hI hcop
    have aux_sym_8036 : c'.toFun I ≠ 0 := fun h0 => ((c'.eq_zero_iff I hI).mp h0) hcop
    have aux_sym_5952 : Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun h => hI (Ideal.relNorm_eq_bot_iff.mp h)
    have h_step_21458 : IsCoprime (Ideal.relNorm (𝓞 K) I) c.modulus := by
      by_contra hnc
      apply aux_sym_8036
      rw [hc' I]
      exact (c.eq_zero_iff _ aux_sym_5952).mpr hnc
    rw [hc' I, pow_mul, hc _ aux_sym_5952 h_step_21458, one_pow]
  obtain ⟨L, _, _, _, _, hab, ψ, a, ha, hψ⟩ := galois_number_field_le_lem_3 hn hζ c' h_step_50998
  have hr : galoisNumberFieldPlaceDef := AuxNs288.aux_lem_10602
  have hhk : numberFieldComplexDerivDef_4 := AuxNs288.aux_lem_31251
  have h_step_43093 : ∀ p : Ideal (𝓞 K'), p.IsMaximal → ¬ a ≤ p →
      c'.toFun p = (AuxNs4586.aux_sym_857 hr ψ).toFun p := by
    intro p hp hap
    obtain ⟨h_step_5122, aux_sym_1515⟩ := hψ p hp hap
    obtain ⟨Q, h_step_39640, h_step_37⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQ : Q.under (𝓞 K') = p := h_step_37.over.symm
    have aux_sym_7472 := AuxNs3766.eq_of_galois_number_field_lem_9 h_step_5122 Q hQ
    have hσ := AuxNs3766.of_galois_number_field_lem hab hp h_step_5122 Q hQ
    have hd := (hr K' L ψ).choose_spec.1 Q (AuxNs3766.aux_decl_111 K' L p) hσ
    have h_step_28198 : ∀ g ∈ Q.inertia Gal(L/K'), ψ g = 1 := by
      intro g hg
      rw [aux_sym_7472, Subgroup.mem_bot] at hg
      rw [hg, map_one]
    rw [if_pos h_step_28198, hQ] at hd
    rw [aux_sym_1515]
    exact hd.symm
  have aux_sym_2075 : numberFieldComplexDerivDef_2 c' L :=
    of_number_field_ideal_lem_7 hhk a ha h_step_43093 (of_galois_number_field_lem_9 hab hr hhk ψ)
  exact ⟨L, inferInstance, inferInstance, of_number_field_ideal_lem_5 hr hhk hab' c c' hc' aux_sym_2075⟩

end

end AuxNs288.AuxNs3937
