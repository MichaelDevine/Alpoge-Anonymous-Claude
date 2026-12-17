import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.Galois.GaloisNumberFieldPlaceExists
import Proofs.Galois.GaloisNumberFieldPlace27
import Proofs.Galois.GaloisNumberFieldPlace38
import Proofs.Galois.GaloisNumberFieldPlaceEq46
import Proofs.NumberField.NumberFieldPlaceRingHom2
import Proofs.Galois.GaloisNumberFieldPlaceLe3

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem le_of_ideal_finset_lem_3 {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (aux_sym_446 : AuxNs3766.AuxNs5869.numberFieldIdealDef_4 K (· ∈ S))
    (hnS : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S) (k : ℕ)
    (hk : ∀ p ∈ S, 2 * AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    AuxNs3766.AuxNs5869.idealSubgroupFinsetDef K S ⊓ (subgroupDef_19 K n ⊔ idealSubgroupFinsetDef_4 K S k) ≤ subgroupDef_19 K n := by
  intro u hu
  rw [Subgroup.mem_inf] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have aux_sym_1930 : 0 < n := by omega
  obtain ⟨L, _, _, _, _, hL⟩ := galois_number_field_exists_of_finset_lem aux_sym_1930 hζ {u}
  have hL' : numberFieldAlgHomDef_20 K n L {u} := by simpa using hL
  have hcyc := of_galois_lem_3 aux_sym_1930 hζ hL'
  have hloc : ∀ p ∈ S, u ∈ subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
    intro p hp
    have hle : idealSubgroupFinsetDef_4 K S k ≤ AuxNs3766.AuxNs5869.idealSubgroupDef K p k := by
      unfold idealSubgroupFinsetDef_4
      exact iInf₂_le p hp
    exact sup_le_sup_left hle _ hu2
  have h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ AuxNs3766.idealDef_114 K L p := by
    intro p hp
    by_cases hpS : p ∈ S
    · exact (eq_of_galois_ideal_lem_6 aux_sym_1930 hζ hL' p hp k (hk p hpS) (hloc p hpS)).1
    · have hnp : (n : 𝓞 K) ∉ p := fun h => hpS (hnS p hp h)
      refine of_galois_ideal_lem_2 aux_sym_1930 hζ hL' p hp hnp ?_
      intro v aux_sym_6589
      rw [Set.mem_singleton_iff] at aux_sym_6589
      subst aux_sym_6589
      unfold AuxNs3766.AuxNs5869.idealSubgroupFinsetDef at hu1
      rw [Subgroup.mem_iInf] at hu1
      have := hu1 p
      rw [Subgroup.mem_iInf] at this
      exact this ⟨hp, hpS⟩
  have h_step_34589 : ∀ p ∈ S, AuxNs3766.aux_decl_111 K L p = 1 := fun p hp =>
    (eq_of_galois_ideal_lem_6 aux_sym_1930 hζ hL' p (hS p hp) k (hk p hp) (hloc p hp)).2
  have hfin : Module.finrank K L = 1 :=
    finrank_eq_lem_2 hcyc (of_place_lem_16 hn hζ) h_step_5122 S hS aux_sym_446 h_step_34589
  obtain ⟨α, hα⟩ := hL'.1 u (Set.mem_singleton u)
  have htop : (⊥ : Subalgebra K L) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one hfin
  have h_step_54693 : α ∈ (⊥ : Subalgebra K L) := by rw [htop]; exact Algebra.mem_top
  obtain ⟨a, rfl⟩ := Algebra.mem_bot.1 h_step_54693
  have hau : a ^ n = (u : K) := by
    apply (algebraMap K L).injective
    rw [map_pow]
    exact hα
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hau
    exact u.ne_zero hau.symm
  refine ⟨Units.mk0 a ha, ?_⟩
  ext
  simp [hau]

end

end AuxNs288.AuxNs3937.AuxNs1215
