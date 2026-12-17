import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14
import Proofs.NumberField.NumberFieldPlaceIdealLe19
import Proofs.NumberField.NumberFieldPlaceIdeal12
import Proofs.NumberField.NumberFieldPlaceSubgroupNeZero2
import Proofs.NumberField.NumberFieldPlaceSubmoduleLe4
import Proofs.NumberField.NumberFieldPlaceSubgroupNeZero
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_ne_zero_lem_8 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k).index ≠ 0 ∧
      (subgroupDef_19 K n ⊔ AuxNs3766.AuxNs5869.idealSubgroupDef K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have h_step_35719 : AuxNs3766.AuxNs5869.idealSubgroupDef K p k ≤ AuxNs3766.AuxNs5869.idealSubgroupDef K p 0 :=
    AuxNs3766.AuxNs5869.le_of_ideal_lem_7 p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := AuxNs4151.of_ideal_lem_103 p hp
  obtain ⟨f, hf⟩ := AuxNs4151.aux_lem_9818 p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := AuxNs4151.card_ne_zero_of_subgroup_lem n f _ hf
  have h3 := AuxNs4151.ideal_card_le_lem hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := AuxNs4151.ne_zero_of_subgroup_lem_3 hn g _ _ hg h_step_35719 h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (AuxNs3766.AuxNs5869.idealSubgroupDef K p k).subgroupOf (AuxNs3766.AuxNs5869.idealSubgroupDef K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ AuxNs3766.AuxNs5869.aux_sym_199 K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end AuxNs288.AuxNs3937.AuxNs1215
