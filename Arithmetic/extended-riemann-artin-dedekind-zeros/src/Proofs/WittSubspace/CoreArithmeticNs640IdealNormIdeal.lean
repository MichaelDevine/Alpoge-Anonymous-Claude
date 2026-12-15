import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.CoreArithmeticNs640Ideal82
import Proofs.WittSubspace.WittSubspaceNs708ArtinGaloisIff
import Proofs.WittSubspace.WittSubspaceNs708Ideal18
import Proofs.WittSubspace.WittSubspaceNs708CardNeZero
import Proofs.WittSubspace.WittSubspaceNs708IdealNormIdeal
import Proofs.WittSubspace.WittSubspaceNs708WittSubspaceNe
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart2

namespace Deduction.WittSubspaceNs668.CoreArithmeticNs640

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_norm_ideal_ne_zero_lem_8 {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k).index ≠ 0 ∧
      (idealDef_82 K n ⊔ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k).index ≤
        n ^ 2 * Ideal.absNorm p ^ ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  have : p.IsPrime := hp.isPrime
  have h_step_hyp_40454 : ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k ≤ ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p 0 :=
    ArtinGaloisNs1706.WittSubspaceNs1036.artin_galois_le_of_ideal_prime_lem_6 p (Nat.zero_le k)
  have hz : IsPrimitiveRoot (⟨ζ, hζ.isIntegral hn⟩ : 𝓞 K) n :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap (𝓞 K) K) hζ
      RingOfIntegers.coe_injective
  obtain ⟨g, hg⟩ := WittSubspaceNs708.artin_galois_iff_of_ideal_coeff_lem p hp
  obtain ⟨f, hf⟩ := WittSubspaceNs708.abelian_heights_prop_of_mvpoly_poly_lem_34 p hp k
  have hpk : p ^ k ≠ ⊥ :=
    pow_ne_zero _ (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'
  have : Finite (𝓞 K ⧸ p ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ hpk
  have : Finite (𝓞 K ⧸ p ^ k)ˣ := inferInstance
  obtain ⟨h1, h2⟩ := WittSubspaceNs708.card_ne_zero_lem_10 n f _ hf
  have h3 := WittSubspaceNs708.ideal_norm_ideal_card_le_lem hn hz p hp k hk.le
  obtain ⟨h4, h5⟩ := WittSubspaceNs708.witt_subspace_ne_zero_lem_120 hn g _ _ hg h_step_hyp_40454 h1
  refine ⟨h4, h5.trans ?_⟩
  calc n * ((powMonoidHom n : _ →* _).range ⊔
          (ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p k).subgroupOf (ArtinGaloisNs1706.WittSubspaceNs1036.IsAbsIdealExistsPred K p 0)).index
      ≤ n * (n * Ideal.absNorm p ^ ArtinGaloisNs1706.WittSubspaceNs1036.sumDef_10 K (Ideal.span {(n : 𝓞 K)}) p) :=
        Nat.mul_le_mul_left _ (h2.trans h3)
    _ = _ := by ring

end

end Deduction.WittSubspaceNs668.CoreArithmeticNs640
