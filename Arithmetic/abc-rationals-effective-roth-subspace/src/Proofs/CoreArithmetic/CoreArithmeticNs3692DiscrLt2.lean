import Proofs.CoreArithmetic.CoreArithmeticNs3692CoreArithmeticEq
import Proofs.AbelianHeights.AbelianHeightsNs56Rep

section

noncomputable section
open NumberField Module CountingFields

namespace ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692

theorem discr_lt_lem_2 : IsCoreArithmeticEqPred70 := by
  intro C hC d l g hl K _ _ hd
  classical
  have hm : 0 < (discr K).natAbs := Int.natAbs_pos.mpr (discr_ne_zero K)
  have hbound := hC d l g hl K {c : ClassGroup (𝓞 K) // c ^ l = 1} (discr K).natAbs
    (fun c => algebraMap (𝓞 K) K (ArtinGaloisNs1054.ArtinGaloisNs48.AbelianHeightsNs56.gen l c)) hd hm
    (fun p _ h => by simpa using Int.natAbs_dvd_natAbs.mpr h)
    (fun c => ⟨by simpa using ArtinGaloisNs1054.ArtinGaloisNs48.AbelianHeightsNs56.schemes_curves_ne_zero_lem_134 l c,
        ArtinGaloisNs1054.ArtinGaloisNs48.AbelianHeightsNs56.abelian_heights_prop_lem_468 _ l c⟩)
    (fun i j h => ArtinGaloisNs1054.ArtinGaloisNs48.AbelianHeightsNs56.abelian_heights_eq_lem_2022 l hl i j h)
  have habs : ((discr K).natAbs : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [Nat.card_eq_fintype_card, ← habs]
  exact hbound

end ExplicitBounds.CountingFieldsBounds.CoreArithmeticNs3692
