module

public import Proofs.AbelianHeights.CorollariesAbelianHeights358

@[expose] public section

namespace Corollaries

open WeierstrassCurve Polynomial

private lemma abelian_heights_eq_lem_1764 {K : Type} [Field K] (W : WeierstrassCurve K) {n : ℕ}
    (hn : Odd n) : W.ΨSq (n : ℤ) = W.preΨ (n : ℤ) ^ 2 := by
  simp [ΨSq_ofNat, preΨ_ofNat, Nat.not_even_iff_odd.mpr hn]

theorem abs_eq_lem_66 : IsAbelianHeightsEqPred1114 := by
  classical
  intro h K _ W P n _ hn _ hP
  cases P with
  | zero => exact absurd rfl hP
  | @some x y hxy =>
    have key := (h K W x y hxy (n : ℤ)).1
    rw [natCast_zsmul, abelian_heights_eq_lem_1764 W hn, eval_pow,
      pow_eq_zero_iff two_ne_zero] at key
    simpa [Affine.Point.xRep_some] using key

end Corollaries
