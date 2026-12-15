module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154

open NumberField

namespace AbelianHeightsNs62

theorem abelian_heights_eq_of_coprime_lem_8 {a b : ℤ} (h : IsCoprime a b) (hb : 0 < b) :
    ((a / b : ℚ).num.natAbs = a.natAbs ∧ (a / b : ℚ).den = b.natAbs) := by
  have hc : Nat.Coprime a.natAbs b.natAbs := Int.isCoprime_iff_gcd_eq_one.mp h
  refine ⟨by rw [Rat.num_div_eq_of_coprime hb hc], ?_⟩
  have := Rat.den_div_eq_of_coprime hb hc
  omega

theorem abelian_heights_eq_of_coprime_lem_2 {a b : ℤ} (h : IsCoprime a b) (hb : b ≠ 0) :
    max (a / b : ℚ).num.natAbs (a / b : ℚ).den = max a.natAbs b.natAbs := by
  rcases hb.lt_or_gt with hb | hb
  · have h' : IsCoprime (-a) (-b) := h.neg_neg
    have hq : ((-a : ℤ) / (-b : ℤ) : ℚ) = (a / b : ℚ) := by push_cast; exact neg_div_neg_eq _ _
    obtain ⟨h1, h2⟩ := abelian_heights_eq_of_coprime_lem_8 h' (by omega)
    rw [hq] at h1 h2
    rw [h1, h2, Int.natAbs_neg, Int.natAbs_neg]
  · obtain ⟨h1, h2⟩ := abelian_heights_eq_of_coprime_lem_8 h hb
    rw [h1, h2]

end AbelianHeightsNs62

theorem abelian_heights_eq_lem_584 : AbelianHeightsNs62 := by
  intro a b h hb
  have ha : ((a : 𝓞 ℚ) : ℚ) = (a : ℚ) := rfl
  have hb' : ((b : 𝓞 ℚ) : ℚ) = (b : ℚ) := rfl
  rw [AbcStatement.ht, ha, hb', Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max,
    AbelianHeightsNs62.abelian_heights_eq_of_coprime_lem_2 h hb, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]

end Arithmetic2.LinearRecurrenceNs154
