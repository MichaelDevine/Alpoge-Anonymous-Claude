module
public import Proofs.CoreArithmetic.CoreArithmeticNs2000CoreArithmeticNs336

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000

namespace CoreArithmeticNs2608

theorem log_card_sum_le_lem_2 {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end CoreArithmeticNs2608

theorem core_arithmetic_eq_lem_15274 : CoreArithmeticNs2608 := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := CoreArithmeticNs2608.log_card_sum_le_lem_2 wt h μ ν r n η hwt hle
  rw [hh] at key
  have log_height_le_lem_26 : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [log_height_le_lem_26, div_le_iff₀ hn]
  linarith

end Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000
