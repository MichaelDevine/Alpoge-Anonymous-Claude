module
public import Proofs.General.Sum9

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420.aux_sym_5258

namespace AuxNs4453

theorem aux_lem_504 {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end AuxNs4453

theorem aux_lem_19706 : AuxNs4453 := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := AuxNs4453.aux_lem_504 wt h μ ν r n η hwt hle
  rw [hh] at key
  have aux_sym_2075 : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [aux_sym_2075, div_le_iff₀ hn]
  linarith

end aux_sym_5167.aux_sym_9420.aux_sym_5258
