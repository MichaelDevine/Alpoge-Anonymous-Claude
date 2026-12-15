import Proofs.CoreArithmetic.CoreArithmeticNs1398SubmoduleIff
import Proofs.CoreArithmetic.CoreArithmeticNs1398DetEq278
import Proofs.PolynomialRings.CoreArithmeticNs1398AbelianHeightsLe

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1398

theorem tensor_liouville_prop_lem_2 : IsAnalyticNormAbsExistsPred := fun s ζ F R o b a n f d h z => by
  have u : MatrixLinearNs1610 900 a ⊆ MatrixLinearNs1610 1000 a := fun y m j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩
  have l : ((F^[2] R : ℕ) : ℝ) ≤ (F^[3] R : ℕ) := Nat.cast_le.2 (o.mono R (by decide))
  have d' : DifferentiableOn ℂ (fun y => (f y)⁻¹) (MatrixLinearNs1610 1000 a) := d.differentiableOn.inv z
  have g := fun y m => (submodule_mem_lem_284 s ζ F R o b a n f d h y m).trans l
  have g' := fun y m => (norm_prod_le_of_diff_on_diff_lem o b n h (σ := -1) rfl (by simpa only [zpow_neg_one] using d') y m).trans l
  simp only [zpow_neg_one] at g'
  choose α i j using absDef_262 (d.differentiableOn.mono u) g (fun y m => z y (u m)) g'
  refine ⟨α, fun j => (i j).trans (Nat.cast_le.2 (o.le 3 R)), fun y m => ?_⟩
  have v := det_eq_lem_278 (d.differentiableOn.mono u) g (fun k => (neg_le_abs _).trans (i k)) (fun k y m => (j k y m).1) m
  have w := det_eq_lem_278 (d'.mono u) g' (fun k => (neg_neg (α k)).trans_le ((le_abs_self _).trans (i k))) (fun k y m => (j k y m).2) m
  simp only [neg_neg, norm_inv] at w
  simp only [zpow_neg, Finset.prod_inv_distrib] at v
  exact ⟨(mul_inv_le_iff₀ (Finset.prod_pos fun j _ => zpow_pos (norm_pos_iff.2 (m j).1) _)).1 v,
    (inv_mul_le_iff₀' (norm_pos_iff.2 (z y fun j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩))).1 w⟩
end PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs1398
