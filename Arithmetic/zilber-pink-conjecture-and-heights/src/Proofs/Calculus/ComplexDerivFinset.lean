import Proofs.Calculus.ComplexDerivFilter8
import Proofs.Calculus.ComplexDerivFilterLe5
import Proofs.MvPolynomial.MvpolyPolyComplexLe12

set_option autoImplicit false
namespace aux_sym_4729.AuxNs475.AuxNs2454

theorem aux_sym_303 : auxDef_6868 := fun s ζ F R o b a n f d h z => by
  have u : aux_sym_6279 900 a ⊆ aux_sym_6279 1000 a := fun y m j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩
  have l : ((F^[2] R : ℕ) : ℝ) ≤ (F^[3] R : ℕ) := Nat.cast_le.2 (o.mono R (by decide))
  have d' : DifferentiableOn ℂ (fun y => (f y)⁻¹) (aux_sym_6279 1000 a) := d.differentiableOn.inv z
  have g := fun y m => (aux_sym_6938 s ζ F R o b a n f d h y m).trans l
  have g' := fun y m => (norm_prod_le_of_complex_lem_8 o b n h (σ := -1) rfl (by simpa only [zpow_neg_one] using d') y m).trans l
  simp only [zpow_neg_one] at g'
  choose α i j using aux_sym_4989 (d.differentiableOn.mono u) g (fun y m => z y (u m)) g'
  refine ⟨α, fun j => (i j).trans (Nat.cast_le.2 (o.le 3 R)), fun y m => ?_⟩
  have v := aux_sym_8482 (d.differentiableOn.mono u) g (fun k => (neg_le_abs _).trans (i k)) (fun k y m => (j k y m).1) m
  have w := aux_sym_8482 (d'.mono u) g' (fun k => (neg_neg (α k)).trans_le ((le_abs_self _).trans (i k))) (fun k y m => (j k y m).2) m
  simp only [neg_neg, norm_inv] at w
  simp only [zpow_neg, Finset.prod_inv_distrib] at v
  exact ⟨(mul_inv_le_iff₀ (Finset.prod_pos fun j _ => zpow_pos (norm_pos_iff.2 (m j).1) _)).1 v,
    (inv_mul_le_iff₀' (norm_pos_iff.2 (z y fun j => ⟨(m j).1, (m j).2.trans (by norm_num)⟩))).1 w⟩
end aux_sym_4729.AuxNs475.AuxNs2454
