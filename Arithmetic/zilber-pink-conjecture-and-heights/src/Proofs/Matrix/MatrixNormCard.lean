import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Finset.FinsetCardSumLe27
import Proofs.MvPolynomial.MvpolyMatrixComplex62

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_4729.aux_sym_3388.aux_sym_2916
open aux_sym_6671 K aux_sym_4730.aux_sym_5800
theorem aux_sym_199 (cn : aux_sym_10665.auxDef_10560) {F : ℕ → ℕ} (g : AuxStruct114 F) (co : auxDef_10560 F) (sz : auxDef_3535 F) : auxDef_11439 (aux_sym_8270 F) := fun D R b s l => by
  obtain ⟨c, -⟩ := AuxNs1431.at co g s 0 1
  obtain ⟨z, -⟩ := AuxNs1431.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := aux_lem_3922 g s 1
  replace l := (aux_le_lem_3118 g R (i := 1) (j := 9) (k := 2)).trans (aux_le_lem_3286 g l)
  generalize F^[1] R = r at c z s1 l
  have : aux_sym_2733 (aux_sym_10768 s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := AuxNs3427.sum_lem_121 (f := fun (γ : D.aux_sym_5807 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.aux_sym_5807 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (aux_sym_5 (aux_sym_10768 s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (aux_sym_5 (aux_sym_10768 s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (aux_sym_9938 γ m)
  rw [← mul_assoc, ← mul_pow]
  refine AuxNs3427.card_prod_le_lem_11 p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖aux_sym_47 γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (aux_lem_31510 γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (aux_sym_9938 γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end aux_sym_4729.aux_sym_3388.aux_sym_2916
