module

public import Proofs.Measure.MeasureEventuallyFilterExists3
public import Proofs.Measure.MeasureCoprimeTendstoLe2
import Proofs.Measure.MeasureRingHomSubgroupEq
import Proofs.Measure.MeasureEventuallyNhdsLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {σ : Type} [Fintype σ]

theorem le_of_nnreal_lem_80 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toAuxStruct239.AuxNs3, τ.bound ≤ ε ∧
      ∀ x, aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) - ε * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set N := aux_sym_2804 (W.K Z (nnrealDef_68 o t))
  have hN : 0 ≤ N := dist_nonneg
  obtain ⟨v, aux_sym_6589, h_step_54789, h_step_3190⟩ := AuxNs2206.aux_le_lem_5259 N (5 * (N + ε / 2)) (half_pos hε)
  obtain ⟨τ, hm, aux_sym_2510, hg⟩ := AuxNs2206.aux_lem_25526 W h o ht (by positivity : 0 < ε / 4) aux_sym_6589
  have h_step_27897 := AuxNs2206.aux_le_lem_4344 (Nat.cast_nonneg τ.m) aux_sym_6589 hm
  refine ⟨τ, ?_, fun x => (hg x).trans' ?_⟩
  · rw [AuxStruct239.AuxNs3.bound, aux_sym_2510]
    nlinarith [mul_le_mul_of_nonneg_right h_step_27897 (by positivity : 0 ≤ 5 * (N + ε / 2))]
  · nlinarith [mul_le_mul_of_nonneg_right h_step_54789 (dist_nonneg : 0 ≤ aux_sym_2804 x)]

theorem le_of_nnreal_lem_118 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α))
    (x : W.X) : aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) ≤ W.D x := by
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, hb, hg⟩ := W.le_of_nnreal_lem_80 h o ht (ε := δ / (2 * (aux_sym_2804 x + 1))) (by positivity)
  have := W.fld_1070 τ x
  have : δ / (2 * (aux_sym_2804 x + 1)) * aux_sym_2804 x ≤ δ / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  nlinarith [hg x, mul_le_mul_of_nonneg_right hb hx]

end AuxNs2914
end aux_sym_4249.AuxNs1028
