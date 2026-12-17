module

public import Proofs.Measure.MeasureEventuallyFilterExists
public import Proofs.Measure.MeasureCoprimeTendstoLe
import Proofs.Measure.MeasureZmodCoprimeEq
import Proofs.Measure.MeasureTendstoEventuallyLe7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

namespace AuxNs2914
variable {R : AuxNs6363} {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {σ : Type} [Fintype σ]

theorem le_of_nnreal_lem_80 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toAuxStruct239.AuxNs3, τ.bound ≤ ε ∧
      ∀ x, aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) - ε * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set M := aux_sym_2804 (W.K Z (nnrealDef_68 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, aux_sym_6589, hv₁, hv₂⟩ := AuxNs2206.aux_le_lem_5259 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, aux_sym_2510, aux_sym_5421⟩ := AuxNs2206.aux_lem_25526 W h o ht (e := ε / 4) (by positivity) aux_sym_6589
  refine ⟨τ, ?_, fun x => le_trans ?_ (aux_sym_5421 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [AuxStruct239.AuxNs3.bound, aux_sym_2510]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact AuxNs2206.aux_le_lem_4344 τ.m.cast_nonneg aux_sym_6589 count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem le_of_nnreal_lem_118 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α))
    (x : W.X) : aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) ≤ W.D x := by
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, aux_sym_5421⟩ := W.le_of_nnreal_lem_80 h o ht (ε := δ / (2 * aux_sym_2804 x + 1)) (by positivity)
  have small : δ / (2 * aux_sym_2804 x + 1) * (2 * aux_sym_2804 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.fld_1070 τ x, aux_sym_5421 x, mul_le_mul_of_nonneg_right bound hx]

end AuxNs2914
end aux_sym_4249.AuxNs1028
