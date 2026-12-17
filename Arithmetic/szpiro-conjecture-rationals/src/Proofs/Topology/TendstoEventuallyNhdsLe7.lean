module

public import Proofs.Measure.MeasureTendstoEventually8
import Proofs.Matrix.MatrixAlgHomZmodLe
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs2799
variable {R : AuxNs6363} {S : AuxStruct10 R} {k : ℕ} {x z : S.X} {u h w : S.aux_sym_122} {δ μ : ℕ × Nat.Primes → ℝ} {aux_sym_4070 m : ℝ}

private theorem dist_nnreal_le_of_tendsto_lem (hk : 0 < k) (hx : S.aux_sym_22 x u) (hz : S.aux_sym_22 z w)
    (aux_sym_3679 : ∀ᶠ p in R.filterComapDef, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterComapDef (𝓝 (k * aux_sym_4070)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 m))
    (norm : ∀ᶠ p in R.filterComapDef, aux_sym_10020.aux_sym_2804 (h p) ≤ k * aux_sym_10020.aux_sym_2804 (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.filterComapDef, k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ aux_sym_10020.aux_sym_6129 (h p) (w p)) :
    k * aux_sym_2804 z ^ 2 - (m + ε) - k * aux_sym_4070 * aux_sym_2804 z ≤ aux_sym_6129 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ aux_sym_4070 + √(2 * (m + ε) / k) := by
  have aux_sym_805 : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 ∧
      k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * aux_sym_10020.aux_sym_2804 (w p) ≤ aux_sym_10020.aux_sym_6129 (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [aux_sym_3679, norm, c2, R.tendsto_filter_lem_3.eventually (AuxNs2793.aux_le_lem_6335 S)] with p aux_sym_3679 norm c2 one
    exact ⟨by linarith, dist_nnreal_le_lem_3 hk norm rfl (by rwa [← sub_sub]) aux_sym_3679⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_nhds_lem_254.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_nhds_lem_254)) (hx.tendsto_nhds_lem_260 hz) (aux_sym_805.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_nhds_lem_268 hz) bound (aux_sym_805.mono fun p ⟨pos, _, aux_sym_10411⟩ => ?_)
    refine (div_le_div_of_nonneg_right aux_sym_10411 pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem aux_lem_12 (hk : 0 < k) (hx : S.aux_sym_22 x u) (hz : S.aux_sym_22 z w) (aux_sym_3679 : ∀ᶠ p in R.filterComapDef, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterComapDef (𝓝 (k * aux_sym_4070)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 m))
    (norm : ∀ᶠ p in R.filterComapDef, aux_sym_10020.aux_sym_2804 (h p) ≤ k * aux_sym_10020.aux_sym_2804 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterComapDef,
      k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ aux_sym_10020.aux_sym_6129 (h p) (w p)) :
    k * aux_sym_2804 z ^ 2 - m - k * aux_sym_4070 * aux_sym_2804 z ≤ aux_sym_6129 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ aux_sym_4070 + √(2 * m / k) := by
  have all := fun ε hε => dist_nnreal_le_of_tendsto_lem hk hx hz aux_sym_3679 hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => aux_sym_4070 + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (aux_sym_4070 + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => aux_sym_4070 + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_nhds_lem_223 (S : AuxStruct10 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => aux_sym_127 R.n (S.aux_sym_4428 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 (aux_sym_127 R.n S.κ a)) := by
  simp only [aux_sym_127, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).const_mul _

end aux_sym_4249.AuxNs1028.AuxNs2799
