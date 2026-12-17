module
public import Proofs.Measure.MeasureTendstoEventually25
import Proofs.Matrix.MatrixAlgHomZmodLe4
import Proofs.Topology.TendstoEventuallyNhds20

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
  have pos : ∀ᶠ p in R.filterComapDef, (0 : ℝ) < S.lam p.1 :=
    ((AuxNs2793.aux_sym_9372 S).comp R.tendsto_filter_lem_3).eventually_gt_atTop 0
  have aux_sym_9502 := hz.tendsto_nhds_lem_254
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((aux_sym_9502.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (aux_sym_9502.mul hδ))
    have key : ∀ᶠ p in R.filterComapDef, (k : ℝ) * (aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ aux_sym_10020.aux_sym_6129 (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, aux_sym_3679, c2] with p hp hn hc
      have aux_sym_10973 := aux_sym_10020.dist_le_lem_5 (w p) (h p) (u p)
      rw [aux_sym_10020.aux_sym_876 (w p), aux_sym_10020.aux_sym_876 (w p), dist_comm] at aux_sym_10973
      have h_step_14157 := mul_le_mul_of_nonneg_left hn (aux_sym_10020.aux_sym_6881 (w p))
      have e : (k : ℝ) * (aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          aux_sym_10020.aux_sym_2804 (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - aux_sym_10020.aux_sym_2804 (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.tendsto_nhds_lem_260 hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_nhds_lem_268 hz) high ?_
    filter_upwards [pos, aux_sym_3679, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [aux_sym_10020.dist_lem, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_1725, inv, le_div_iff₀ hk']
      have h0 := aux_sym_10020.aux_sym_6881 (h p)
      have hsq : aux_sym_10020.aux_sym_2804 (h p) ^ 2 ≤ (k * aux_sym_10020.aux_sym_2804 (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * aux_sym_10020.aux_sym_2804 (h p)) ^ 2 * k = aux_sym_10020.aux_sym_2804 (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * aux_sym_10020.aux_sym_6129 (h p) (w p) * k = aux_sym_10020.aux_sym_6129 (h p) (w p) := by field_simp
      have : aux_sym_10020.aux_sym_2804 (h p) ^ 2 / k ≤ k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have aux_sym_9805 := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right aux_sym_9805 hp.le

theorem aux_lem_12 (hk : 0 < k) (hx : S.aux_sym_22 x u) (hz : S.aux_sym_22 z w) (aux_sym_3679 : ∀ᶠ p in R.filterComapDef, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.filterComapDef (𝓝 (k * aux_sym_4070)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 m))
    (norm : ∀ᶠ p in R.filterComapDef, aux_sym_10020.aux_sym_2804 (h p) ≤ k * aux_sym_10020.aux_sym_2804 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.filterComapDef,
      k * aux_sym_10020.aux_sym_2804 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ aux_sym_10020.aux_sym_6129 (h p) (w p)) :
    k * aux_sym_2804 z ^ 2 - m - k * aux_sym_4070 * aux_sym_2804 z ≤ aux_sym_6129 x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ aux_sym_4070 + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (dist_nnreal_le_of_tendsto_lem hk hx hz aux_sym_3679 hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => aux_sym_4070 + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (aux_sym_4070 + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => aux_sym_4070 + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (dist_nnreal_le_of_tendsto_lem hk hx hz aux_sym_3679 hδ hμ norm (c2 ε hε)).2)

theorem tendsto_nhds_lem_223 (S : AuxStruct10 R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => aux_sym_127 R.n (S.aux_sym_4428 p.1) a / (S.lam p.1 : ℝ) ^ 2) R.filterComapDef (𝓝 (aux_sym_127 R.n S.κ a)) := by
  have lim := S.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [aux_sym_127, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end aux_sym_4249.AuxNs1028.AuxNs2799
