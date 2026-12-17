module

public import Proofs.Measure.MeasureTendstoEventually5
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureTendstoEventuallyLe4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440 AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x aux_sym_8863 z : S.X} {y : ℕ → S.A.M.F} {T : S.AuxNs4330}

theorem dist_le_lem_51 (x x' z : S.X) : S.aux_sym_5482 x z - S.aux_sym_5482 x' z ≤ dist x x' * AuxNs1028.aux_sym_2804 z :=
  (S.aux_decl_135.dist_le_lem_236 aux_eq_lem_10881.1 x x' _).trans_eq (congrArg _ (S.aux_decl_135.dist_fld_11 _ z aux_eq_lem_10881.1))

theorem eq_of_nnreal_lem_366 (t : ℝ≥0) (x z : S.X) : S.aux_sym_5482 (t • x) z = t * S.aux_sym_5482 x z := S.aux_decl_135.aux_sym_1544 _ t x _ aux_eq_lem_10881.1

theorem tendsto_filter_lem_4 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.aux_le_lem_6335.mono fun i hi => ?_)
  field_simp
  ring

theorem aux_le_lem_4170 (h : S.aux_sym_7570 y) {ϱ : ℝ} (h_step_2350 : 0 < ϱ) (word : ∀ i, S.A.AuxNs457 (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.aux_sym_2464 T ∧ -(ϱ * S.aux_sym_92 T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.aux_le_lem_6335, AuxNs2793.aux_le_lem_4201 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.aux_sym_2464 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (aux_sym_7570.tendsto_nhds_le_lem_24 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ h_step_2350]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_nhds_lem_82.const_mul ϱ).neg (aux_sym_7570.tendsto_nhds_le_lem_24 h).1
    (quot.mono fun _ => And.right)⟩

theorem dist_le_of_nnreal_lem_40 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.aux_sym_2464 fun i => (y i).step (j i)) :
    dist aux_sym_8863 (ϱ • S.aux_decl_224 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.aux_sym_205 fun i => (y i).step (a i)) - val (S.aux_sym_205 fun i => (y i).step (a i + k i))) := by
  have bound := ((tendsto_filter_lem_4 hk).mul ((S.aux_sym_7520.tendsto_nhds_lem_153 fun i => (y i).step (a i)).sub
    (S.aux_sym_7520.tendsto_nhds_lem_153 fun i => (y i).step (a i + k i))).sqrt).add
    (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_of_nnreal_lem_9 hm tm.aux_lem_21023 ϱ) bound fun i => ?_
  rw [aux_sym_10370, aux_eq_lem_14391 (AuxNs2793.aux_sym_1852 S.A), ← eq_of_nnreal_lem_268, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_le_of_nnreal_lem_50 _ _ _ (AuxNs2793.aux_sym_1852 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end aux_sym_4249.AuxNs1028.AuxNs6111
