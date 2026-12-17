module

public import Proofs.Measure.MeasureTendstoEventually24
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureTendstoEventuallyLe13

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440 AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x aux_sym_8863 z : S.X} {y : ℕ → S.A.M.F} {T : S.AuxNs4330}
theorem dist_le_lem_51 (x x' z : S.X) : S.aux_sym_5482 x z - S.aux_sym_5482 x' z ≤ dist x x' * AuxNs1028.aux_sym_2804 z :=
  S.aux_decl_135.dist_fld_11 _ z aux_eq_lem_10881.1 ▸ S.aux_decl_135.dist_le_lem_236 aux_eq_lem_10881.1 x x' (S.aux_decl_135.ν (P₀ R) z)

theorem eq_of_nnreal_lem_366 (t : ℝ≥0) (x z : S.X) : S.aux_sym_5482 (t • x) z = t * S.aux_sym_5482 x z :=
  S.aux_decl_135.aux_sym_1544 _ t x _ aux_eq_lem_10881.1

theorem tendsto_filter_lem_4 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [AuxNs2793.aux_le_lem_6335 S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem aux_le_lem_4170 (h : S.aux_sym_7570 y) {ϱ : ℝ} (h_step_2350 : 0 < ϱ) (word : ∀ i, S.A.AuxNs457 (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.aux_sym_2464 T ∧ -(ϱ * S.aux_sym_92 T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (AuxNs2793.aux_le_lem_6335 S).and (AuxNs2793.aux_le_lem_4201 R)
  have tm : S.aux_sym_2464 T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, aux_sym_5952⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ h_step_2350] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_nhds_lem_82.const_mul ϱ).neg h.tendsto_nhds_le_lem_24.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, aux_sym_5952⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem dist_le_of_nnreal_lem_40 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.aux_sym_2464 fun i => (y i).step (j i)) :
    dist aux_sym_8863 (ϱ • S.aux_decl_224 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.aux_sym_205 fun i => (y i).step (a i)) -
        val (S.aux_sym_205 fun i => (y i).step (a i + k i))) := by
  have aux_sym_6589 := ((S.aux_sym_7520.tendsto_nhds_lem_153 fun i => (y i).step (a i)).sub
    (S.aux_sym_7520.tendsto_nhds_lem_153 fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((tendsto_filter_lem_4 hk).mul aux_sym_6589).add (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (tendsto_nhds_of_nnreal_lem_9 hm tm.aux_lem_21023 ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [AuxNs2793.aux_le_lem_6335 S] with i hl
  have hb := dist_le_of_nnreal_lem_50 (a i) (k i) (y i) (AuxNs2793.aux_sym_1852 _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [aux_sym_10370, aux_sym_6440.aux_eq_lem_14391 (AuxNs2793.aux_sym_1852 _), aux_sym_6440.eq_of_nnreal_lem_268, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end aux_sym_4249.AuxNs1028.AuxNs6111
