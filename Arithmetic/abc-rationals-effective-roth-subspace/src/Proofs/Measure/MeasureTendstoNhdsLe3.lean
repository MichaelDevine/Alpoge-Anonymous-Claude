module

public import Proofs.Measure.MeasurePrimeCoprimeEq
import Proofs.Metric.DistEnnrealNnrealMem
import Proofs.Metric.PrimeDistLog
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureIntegrableIntegralDefs

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_lem_342 {y y' : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.aux_sym_2528 (y.step a)) (v.T.aux_sym_3054 (g * q) (v.aux_sym_2528 (y'.step (a - g))))).toReal ≤
      dist (v.fld_2693 (q • y)) (v.fld_2693 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := DistEnnrealNs.dist_le_lem_342 v (aux_sym_6440.of_nnreal_lem_266 hy q) (aux_sym_6440.of_nnreal_lem_266 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [aux_sym_6440.aux_sym_10291 hq, aux_sym_6440.aux_sym_10291 hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key

end aux_sym_4249.aux_sym_9762

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

private theorem log_sum_le_lem_49 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ aux_decl_429 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : aux_decl_429 m, AuxNs472.aux_sym_631 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : aux_decl_429 m, AuxNs472.aux_sym_631 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : aux_decl_429 m, AuxNs472.aux_sym_631 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (AuxNs472.aux_lt_lem_289 ℓ) (AuxNs472.aux_lt_lem_1339 ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (AuxNs472.aux_lt_lem_289 ℓ) (AuxNs472.aux_lt_lem_1339 ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(AuxNs472.aux_lt_lem_1339 ℓ).ne']
  rw [AuxNs472.sum_eq_lem_265 hm, one_mul, Finset.sum_coe_sort (aux_decl_429 m) fun ℓ => AuxNs472.aux_sym_631 m ℓ * d ℓ,
    Finset.sum_coe_sort (aux_decl_429 m) fun ℓ => AuxNs472.aux_sym_631 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [AuxNs472.aux_sym_631, div_mul_eq_mul_div]
  · rw [AuxNs472.aux_sym_631]
    ring

private theorem dist_log_le_lem_38 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logSumDef_29 m φ (w.aux_sym_2728.step a) (w'.aux_sym_2728.step (a - φ)) ≤ ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ *
      dist ((S.A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (AuxNs472.aux_lt_lem_1339 ⟨ℓ, hℓ⟩).ne'
  rw [aux_sym_9762.aux_sym_344, aux_sym_9762.aux_sym_344, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268, S.A.fld_2772, S.A.fld_2772]
  exact (S.A.pl ℓ).dist_le_lem_342 (aux_sym_6440.aux_lem_3373 hw _) (aux_sym_6440.aux_lem_3373 hw' _) hq a hφ

private theorem aux_sym_96.aux_le_lem_1644 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.aux_decl_135.ν (.fin u) x = S.aux_decl_135.ν (.fin u) x') (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1) (b : ℝ) :
    S.aux_sym_272 u g (fun i => (y i).aux_sym_2728.step (b * S.lam i)) (fun i => (y' i).aux_sym_2728.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨aux_sym_2926, pt⟩ := (S.aux_lem_26901 hu).fld_893 x y h
  obtain ⟨aux_sym_6964, aux_sym_2431⟩ := (S.aux_lem_26901 hu).fld_893 x' y' h'
  have small := (S.aux_lem_26901 hu).aux_sym_9312 _ _ aux_sym_2926 aux_sym_6964
  rw [← pt, ← aux_sym_2431, show (S.aux_sym_195 (.fin u)).ν x = (S.aux_sym_195 (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.tendsto_filter_lem_8.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendsto_nhds_lem_212 hu hg _ _) lim ?_
  filter_upwards [hu.1, AuxNs2793.aux_le_lem_6335 S, AuxNs2793.aux_le_lem_4201 R] with i hm hl aux_sym_5952
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (dist_log_le_lem_38 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (log_sum_le_lem_49 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [distLogSumDef, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl

private theorem aux_sym_96.tendsto_filter_lem_4 (h : S.aux_sym_96 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).aux_sym_181) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((AuxNs2793.aux_le_lem_6335 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring

theorem aux_le_lem_7837 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.aux_decl_135.ν (.fin u) x = S.aux_decl_135.ν (.fin u) x') (h : S.aux_sym_205 T ≤ (S.aux_sym_240 x).step β)
    (h' : (S.aux_sym_240 x').step (β - g) ≤ S.aux_sym_205 T') : S.aux_sym_272 u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.aux_sym_272 u g T T' ≤
      (aux_sym_360.fin u).depth R * g * (val ((S.aux_sym_240 x').step b) - val ((S.aux_sym_240 x').step (β - g))) := fun b hb => by
    have rep := S.aux_lem_28598 x
    have aux_sym_2317 := S.aux_lem_28598 x'
    have mid := rep.aux_le_lem_1644 hu hg e aux_sym_2317 (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.AuxNs4330 := fun i => (S.rep x i).aux_sym_2728.step ((b + g) * S.lam i)
    set U' : S.AuxNs4330 := fun i => (S.rep x' i).aux_sym_2728.step (b * S.lam i)
    have low : S.aux_sym_205 T ≤ S.aux_sym_205 U := h.trans (rep.le_of_tendsto_nhds_lem_20 (rep.tendsto_filter_lem_4 (b + g)) (by linarith))
    have high : S.aux_sym_205 U' ≤ (S.aux_sym_240 x').step b := aux_sym_2317.aux_le_lem_2649 (aux_sym_2317.tendsto_filter_lem_4 b) le_rfl
    have first := aux_sym_4947 hu hg T U
    rw [aux_sym_7315 low, mul_zero] at first
    have tail : rel (S.aux_sym_205 U') (S.aux_sym_205 T') ≤ val ((S.aux_sym_240 x').step b) - val ((S.aux_sym_240 x').step (β - g)) := by
      refine ((aux_le_lem_5168 high _).trans (aux_le_lem_9646 _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.aux_sym_240 x').anti hb.le)]
    have last := (aux_sym_4947 hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.tendsto_filter_lem_8.2 hg))
    linarith [aux_le_lem_8359 hu hg T U T', aux_le_lem_8359 hu hg U U' T']
  have lim := ((aux_sym_6440.tendsto_nhds_lem_297 (S.aux_sym_240 x') (β - g)).sub_const (val ((S.aux_sym_240 x').step (β - g)))).const_mul
    ((aux_sym_360.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)

end AuxStruct10
end aux_sym_4249.AuxNs1028
