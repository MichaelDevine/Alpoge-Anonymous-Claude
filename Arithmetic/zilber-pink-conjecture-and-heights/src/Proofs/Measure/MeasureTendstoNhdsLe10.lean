module

public import Proofs.Measure.MeasureCoprimeTendstoEq
import Proofs.Metric.DistEnnrealNnrealMem2
import Proofs.Metric.DistLogEnnreal
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_9762
variable {𝔏 : Type} [aux_sym_7861 𝔏] (v : aux_sym_9762 𝔏)

theorem dist_le_lem_342 {y y' : aux_sym_6440 𝔏} (hy : (Set.range y.step).Finite)
    (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.aux_sym_2528 (y.step a)) (v.T.aux_sym_3054 (g * q) (v.aux_sym_2528 (y'.step (a - g))))).toReal ≤
      dist (v.fld_2693 (q • y)) (v.fld_2693 (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have key := DistEnnrealNs.dist_le_lem_342 v (aux_sym_6440.of_nnreal_lem_266 hy q) (aux_sym_6440.of_nnreal_lem_266 hy' q)
    (q * a) (φ := g * q) (mul_nonneg hg q.2)
  rwa [aux_sym_6440.aux_sym_10291 hq, aux_sym_6440.aux_sym_10291 hq, mul_div_cancel_left₀ _ hq',
    show (q : ℝ) * a - g * q = q * (a - g) by ring, mul_div_cancel_left₀ _ hq'] at key

end aux_sym_4249.aux_sym_9762

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

private theorem log_sum_le_lem_49 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) :
    ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ aux_decl_429 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have aux_sym_6589 : ∀ ℓ ∈ aux_decl_429 m, (0 : ℝ) < m.factorization ℓ := fun ℓ h => AuxNs472.aux_lt_lem_1339 ⟨ℓ, h⟩
  have hl : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
  have hsum : ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * m.factorization ℓ = Real.log m := by
    have h1 := AuxNs472.sum_eq_lem_265 hm
    rw [Finset.sum_coe_sort (aux_decl_429 m) (fun ℓ => AuxNs472.aux_sym_631 m ℓ * m.factorization ℓ)] at h1
    simp only [AuxNs472.aux_sym_631, div_mul_eq_mul_div, ← Finset.sum_div] at h1
    exact (div_eq_one_iff_eq hL.ne').1 h1
  calc ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ * d ℓ
      = ∑ ℓ ∈ aux_decl_429 m, √(Real.log ℓ * m.factorization ℓ) *
          (√(Real.log ℓ / m.factorization ℓ) * d ℓ) := by
        refine Finset.sum_congr rfl fun ℓ h => ?_
        have e : Real.log ℓ * m.factorization ℓ * (Real.log ℓ / m.factorization ℓ) =
            Real.log ℓ * Real.log ℓ := by field_simp [(aux_sym_6589 ℓ h).ne']
        rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hl ℓ) (aux_sym_6589 ℓ h).le), e,
          Real.sqrt_mul_self (hl ℓ)]
    _ ≤ √(∑ ℓ ∈ aux_decl_429 m, √(Real.log ℓ * m.factorization ℓ) ^ 2) *
          √(∑ ℓ ∈ aux_decl_429 m, (√(Real.log ℓ / m.factorization ℓ) * d ℓ) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(Real.log m) * √(∑ ℓ ∈ aux_decl_429 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) := by
        rw [← hsum]
        congr 2 <;> refine Finset.sum_congr rfl fun ℓ h => ?_
        · exact Real.sq_sqrt (mul_nonneg (hl ℓ) (aux_sym_6589 ℓ h).le)
        · rw [mul_pow, Real.sq_sqrt (div_nonneg (hl ℓ) (aux_sym_6589 ℓ h).le)]
    _ = _ := by
        rw [Real.sqrt_div' _ hL.le, mul_div_assoc', eq_div_iff (Real.sqrt_pos.2 hL).ne',
          mul_right_comm, Real.mul_self_sqrt hL.le]

private theorem dist_log_le_lem_38 (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logSumDef_29 m φ (w.aux_sym_2728.step a) (w'.aux_sym_2728.step (a - φ)) ≤ ∑ ℓ ∈ aux_decl_429 m, Real.log ℓ *
      dist ((S.A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w))
        ((S.A.pl ℓ).aux_sym_344 ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ h => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have aux_sym_6589 : (m.factorization ℓ : ℝ≥0) ≠ 0 := by
    exact_mod_cast (AuxNs472.aux_lt_lem_1339 ⟨ℓ, h⟩).ne'
  have hc : (Set.range w.aux_sym_2728.step).Finite := aux_sym_6440.aux_lem_3373 hw _
  have hc' : (Set.range w'.aux_sym_2728.step).Finite := aux_sym_6440.aux_lem_3373 hw' _
  have key := (S.A.pl ℓ).dist_le_lem_342 hc hc' aux_sym_6589 a hφ
  rw [S.A.fld_2772, S.A.fld_2772, aux_sym_9762.aux_sym_344, aux_sym_9762.aux_sym_344, aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_6440.eq_of_nnreal_lem_268]
  simpa only [NNReal.coe_natCast] using key

private theorem aux_sym_96.aux_le_lem_1644 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.aux_decl_135.ν (.fin u) x = S.aux_decl_135.ν (.fin u) x') (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1)
    (b : ℝ) : S.aux_sym_272 u g (fun i => (y i).aux_sym_2728.step (b * S.lam i))
      (fun i => (y' i).aux_sym_2728.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  have fl := S.aux_lem_26901 hu
  obtain ⟨hb, hx⟩ := fl.fld_893 x y h
  obtain ⟨hb', hx'⟩ := fl.fld_893 x' y' h'
  have hw := fl.aux_sym_9312 _ _ hb hb'
  rw [← hx, ← hx', show (S.aux_sym_195 (.fin u)).ν x = (S.aux_sym_195 (.fin u)).ν x' from e, dist_self,
    zero_pow two_ne_zero] at hw
  set W := S.distLogSumDef u (fun j ℓ => (S.A.pl ℓ).aux_sym_344 (((u j).factorization ℓ : ℝ≥0) • y j))
    (fun j ℓ => (S.A.pl ℓ).aux_sym_344 (((u j).factorization ℓ : ℝ≥0) • y' j)) with hW
  obtain ⟨C, hC⟩ := hu.2.1
  have hlim := hw.sqrt.const_mul (max C 0)
  rw [Real.sqrt_zero, mul_zero] at hlim
  refine le_of_tendsto_of_tendsto (S.tendsto_nhds_lem_212 hu hg _ _) hlim ?_
  filter_upwards [hu.1, hC, AuxNs2793.aux_le_lem_4201 R, AuxNs2793.aux_le_lem_6335 S]
    with i h2 h_step_38903 aux_sym_5952 hl
  have h2 : 2 ≤ u i := h2
  have hL : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast h2)
  have aux_sym_6910 : (0 : ℝ) < S.lam i := by linarith
  have h_step_15425 : Real.log (u i) ≤ max C 0 * R.J i := by
    have h_step_12282 : (u i : ℝ) ≤ Real.exp (C * R.J i) := by simpa [aux_sym_360.u, aux_sym_2745] using h_step_38903
    refine ((Real.log_le_iff_le_exp (by positivity)).2 h_step_12282).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  set d : Nat.Primes → ℝ := fun ℓ => dist ((S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y i))
    ((S.A.pl ℓ).aux_sym_344 (((u i).factorization ℓ : ℝ≥0) • y' i))
  have key := (dist_log_le_lem_38 (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i)
    (φ := g * S.lam i)
    (mul_nonneg hg (Nat.cast_nonneg _))).trans (log_sum_le_lem_49 h2 d)
  have hX : √((∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i)) =
      S.lam i * √(W i) := by
    have e2 : (∑ ℓ ∈ aux_decl_429 (u i), Real.log ℓ / (u i).factorization ℓ * d ℓ ^ 2) / Real.log (u i) =
        (S.lam i : ℝ) ^ 2 * W i := by
      rw [hW, AuxStruct10.distLogSumDef]
      field_simp
      rfl
    rw [e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq aux_sym_6910.le]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ Real.log (u i) * (S.lam i * √(W i)) := hX ▸ key
    _ ≤ max C 0 * R.J i * (S.lam i * √(W i)) := by gcongr
    _ = _ := by ring

private theorem aux_sym_96.tendsto_filter_lem_4 (h : S.aux_sym_96 y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).aux_sym_181) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have hlim := tendsto_const_nhds (x := b) |>.add h.1.mean.tendsto_div_nhds_zero
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [AuxNs2793.aux_le_lem_6335 S] with i hl
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem aux_le_lem_7837 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.aux_decl_135.ν (.fin u) x = S.aux_decl_135.ν (.fin u) x') (h : S.aux_sym_205 T ≤ (S.aux_sym_240 x).step β)
    (h' : (S.aux_sym_240 x').step (β - g) ≤ S.aux_sym_205 T') : S.aux_sym_272 u g T T' ≤ 0 := by
  have hR := S.aux_lem_28598 x
  have hR' := S.aux_lem_28598 x'
  have aux_sym_7392 : ∀ {V V' : S.AuxNs4330}, S.aux_sym_205 V ≤ S.aux_sym_205 V' → S.aux_sym_272 u g V V' ≤ 0 := fun hV =>
    (aux_sym_4947 hu hg _ _).trans (by rw [aux_sym_7315 hV, mul_zero])
  have key : ∀ b < β, S.aux_sym_272 u g T T' ≤
      (aux_sym_360.fin u).depth R * g * (val ((S.aux_sym_240 x').step (b - g)) - val ((S.aux_sym_240 x').step (β - g))) := by
    intro b hb
    have eY' : (fun i => (S.rep x' i).aux_sym_2728.step (b * S.lam i - g * S.lam i)) =
        fun i => (S.rep x' i).step ((b - g) * S.lam i - -(S.rep x' i).aux_sym_181) := by
      funext i; simp [aux_sym_6440.aux_sym_2728, sub_mul]
    have hY : S.aux_sym_205 T ≤ S.aux_sym_205 fun i => (S.rep x i).aux_sym_2728.step (b * S.lam i) := by
      exact h.trans (hR.le_of_tendsto_nhds_lem_20 (hR.tendsto_filter_lem_4 b) hb)
    have hY' : S.aux_sym_205 (fun i => (S.rep x' i).aux_sym_2728.step (b * S.lam i - g * S.lam i)) ≤
        S.aux_sym_205 (S.aux_sym_249 ((S.aux_sym_240 x').step (b - g))) := by
      rw [eY', aux_eq_lem_12112]; exact hR'.aux_le_lem_2649 (hR'.tendsto_filter_lem_4 (b - g)) le_rfl
    have hE : (S.aux_sym_240 x').step (β - g) ≤ (S.aux_sym_240 x').step (b - g) := (S.aux_sym_240 x').anti (by linarith)
    have h12 : S.aux_sym_272 u g (S.aux_sym_249 ((S.aux_sym_240 x').step (b - g))) (S.aux_sym_249 ((S.aux_sym_240 x').step (β - g))) ≤
        (aux_sym_360.fin u).depth R * g *
          (val ((S.aux_sym_240 x').step (b - g)) - val ((S.aux_sym_240 x').step (β - g))) := by
      refine (aux_sym_4947 hu hg _ _).trans_eq ?_
      rw [aux_eq_lem_12112, aux_eq_lem_12112, rel, inf_eq_right.2 hE]
    have h_step_44630 : S.aux_sym_272 u g (S.aux_sym_249 ((S.aux_sym_240 x').step (β - g))) T' ≤ 0 := aux_sym_7392 (by rwa [aux_eq_lem_12112])
    linarith [aux_le_lem_8359 hu hg T (fun i => (S.rep x i).aux_sym_2728.step (b * S.lam i)) T', aux_sym_7392 hY,
      aux_le_lem_8359 hu hg (fun i => (S.rep x i).aux_sym_2728.step (b * S.lam i))
        (fun i => (S.rep x' i).aux_sym_2728.step (b * S.lam i - g * S.lam i)) T',
      aux_sym_96.aux_le_lem_1644 hu hg e hR hR' b, aux_sym_7392 hY',
      aux_le_lem_8359 hu hg (fun i => (S.rep x' i).aux_sym_2728.step (b * S.lam i - g * S.lam i))
        (S.aux_sym_249 ((S.aux_sym_240 x').step (b - g))) T',
      aux_le_lem_8359 hu hg (S.aux_sym_249 ((S.aux_sym_240 x').step (b - g))) (S.aux_sym_249 ((S.aux_sym_240 x').step (β - g))) T']
  have hsub : Tendsto (fun b => b - g) (𝓝[<] β) (𝓝[<] (β - g)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right g).tendsto β).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b hb => sub_lt_sub_right hb g)
  have ht := (((aux_sym_6440.tendsto_nhds_lem_297 (S.aux_sym_240 x') (β - g)).comp hsub).sub_const
    (val ((S.aux_sym_240 x').step (β - g)))).const_mul ((aux_sym_360.fin u).depth R * g)
  rw [sub_self, mul_zero] at ht
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

end AuxStruct10
end aux_sym_4249.AuxNs1028
