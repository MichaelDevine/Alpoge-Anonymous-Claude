module

public import Proofs.Measure.MeasureMatrixDetDefs
public import Proofs.Matrix.MatrixNormLogDefs
import Proofs.Topology.TendstoEventuallyNhdsLt

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} {S : AuxStruct10 R}

def aux_decl_114 (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem aux_injective_lem_356 (k : ℕ) : Function.Injective (aux_decl_114 k) := fun v w h => by
  simp only [aux_decl_114] at h
  exact Fin.ext (by omega)

def den : aux_sym_360 → auxDef_283
  | .fin _ => 1
  | .inf u => aux_sym_2745 u
theorem aux_lem_11449 (𝔭 : aux_sym_360) (X Y : auxDef_6683) : 𝔭.aux_sym_198 X Y = den 𝔭 • X + 𝔭.aux_sym_199 • Y := by
  cases 𝔭 <;> simp [aux_sym_360.aux_sym_198, den, aux_sym_360.aux_sym_199]
theorem aux_lem_7197 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) : R.AuxNs408 𝔭.aux_sym_199 ∧ R.AuxNs408 (den 𝔭) := by
  cases 𝔭
  exacts [⟨h.2.1, AuxNs6363.aux_lem_2524 1⟩, ⟨AuxNs6363.aux_lem_2524 1, h.2.1⟩]
theorem eventually_filter_ne_zero_lem {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.aux_sym_199 i) (den 𝔭 i) ∧ ∀ v, 𝔭.aux_sym_199 i ≠ aux_decl_114 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v => ?_⟩
    change 2 ≤ u i at hi
    change (u i : ℤ) ≠ -((v : ℕ) : ℤ) * 1
    omega
  | inf u =>
    change 2 ≤ u i at hi
    refine ⟨by change (u i : ℤ) ≠ 0; omega, isCoprime_one_left, fun v => ?_⟩
    change (1 : ℤ) ≠ -((v : ℕ) : ℤ) * (u i : ℤ)
    nlinarith [mul_nonneg (Int.natCast_nonneg v) (Int.natCast_nonneg (u i))]

theorem tendsto_nhds_lem_22 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) ∧ 0 ≤ 𝔭.depth R :=
  h.2.1.tendsto_filter_lem_8

theorem le_of_tendsto_eventually_lem_11 {x c : S.X} {y z : ℕ → S.A.M.F} (hy : S.aux_sym_96 y x.1) (hz : S.aux_sym_96 z c.1) {L G e : ℕ → ℝ} {l g : ℝ}
    (hL : Tendsto (fun i => L i / R.J i) (R.U : Filter ℕ) (𝓝 l))
    (hG : Tendsto (fun i => G i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 g))
    (he : Tendsto (fun i => e i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0)) (k : ℝ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), L i * aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728 ^ 2 -
      k * (L i * aux_sym_10020.aux_sym_2804 (z i).aux_sym_2728 * aux_sym_10020.aux_sym_2804 (y i).aux_sym_2728) + S.d.D (y i) - (k + 1) * S.d.D (z i) - (k + 1) * e i ≤
        G i) :
    l * aux_sym_2804 x ^ 2 - k * (l * aux_sym_2804 c * aux_sym_2804 x) + S.ht y - (k + 1) * S.ht z ≤ g := by
  have ny := (AuxStruct10.aux_sym_96.tendsto_nhds_lem_254 hy).2.1
  have nz := (AuxStruct10.aux_sym_96.tendsto_nhds_lem_254 hz).2.1
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add
    (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1).sub ((AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  refine le_of_eq_of_le ?_ (div_le_div_of_nonneg_right hi (by positivity))
  ring

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.AuxNs4071 Z α γ w (k + 1) (aux_decl_114 k) a)

abbrev aux_sym_4391 (S : AuxStruct10 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

theorem aux_lem_470 (i : ℕ) : AuxNs448 S.d (F.E i) (aux_sym_4391 S a i) (S.d.D (F.aux_sym_9820 i)) (aux_sym_10020.aux_sym_2804 (F.aux_sym_9820 i).aux_sym_2728) where
  aux_sym_9587 v := by rw [F.aux_sym_9587, aux_decl_114, neg_neg]
  range := F.range i
  height v := by rw [F.z]; exact S.d.aux_eq_lem_5493 _ (F.rep.1.fin i)
  norm v := by
    have aux_sym_2728 : (F.g v i • F.aux_sym_9820 i).aux_sym_2728 = F.g v i • (F.aux_sym_9820 i).aux_sym_2728 := by
      rw [AuxStruct53.aux_eq_lem_22, aux_sym_6440.aux_sym_2728, AuxStruct53.aux_eq_lem_14757]; rfl
    rw [F.z, aux_sym_2728, aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804, ← dist_smul (F.g v i) (F.aux_sym_9820 i).aux_sym_2728 0, AuxStruct53.aux_eq_lem_22 _ _ 0,
      AuxStruct53.aux_sym_4690]

theorem aux_eq_lem_677 (i : ℕ) : (F.E i).z 0 = F.aux_sym_9820 i := by
  rw [F.z, F.aux_sym_5029 0 rfl, Pi.one_apply, one_smul]

theorem tendsto_nhds_lem_63 : Tendsto (fun i => logDef_7 S.c₀ (k + 1) (aux_sym_4391 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.aux_sym_7207]
  exact tendsto_nhds_of_eventually_lem_5 _ _ _ (aux_le_lem_28 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem le_of_eventually_filter_lem_13 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (u i, 1))) :
    (aux_sym_360.fin u).depth R * aux_sym_2804 x ^ 2 - k * ((aux_sym_360.fin u).depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ (aux_sym_360.fin u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.fin u)).ν (S.aux_decl_133 a (S.K Z w))) := by
  have zero : (aux_sym_360.fin 1).depth R = 0 := by
    simpa [aux_sym_360.depth, aux_sym_360.u, AuxNs6363.aux_decl_53] using AuxNs6363.aux_eq_lem_283 (R := R) (tendsto_const_nhds (x := (0 : ℝ)))
  have aux_sym_5421 := S.aux_sym_1886 u 1 u 1 x (S.aux_decl_133 a (S.K Z w)) (by simp) hu zero (AuxNs6363.aux_lem_2524 1) (by simp)
  rw [Nat.cast_one, one_smul] at aux_sym_5421
  rw [← aux_sym_5421]
  refine le_of_tendsto_eventually_lem_11 hy F.rep (tendsto_nhds_lem_22 hu).1 (S.tendsto_nhds_lem_163 hu.2.1 hy F.rep) (tendsto_nhds_lem_63 F) k ?_
  filter_upwards [e, hu.1] with i e hi
  rw [e]
  simpa only [aux_eq_lem_677, aux_sym_360.u] using (aux_lem_470 F i).fin S.hA.fld_2180 hi

theorem aux_lem_26460 {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (1, u i)) ∧ aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) :
    (aux_sym_360.inf u).depth R * aux_sym_2804 x ^ 2 - k * ((aux_sym_360.inf u).depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ (aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.inf u)).ν (S.aux_decl_133 a (S.K Z w))) := by
  have log : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (u i) :=
    hu.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)
  have ranges : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) ((k + 1) * aux_sym_4391 S a i) ∧ aux_sym_10033.AuxNs2652 (F.aux_sym_9820 i) (aux_sym_4391 S a i) ∧
      (((k + 1) * aux_sym_4391 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧
      (aux_sym_4391 S a i : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i ∧ 1 ≤ |(u i : ℚ)| := by
    filter_upwards [e, hu.1, aux_le_lem_28 S (2 * a)] with i e hi hr
    have aux_sym_7269 : (((k + 1) * aux_sym_4391 S a i : ℕ) : ℝ) ≤ (k + 1) * ((2 * a : ℝ≥0) + 1) * S.lam i := by
      rw [Nat.cast_mul, Nat.cast_succ, mul_assoc]
      gcongr
    refine ⟨?_, ?_, aux_sym_7269, le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ k.succ_pos) aux_sym_7269, ?_⟩
    · simpa [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, aux_sym_4391] using e.2
    · simpa only [aux_eq_lem_677, F.range] using (F.E i).int 0
    · rw [Nat.abs_cast]
      exact_mod_cast Nat.le_of_succ_le hi
  have one : Tendsto (fun i => Real.log |((u i : ℚ) : ℝ)| / Real.log (u i)) (R.U : Filter ℕ) (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (log.mono fun i hi => by simp [hi.ne'])
  have lim := (tendsto_nhds_lem_22 hu).1.mul
    ((S.aux_lem_29949 hu).aux_sym_8246 x (S.aux_decl_133 a (S.K Z w)) y F.aux_sym_9820 _ _ _ (fun i => u i) 1 hy F.rep ranges one)
  rw [one_smul] at lim
  refine le_of_tendsto_eventually_lem_11 hy F.rep (tendsto_nhds_lem_22 hu).1
    (G := fun i => S.d.aux_sym_8246 (y i) (F.aux_sym_9820 i) ((k + 1) * aux_sym_4391 S a i) (aux_sym_4391 S a i) (u i)) (lim.congr' ?_)
    (tendsto_nhds_lem_63 F) k ?_
  · filter_upwards [log] with i hi
    simp only [aux_sym_360.u]
    field_simp
  · filter_upwards [e, hu.1] with i e hi
    rw [e.1]
    simpa only [aux_eq_lem_677, aux_sym_360.u] using (aux_lem_470 F i).aux_decl_208 S.hA.fld_2180 hi

theorem le_of_eventually_filter_lem_11 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (𝔭.aux_sym_199 i, den 𝔭 i)) ∧ aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) :
    𝔭.depth R * aux_sym_2804 x ^ 2 - k * (𝔭.depth R * aux_sym_2804 (S.K Z w) * aux_sym_2804 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.aux_decl_133 a (S.K Z w))) := by
  have main : 𝔭.depth R * aux_sym_2804 x ^ 2 - k * (𝔭.depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ 𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.aux_decl_133 a (S.K Z w))) := by
    cases 𝔭
    exacts [le_of_eventually_filter_lem_13 F h hy (e.mono fun _ => And.left), aux_lem_26460 F h hy e]
  have depth := (tendsto_nhds_lem_22 h).2
  refine le_trans ?_ main
  gcongr
  exacts [S.aux_sym_5230 a _, S.aux_le_lem_6301 hy, F.ht]

end aux_sym_4249.AuxNs1028.AuxNs4958
