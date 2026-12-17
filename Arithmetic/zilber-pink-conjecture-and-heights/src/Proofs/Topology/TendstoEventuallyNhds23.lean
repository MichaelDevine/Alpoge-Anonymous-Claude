module
public import Proofs.Measure.MeasureMatrixDetDefs7
public import Proofs.Matrix.MatrixNormLogDefs2
import Proofs.Topology.TendstoEventuallyNhdsLt2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs4958
variable {R : AuxNs6363} {S : AuxStruct10 R}

def aux_decl_114 (k : ℕ) : Fin (k + 1) → ℤ := fun v => -((v : ℕ) : ℤ)
theorem aux_injective_lem_356 (k : ℕ) : Function.Injective (aux_decl_114 k) := fun v w h => by
  simp only [aux_decl_114, neg_inj, Nat.cast_inj] at h
  exact Fin.ext h

def den : aux_sym_360 → auxDef_283
  | .fin _ => 1
  | .inf u => aux_sym_2745 u
theorem aux_lem_11449 (𝔭 : aux_sym_360) (X Y : auxDef_6683) : 𝔭.aux_sym_198 X Y = den 𝔭 • X + 𝔭.aux_sym_199 • Y := by
  cases 𝔭 <;> simp [aux_sym_360.aux_sym_198, aux_sym_360.aux_sym_199, den]
theorem aux_lem_7197 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) : R.AuxNs408 𝔭.aux_sym_199 ∧ R.AuxNs408 (den 𝔭) := by
  cases 𝔭 with
  | fin u => exact ⟨h.2.1, AuxNs6363.aux_lem_2524 1⟩
  | inf u => exact ⟨AuxNs6363.aux_lem_2524 1, h.2.1⟩
theorem eventually_filter_ne_zero_lem {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    den 𝔭 i ≠ 0 ∧ IsCoprime (𝔭.aux_sym_199 i) (den 𝔭 i) ∧ ∀ v, 𝔭.aux_sym_199 i ≠ aux_decl_114 k v * den 𝔭 i := by
  filter_upwards [h.1] with i hi
  cases 𝔭 with
  | fin u =>
    refine ⟨one_ne_zero, isCoprime_one_right, fun v aux_sym_6589 => ?_⟩
    simp only [aux_sym_360.aux_sym_199, den, aux_decl_114, aux_sym_2745, aux_sym_360.u, Pi.one_apply, mul_one] at aux_sym_6589 hi
    omega
  | inf u =>
    refine ⟨?_, isCoprime_one_left, fun v aux_sym_6589 => ?_⟩
    · simp only [den, aux_sym_2745, aux_sym_360.u] at hi ⊢
      omega
    · simp only [aux_sym_360.aux_sym_199, den, aux_decl_114, aux_sym_2745, aux_sym_360.u, Pi.one_apply] at aux_sym_6589 hi
      nlinarith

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
  have lim := ((((hL.mul (ny.pow 2)).sub (((hL.mul nz).mul ny).const_mul k)).add (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hy.1).1).sub
    ((AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 hz.1).1.const_mul (k + 1))).sub (he.const_mul (k + 1))
  rw [mul_zero, sub_zero] at lim
  refine le_of_tendsto_of_tendsto lim hG ?_
  filter_upwards [h, aux_sym_9855 S, AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi hl hj
  have hs : 0 < (S.lam i : ℝ) ^ 2 * R.J i := by positivity
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hi hs.le)
  field_simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_6683} {α γ : σ} {w : σ × Fin R.n → ℝ≥0} {k : ℕ} {a : ℝ≥0}
  (F : S.AuxNs4071 Z α γ w (k + 1) (aux_decl_114 k) a)

abbrev aux_sym_4391 (S : AuxStruct10 R) (a : ℝ≥0) (i : ℕ) : ℕ := ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊

private theorem aux_eq_lem_4066 {A : aux_sym_279} (g : aux_sym_4202) (y : A.M.F) :
    aux_sym_10020.aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g y).aux_sym_2728 = aux_sym_10020.aux_sym_2804 y.aux_sym_2728 := by
  have e : ∀ z, aux_sym_10020.aux_sym_2804 (A.toAuxStruct53.aux_sym_192 g z) = aux_sym_10020.aux_sym_2804 z := fun z => by
    rw [aux_sym_10020.aux_sym_2804, aux_sym_10020.aux_sym_2804]
    conv_lhs => rw [← A.toAuxStruct53.aux_sym_4690 g]
    exact (A.toAuxStruct53.aux_lem_11934 g).dist_eq _ _
  simp only [aux_sym_6440.aux_sym_2728]
  rw [AuxStruct53.aux_eq_lem_14757, ← AuxStruct53.aux_eq_lem_2644, e]

theorem aux_lem_470 (i : ℕ) : AuxNs448 S.d (F.E i) (aux_sym_4391 S a i) (S.d.D (F.aux_sym_9820 i)) (aux_sym_10020.aux_sym_2804 (F.aux_sym_9820 i).aux_sym_2728) where
  aux_sym_9587 v := by simp [F.aux_sym_9587, aux_decl_114]
  range := F.range i
  height v := by
    rw [F.z]
    exact S.d.aux_eq_lem_5493 _ (F.rep.1.fin i)
  norm v := by
    rw [F.z]
    exact aux_eq_lem_4066 _ _

theorem aux_eq_lem_677 (i : ℕ) : (F.E i).z 0 = F.aux_sym_9820 i := by
  rw [F.z, F.aux_sym_5029 0 (by simp [aux_decl_114])]
  exact one_smul _ _

theorem tendsto_nhds_lem_63 : Tendsto (fun i => logDef_7 S.c₀ (k + 1) (aux_sym_4391 S a i) (F.E i).H / ((S.lam i : ℝ) ^ 2 * R.J i))
    (R.U : Filter ℕ) (𝓝 0) := by
  simp only [F.aux_sym_7207]
  exact tendsto_nhds_of_eventually_lem_5 _ _ _ (aux_le_lem_28 S (2 * a))

variable {x : S.X} {y : ℕ → S.A.M.F}

theorem le_of_eventually_filter_lem_13 {u : ℕ → ℕ} (hu : (aux_sym_360.fin u).AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (u i, 1))) :
    (aux_sym_360.fin u).depth R * aux_sym_2804 x ^ 2 - k * ((aux_sym_360.fin u).depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ (aux_sym_360.fin u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.fin u)).ν (S.aux_decl_133 a (S.K Z w))) := by
  have key := le_of_tendsto_eventually_lem_11 hy F.rep (tendsto_nhds_lem_22 hu).1 (S.tendsto_nhds_lem_163 (v := u) hu.2.1 hy F.rep) (tendsto_nhds_lem_63 F) k (by
    filter_upwards [e, hu.1] with i aux_sym_1143 hi
    simpa only [aux_sym_1143, aux_eq_lem_677, aux_sym_360.u] using (aux_lem_470 F i).fin S.hA.fld_2180 hi)
  have one : (aux_sym_360.fin fun _ => 1).depth R = 0 := AuxNs6363.aux_eq_lem_283 (by simp [aux_sym_360.u])
  rwa [S.aux_sym_1886 u (fun _ => 1) u 1 x _ (fun i => by simp) hu one (by exact AuxNs6363.aux_lem_2524 1)
    (.of_forall fun _ => one_ne_zero), Nat.cast_one, one_smul] at key

theorem aux_lem_26460 {u : ℕ → ℕ} (hu : (aux_sym_360.inf u).AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (1, u i)) ∧ aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) :
    (aux_sym_360.inf u).depth R * aux_sym_2804 x ^ 2 - k * ((aux_sym_360.inf u).depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ (aux_sym_360.inf u).depth R * (S.aux_sym_195 _).aux_sym_5047 x ((S.aux_sym_195 (.inf u)).ν (S.aux_decl_133 a (S.K Z w))) := by
  have hac : ∀ i, 0 < (fun _ => 1 : ℕ → ℕ) i ∧ (fun _ => 1 : ℕ → ℕ) i ≤ max (u i) 1 :=
    fun i => ⟨one_pos, le_max_right _ _⟩
  have hc : R.AuxNs408 (aux_sym_2745 fun i => max (u i) 1) := by
    refine hu.2.1.elim fun C hC => ⟨C, ?_⟩
    filter_upwards [hC, hu.1] with i hi h2
    simpa [aux_sym_2745, aux_sym_360.u, max_eq_left (show 1 ≤ u i by simp only [aux_sym_360.u] at h2; omega)] using hi
  have aux_sym_1626 : ∀ᶠ i in (R.U : Filter ℕ), max (u i) 1 = u i :=
    hu.1.mono fun i hi => max_eq_left (by simp only [aux_sym_360.u] at hi; omega)
  have size := aux_le_lem_28 S (2 * a)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), aux_sym_10033.AuxNs2652 (y i) ((k + 1) * aux_sym_4391 S a i) ∧ aux_sym_10033.AuxNs2652 (F.aux_sym_9820 i) (aux_sym_4391 S a i) ∧
      (((k + 1) * aux_sym_4391 S a i : ℕ) : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i ∧
      (aux_sym_4391 S a i : ℝ) ≤ ((k + 1) * ((2 * a : ℝ≥0) + 1) : ℝ) * S.lam i := by
    filter_upwards [e, size] with i aux_sym_1143 hi
    have hR : (F.E i).aux_sym_5734 = (k + 1) * aux_sym_4391 S a i := by
      simp only [aux_sym_10033.AuxStruct29.aux_sym_5734, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hz := (F.E i).int 0
    rw [aux_eq_lem_677, F.range] at hz
    refine ⟨hR ▸ aux_sym_1143.2, hz, ?_, ?_⟩
    · push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · exact hi.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (le_add_of_nonneg_left (Nat.cast_nonneg k))) (Nat.cast_nonneg _))
  have key := le_of_tendsto_eventually_lem_11 hy F.rep (tendsto_nhds_lem_22 hu).1 (S.tendsto_nhds_of_eventually_lem_12 hac hc hy F.rep hρ) (tendsto_nhds_lem_63 F) k (by
    filter_upwards [e, hu.1, aux_sym_1626] with i aux_sym_1143 hi hs
    simpa only [aux_sym_1143.1, hs, Nat.cast_one, div_one, aux_eq_lem_677, aux_sym_360.u] using (aux_lem_470 F i).aux_decl_208 S.hA.fld_2180 hi)
  have hξ : R.aux_decl_53 (fun i => Real.log ((max (u i) 1 : ℕ) / ((fun _ => 1 : ℕ → ℕ) i : ℕ))) =
      1 * (aux_sym_360.inf u).depth R := by
    rw [one_mul]
    refine AuxNs6363.aux_eq_lem_283 ((tendsto_nhds_lem_22 hu).1.congr' (aux_sym_1626.mono fun i hi => ?_))
    simp [hi, aux_sym_360.u]
  rwa [S.aux_sym_8821 hac hc u 1 x _ hu hξ, one_smul] at key

theorem le_of_eventually_filter_lem_11 {𝔭 : aux_sym_360} (h : 𝔭.AuxNs149 R) (hy : S.aux_sym_96 y x.1)
    (e : ∀ᶠ i in (R.U : Filter ℕ), y i = (F.E i).aux_sym_347 (aux_sym_154 (𝔭.aux_sym_199 i, den 𝔭 i)) ∧ aux_sym_10033.AuxNs2652 (y i) (F.E i).aux_sym_5734) :
    𝔭.depth R * aux_sym_2804 x ^ 2 - k * (𝔭.depth R * aux_sym_2804 (S.K Z w) * aux_sym_2804 x) + S.D x - (k + 1) * S.D (S.K Z w) ≤
      𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.aux_decl_133 a (S.K Z w))) := by
  have base : 𝔭.depth R * aux_sym_2804 x ^ 2 - k * (𝔭.depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) + S.ht y -
      (k + 1) * S.ht F.aux_sym_9820 ≤ 𝔭.depth R * (S.aux_sym_195 𝔭).aux_sym_5047 x ((S.aux_sym_195 𝔭).ν (S.aux_decl_133 a (S.K Z w))) := by
    cases 𝔭 with
    | fin u => exact le_of_eventually_filter_lem_13 F h hy (e.mono fun i hi => by simpa [aux_sym_360.aux_sym_199, den] using hi.1)
    | inf u => exact aux_lem_26460 F h hy (e.mono fun i hi => by simpa [aux_sym_360.aux_sym_199, den] using hi)
  have d0 := (tendsto_nhds_lem_22 h).2
  have n0 : 0 ≤ aux_sym_2804 x := dist_nonneg
  have hc : k * (𝔭.depth R * aux_sym_2804 (S.aux_decl_133 a (S.K Z w)) * aux_sym_2804 x) ≤ k * (𝔭.depth R * aux_sym_2804 (S.K Z w) * aux_sym_2804 x) := by
    gcongr
    exact S.aux_sym_5230 a _
  have hz : (k + 1) * S.ht F.aux_sym_9820 ≤ (k + 1) * S.D (S.K Z w) := by
    gcongr
    exact F.ht
  linarith [S.aux_le_lem_6301 hy]

end aux_sym_4249.AuxNs1028.AuxNs4958
