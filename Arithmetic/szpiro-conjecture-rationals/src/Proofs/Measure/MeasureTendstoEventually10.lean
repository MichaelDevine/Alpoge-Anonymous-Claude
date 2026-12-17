module

public import Proofs.Measure.MeasureFilterDist4
public import Proofs.Measure.MeasureTendstoEventually8

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020

namespace AuxNs6363
variable (R : AuxNs6363)
def aux_decl_268 (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def aux_sym_7793 (i : ℕ) : ℕ := ⌈R.aux_decl_268 i ^ 3⌉₊
theorem eventually_filter_le_lem_81 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.aux_decl_268 i :=
  ((tendsto_rpow_atTop (by norm_num)).comp tendsto_filter_lem_9).eventually_ge_atTop c
theorem eventually_filter_eq_lem_35 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.aux_decl_268 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.aux_decl_268 i ^ 2 := by
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 0] with i h
  constructor
  · rw [aux_decl_268, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [aux_decl_268, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem eventually_filter_le_lem_95 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.aux_sym_7793 i ∧ R.aux_decl_268 i ^ 3 ≤ R.aux_sym_7793 i ∧ (R.aux_sym_7793 i : ℝ) ≤ 2 * R.aux_decl_268 i ^ 3 := by
  filter_upwards [R.eventually_filter_le_lem_81 1] with i h
  have h₁ : 1 ≤ R.aux_decl_268 i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end AuxNs6363

theorem aux_le_lem_5976 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem aux_le_lem_2723 {A : aux_sym_279} {d : AuxNs273 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_step_2179 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logSumDef_12 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := aux_le_lem_5976 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have aux_sym_6360 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have aux_sym_5533 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc logSumDef_12 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := aux_le_lem_5976 h_step_2179 t1 (by norm_num)

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
theorem eventually_filter_le_lem_94 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.aux_decl_268 i :=
  (S.aux_sym_6560.and S.aux_sym_1290).filter_mono R.hU
theorem tendsto_filter_lem : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.aux_sym_9372).mono_left R.hU

def AuxNs1457 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (k * R.aux_sym_7793 i) ∧ S.d.D (y i) ≤ R.aux_decl_268 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem aux_lem_19364 (h : S.aux_sym_7570 y) : S.AuxNs1457 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.eventually_filter_le_lem_81 c, R.eventually_filter_le_lem_81 (max c' 0), R.eventually_filter_le_lem_81 1, R.eventually_filter_eq_lem_35, R.eventually_filter_le_lem_95, S.eventually_filter_le_lem_94] with
    i hc hc' aux_sym_6077 h_step_53828 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((aux_le_lem_5976 aux_sym_6077 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.aux_decl_268 i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.aux_decl_268 i ^ 2 * R.aux_decl_268 i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.aux_decl_268 i ^ 22 := by ring
      _ ≤ _ := aux_le_lem_5976 h_step_53828 t1 (by norm_num)

theorem AuxNs1457.box (h : S.AuxNs1457 1 y) (h' : S.AuxNs1457 1 z) : S.AuxNs1457 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_filter_le_lem_81 (2 + 8 * S.c₀), R.eventually_filter_le_lem_81 1, R.eventually_filter_le_lem_95] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ aux_sym_6077 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.aux_sym_7793 i) ▸ r.box r', ?_⟩
  have box := S.d.log_le_lem_594 (aux_sym_279.AuxNs3.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (aux_iff_lem_984.2 r) (aux_iff_lem_984.2 r')
  simp only [AuxNs273.aux_eq_lem_2290, div_one] at box
  have c0 := S.hA.nonneg
  have aux_sym_6360 : Real.log (2 * R.aux_sym_7793 i) ≤ 4 * R.aux_decl_268 i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.aux_decl_268 i ^ 23 + R.aux_decl_268 i ^ 23 + S.c₀ * (2 * R.aux_decl_268 i ^ 3) * (4 * R.aux_decl_268 i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left aux_sym_6360 (by positivity)).trans ?_
        gcongr
    _ = 2 * R.aux_decl_268 i ^ 23 + 8 * S.c₀ * R.aux_decl_268 i ^ 6 := by ring
    _ ≤ 2 * R.aux_decl_268 i ^ 23 + 8 * S.c₀ * R.aux_decl_268 i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.aux_decl_268 i ^ 23 := by ring
    _ ≤ _ := aux_le_lem_5976 aux_sym_6077 t1 (by norm_num)

theorem eventually_dist_le_of_filter_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (3 * R.aux_sym_7793 i) ∧
      S.d.D (y i) ≤ R.aux_decl_268 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (z i) ∧ aux_sym_10033.AuxNs2652 (z i) (3 * R.aux_sym_7793 i) ∧ S.d.D (z i) ≤ R.aux_decl_268 i ^ 60) :
    ∀ᶠ p in R.filterComapDef, dist (S.A.auxDef_6224 p.2 (y p.1 ⊞₂ z p.1)) (S.A.auxDef_6224 p.2 (y p.1) ⊞₂ S.A.auxDef_6224 p.2 (z p.1)) ≤ 1 := by
  refine (eventually_dist_le_of_filter_lem (ρ := fun i => 3 * R.aux_sym_7793 i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.eventually_filter_le_lem_81 6, R.eventually_filter_eq_lem_35, R.eventually_filter_le_lem_95] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ aux_sym_7625 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.aux_decl_268 i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := aux_le_lem_5976 aux_sym_7625 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem AuxNs1457.aux_decl_426 (h : S.AuxNs1457 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (3 * R.aux_sym_7793 i) ∧
    S.d.D (y i) ≤ R.aux_decl_268 i ^ 60 := by
  filter_upwards [h, R.eventually_filter_le_lem_81 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem eventually_filter_le_lem_24 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.AuxNs1457 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (aux_decl_808 S.A (y · i)) ∧ aux_sym_10033.AuxNs2652 (aux_decl_808 S.A (y · i)) (3 * (k * R.aux_sym_7793 i)) ∧
      S.d.D (aux_decl_808 S.A (y · i)) ≤ R.aux_decl_268 i ^ 60) ∧
    ∀ᶠ p in R.filterComapDef, dist (S.A.auxDef_6224 p.2 (aux_decl_808 S.A (y · p.1))) (zmodDef_288 S.A p.2 fun v => S.A.auxDef_6224 p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.aux_sym_7793 i : ℕ) : ℝ) ≤ 4 * R.aux_decl_268 i ^ 3 := by
    filter_upwards [R.eventually_filter_le_lem_95] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.aux_sym_7793 i ≤ 2 * R.aux_sym_7793 i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), logSumDef_12 S.d S.c₀ (y · i) (k * R.aux_sym_7793 i) ≤ R.aux_decl_268 i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.eventually_filter_le_lem_81 13, R.eventually_filter_le_lem_81 (5 * S.c₀)] with i h r t₁ t₂
    exact aux_le_lem_2723 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => dist_log_le_lem_47 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, h_step_1806⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.eventually_le_of_filter_log_lem err (h_step_1806.mono fun i h => h.1) (by
    filter_upwards [h_step_1806, β, R.eventually_filter_le_lem_81 1, R.eventually_filter_eq_lem_35] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.tendsto_filter_lem_3.eventually (h_step_1806.and (range.and ((R.eventually_filter_le_lem_81 48).and R.eventually_filter_eq_lem_35)))] with
    p hp ⟨h, r, t, e, _⟩
  have aux_sym_5862 : 0 < R.aux_decl_268 p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.aux_sym_7793 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.aux_decl_268 p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.aux_decl_268 p.1 ^ 3 / R.aux_decl_268 p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (aux_le_lem_5976 t (by linarith) (by norm_num))

variable (S) in
theorem aux_lem_3818 (c : ℝ) : (fun _ => c) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_filter_lem.comp R.tendsto_filter_lem_3)))
theorem of_eventually_dist_lem {w w' : S.aux_sym_122} (h : ∀ᶠ p in R.filterComapDef, dist (w p) (w' p) ≤ 1) : S.aux_sym_7087 w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.aux_lem_3818 1)

theorem aux_eq_lem_3264 (y : Fin 3 → S.A.M.F) : S.aux_sym_9805 (y 0) (y 1) (y 2) = aux_decl_808 S.A y := by
  rw [aux_sym_9805]
  congr
  funext v
  fin_cases v <;> rfl
end AuxStruct10

end aux_sym_4249.AuxNs1028
