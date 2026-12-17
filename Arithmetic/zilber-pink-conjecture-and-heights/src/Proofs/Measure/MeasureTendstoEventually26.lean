module
public import Proofs.Measure.MeasureZmodFilter48
public import Proofs.Measure.MeasureTendstoEventually25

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
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.aux_sym_5952.mono_left R.hU)).eventually_ge_atTop c
theorem eventually_filter_eq_lem_35 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.aux_decl_268 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.aux_decl_268 i ^ 2 := by
  filter_upwards [(R.aux_sym_5952.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [aux_decl_268, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem eventually_filter_le_lem_95 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.aux_sym_7793 i ∧ R.aux_decl_268 i ^ 3 ≤ R.aux_sym_7793 i ∧ (R.aux_sym_7793 i : ℝ) ≤ 2 * R.aux_decl_268 i ^ 3 := by
  filter_upwards [R.eventually_filter_le_lem_81 1] with i h
  have h3 : 1 ≤ R.aux_decl_268 i ^ 3 := one_le_pow₀ h
  simp only [aux_sym_7793]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.aux_decl_268 i ^ 3)]
end AuxNs6363

theorem aux_le_lem_5976 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem aux_le_lem_2723 {A : aux_sym_279} {d : AuxNs273 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (h_step_2179 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : logSumDef_12 d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have aux_sym_6360 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have h_step_31792 : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have aux_sym_8421 : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left aux_sym_6360 (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold logSumDef_12
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace AuxStruct10
variable {R : AuxNs6363} (S : AuxStruct10 R)
theorem eventually_filter_le_lem_94 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.aux_decl_268 i := by
  filter_upwards [R.hU S.aux_sym_6560, R.hU S.aux_sym_1290] with i h h'
  exact ⟨h, h'⟩
theorem tendsto_filter_lem : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.aux_sym_9372.mono_left R.hU)

def AuxNs1457 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (k * R.aux_sym_7793 i) ∧ S.d.D (y i) ≤ R.aux_decl_268 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem aux_lem_19364 (h : S.aux_sym_7570 y) : S.AuxNs1457 1 y := by
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.eventually_filter_eq_lem_35, R.eventually_filter_le_lem_95, S.eventually_filter_le_lem_94, R.eventually_filter_le_lem_81 1, R.eventually_filter_le_lem_81 c,
    R.eventually_filter_le_lem_81 c'] with i hi hi' ⟨aux_sym_5952, hJ'⟩ ⟨_, aux_sym_1252, _⟩ ⟨_, hl⟩ t1 aux_sym_6077 h_step_53828
  refine ⟨h.fin i, (aux_sym_5829 i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.aux_sym_7793 i := hi.trans ((aux_le_lem_5976 aux_sym_6077 t1 (by norm_num : 2 < 3)).trans aux_sym_1252)
    have : ρ i ≤ R.aux_sym_7793 i := by exact_mod_cast this
    omega
  · rw [aux_sym_5952, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.aux_decl_268 i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.aux_decl_268 i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.aux_decl_268 i ^ 2 * R.aux_decl_268 i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.aux_decl_268 i ^ 22 := by ring
      _ ≤ R.aux_decl_268 i ^ (22 + 1) := aux_le_lem_5976 h_step_53828 t1 (by norm_num)

theorem AuxNs1457.box (h : S.AuxNs1457 1 y) (h' : S.AuxNs1457 1 z) : S.AuxNs1457 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.eventually_filter_le_lem_95, R.eventually_filter_le_lem_81 3, R.eventually_filter_le_lem_81 (8 * S.c₀)]
    with i ⟨aux_sym_10730, ly, aux_sym_8322⟩ ⟨aux_sym_403, aux_sym_7392, aux_sym_9322⟩ ⟨r1, _, r2⟩ aux_sym_9222 aux_sym_6077
  rw [one_mul] at ly aux_sym_7392
  have t1 : (1 : ℝ) ≤ R.aux_decl_268 i := by linarith
  have h_step_2610 : (1 : ℝ) ≤ R.aux_sym_7793 i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨aux_sym_10730.box aux_sym_403, by rw [two_mul]; exact ly.box aux_sym_7392, ?_⟩
  have main := S.d.log_le_lem_594 (aux_sym_279.AuxNs3.triv _) S.hA.box one_pos h_step_2610 aux_sym_10730 aux_sym_403 (aux_iff_lem_984.2 ly)
    (aux_iff_lem_984.2 aux_sym_7392)
  simp only [AuxNs273.aux_eq_lem_2290, div_one] at main
  have aux_sym_6360 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.aux_sym_7793 i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.aux_sym_7793 i))
  have sq : (R.aux_sym_7793 i : ℝ) ^ 2 ≤ 4 * R.aux_decl_268 i ^ 6 := by nlinarith
  calc _ ≤ R.aux_decl_268 i ^ (22 + 1) + R.aux_decl_268 i ^ (22 + 1) + S.c₀ * R.aux_sym_7793 i * (2 * R.aux_sym_7793 i) := by linarith
    _ = 2 * R.aux_decl_268 i ^ 23 + 2 * S.c₀ * (R.aux_sym_7793 i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.aux_decl_268 i ^ 23 + 8 * S.c₀ * R.aux_decl_268 i ^ 6 := by nlinarith
    _ ≤ 2 * R.aux_decl_268 i ^ 23 + R.aux_decl_268 i ^ 23 := by gcongr; exact aux_le_lem_5976 aux_sym_6077 t1 (by norm_num)
    _ ≤ R.aux_decl_268 i * R.aux_decl_268 i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.aux_decl_268 i)   23]
    _ = R.aux_decl_268 i ^ (22 + 2) := by ring

theorem eventually_dist_le_of_filter_lem_2 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (3 * R.aux_sym_7793 i) ∧
      S.d.D (y i) ≤ R.aux_decl_268 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (z i) ∧ aux_sym_10033.AuxNs2652 (z i) (3 * R.aux_sym_7793 i) ∧ S.d.D (z i) ≤ R.aux_decl_268 i ^ 60) :
    ∀ᶠ p in R.filterComapDef, dist (S.A.auxDef_6224 p.2 (y p.1 ⊞₂ z p.1)) (S.A.auxDef_6224 p.2 (y p.1) ⊞₂ S.A.auxDef_6224 p.2 (z p.1)) ≤ 1 := by
  refine (eventually_dist_le_of_filter_lem (ρ := fun i => 3 * R.aux_sym_7793 i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.eventually_filter_eq_lem_35, R.eventually_filter_le_lem_95, R.eventually_filter_le_lem_81 6]
    with i ⟨aux_sym_10730, ly, aux_sym_8322⟩ ⟨aux_sym_403, aux_sym_7392, aux_sym_9322⟩ ⟨aux_sym_5952, _⟩ ⟨r1, _, r2⟩ aux_sym_7625
  have t1 : (1 : ℝ) ≤ R.aux_decl_268 i := by linarith
  have aux_sym_8014 : R.J i ^ 3 = R.aux_decl_268 i ^ 60 := by rw [aux_sym_5952, ← pow_mul]
  refine ⟨aux_sym_10730, aux_sym_403, ly, aux_sym_7392, by omega, ?_, aux_sym_8014 ▸ aux_sym_8322, aux_sym_8014 ▸ aux_sym_9322⟩
  push_cast
  calc 3 * (R.aux_sym_7793 i : ℝ) ≤ 6 * R.aux_decl_268 i ^ 3 := by linarith
    _ ≤ R.aux_decl_268 i ^ 4 := aux_le_lem_5976 aux_sym_7625 t1 (by norm_num)
    _ ≤ R.aux_decl_268 i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := aux_sym_5952.symm

theorem AuxNs1457.aux_decl_426 (h : S.AuxNs1457 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (y i) ∧ aux_sym_10033.AuxNs2652 (y i) (3 * R.aux_sym_7793 i) ∧
    S.d.D (y i) ≤ R.aux_decl_268 i ^ 60 := by
  filter_upwards [h, R.eventually_filter_le_lem_81 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem eventually_filter_le_lem_24 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.AuxNs1457 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.AuxNs1526 (aux_decl_808 S.A (y · i)) ∧ aux_sym_10033.AuxNs2652 (aux_decl_808 S.A (y · i)) (3 * (k * R.aux_sym_7793 i)) ∧
      S.d.D (aux_decl_808 S.A (y · i)) ≤ R.aux_decl_268 i ^ 60) ∧
    ∀ᶠ p in R.filterComapDef, dist (S.A.auxDef_6224 p.2 (aux_decl_808 S.A (y · p.1))) (zmodDef_288 S.A p.2 fun v => S.A.auxDef_6224 p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.AuxNs1526 (y v i) ∧ aux_sym_10033.AuxNs2652 (y v i) (k * R.aux_sym_7793 i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ logSumDef_12 S.d S.c₀ (y · i) (k * R.aux_sym_7793 i)) ∧
      ∀ P, dist (S.A.auxDef_6224 P (aux_decl_808 S.A (y · i))) (zmodDef_288 S.A P fun v => S.A.auxDef_6224 P (y v i)) ^ 2 ≤
        12 * ((k * R.aux_sym_7793 i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.AuxNs1526 (y v i) ∧ aux_sym_10033.AuxNs2652 (y v i) (k * R.aux_sym_7793 i)
    · obtain ⟨-, -, -, err, e0, aux_sym_4847, aux_sym_7311⟩ := dist_log_le_lem_47 S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨aux_sym_4847, aux_sym_7311⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.AuxNs1526 (y v i) ∧ aux_sym_10033.AuxNs2652 (y v i) (k * R.aux_sym_7793 i)) ∧
      logSumDef_12 S.d S.c₀ (y · i) (k * R.aux_sym_7793 i) ≤ R.aux_decl_268 i ^ 60 ∧
      12 * ((k * R.aux_sym_7793 i : ℕ) : ℝ) ≤ R.aux_decl_268 i ^ 40 ∧
      R.J i = R.aux_decl_268 i ^ 20 ∧ 1 ≤ R.aux_decl_268 i := by
    filter_upwards [Filter.eventually_all.2 h, R.eventually_filter_le_lem_95, R.eventually_filter_eq_lem_35, R.eventually_filter_le_lem_81 13,
      R.eventually_filter_le_lem_81 (5 * S.c₀), R.eventually_filter_le_lem_81 48] with i aux_sym_6589 ⟨_, _, r2⟩ ⟨aux_sym_5952, _⟩ h_step_6516 aux_sym_6077 h_step_14606
    have t1 : (1 : ℝ) ≤ R.aux_decl_268 i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h_step_19877 : ((k * R.aux_sym_7793 i : ℕ) : ℝ) ≤ 4 * R.aux_decl_268 i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.aux_sym_7793 i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(aux_sym_6589 v).1, (aux_sym_6589 v).2.1⟩, aux_le_lem_2723 S.hA.nonneg h_step_6516 aux_sym_6077 h_step_19877 fun v =>
      (aux_sym_6589 v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, aux_sym_5952, t1⟩
    calc 12 * ((k * R.aux_sym_7793 i : ℕ) : ℝ) ≤ 48 * R.aux_decl_268 i ^ 3 := by linarith
      _ ≤ R.aux_decl_268 i ^ 4 := aux_le_lem_5976 h_step_14606 t1 (by norm_num)
      _ ≤ R.aux_decl_268 i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := dist_log_le_lem_47 S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.eventually_le_of_filter_log_lem err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, aux_sym_5952, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.aux_decl_268 i ^ 60 := hb
      _ ≤ R.aux_decl_268 i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [aux_sym_5952, ← pow_mul])
  filter_upwards [small, R.tendsto_filter_lem_3.eventually good] with p hp ⟨hg, _, h12, aux_sym_5952, t1⟩
  have aux_sym_2396 : R.aux_decl_268 p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.aux_sym_7793 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.aux_decl_268 p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [aux_sym_5952, ← pow_mul]; field_simp

variable (S) in
theorem aux_lem_3818 (c : ℝ) : (fun _ => c) =o[R.filterComapDef] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.tendsto_filter_lem.comp R.tendsto_filter_lem_3)))
theorem of_eventually_dist_lem {w w' : S.aux_sym_122} (h : ∀ᶠ p in R.filterComapDef, dist (w p) (w' p) ≤ 1) : S.aux_sym_7087 w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (aux_lem_3818 S 1)

theorem aux_eq_lem_3264 (y : Fin 3 → S.A.M.F) : S.aux_sym_9805 (y 0) (y 1) (y 2) = aux_decl_808 S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold AuxStruct10.aux_sym_9805
  rw [e]
end AuxStruct10

end aux_sym_4249.AuxNs1028
