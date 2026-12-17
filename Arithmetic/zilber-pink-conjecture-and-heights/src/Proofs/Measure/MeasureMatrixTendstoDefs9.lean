module

public import Proofs.Measure.MeasureMatrixDetLe7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355

structure AuxNs4239 where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  aux_sym_6638 : Tendsto u 𝒰 atTop

def expDef_84 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace AuxNs1252

theorem exp_lt_lem_15 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem aux_lt_lem_458 (u ϑ : ℝ) : 0 < expDef_84 u ϑ := by
  unfold expDef_84
  split_ifs
  exacts [exp_lt_lem_15 _, inv_pos.2 (exp_lt_lem_15 _)]

theorem exp_log_le_lem_104 {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem log_le_lem_117 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (expDef_84 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expDef_84
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact exp_log_le_lem_104 (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert exp_log_le_lem_104 (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : AuxNs4239}

theorem eventually_lem_13 (σ : AuxNs4239) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.aux_sym_6638.eventually_gt_atTop 0

theorem eventually_filter_le_lem_8 (σ : AuxNs4239) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.aux_sym_6638.eventually_ge_atTop (C / ε)).mono fun J aux_sym_5952 => by
    rw [div_le_iff₀ hε] at aux_sym_5952
    linarith

def AuxNs3748 (σ : AuxNs4239) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section AuxNs3748
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem AuxNs3748.aux_lem_43 {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    AuxNs3748 σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J aux_sym_5952
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem AuxNs3748.trans (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g h) : AuxNs3748 σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem AuxNs3748.aux_le_lem_62 (H : AuxNs3748 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_lem_13 σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem AuxNs3748.of_tendsto_nhds_lem (H : AuxNs3748 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.aux_le_lem_62 hε)

theorem tendsto_nhds_lem_190 (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_nhds_lem_109 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.aux_le_lem_62 one_pos, h₂.aux_le_lem_62 one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_nhds_lem_250 (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_nhds_lem_190 h₁ h₂ hf hf
  rwa [le_antisymm (h₂.of_tendsto_nhds_lem hg hf) (h₁.of_tendsto_nhds_lem hf hg)] at hg

theorem tendsto_nhds_lem_174 (σ : AuxNs4239) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_lem_13 σ).mono fun J aux_sym_5952 => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self aux_sym_5952.ne', mul_one])

theorem tendsto_nhds_lem_105 (σ : AuxNs4239) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expDef_84 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (expDef_84 (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (eventually_lem_13 σ).mono fun J aux_sym_5952 => log_le_lem_117 aux_sym_5952.le ϑ
  refine tendsto_nhds_lem_250 (f := fun J => ϑ * σ.u J) ?_ ?_ (tendsto_nhds_lem_174 σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, eventually_filter_le_lem_8 σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end AuxNs3748

def AuxNs3690 (σ : AuxNs4239) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section AuxNs3690
variable {m m' : ℕ → ℕ}

theorem aux_lem_12576 (σ : AuxNs4239) (k : ℕ) : AuxNs3690 σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.aux_sym_6638.eventually_ge_atTop 1).mono fun _ aux_sym_5952 =>
    le_mul_of_one_le_right (by positivity) aux_sym_5952⟩

theorem AuxNs3690.add (h : AuxNs3690 σ m) (h' : AuxNs3690 σ m') : AuxNs3690 σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem AuxNs3690.aux_sym_39 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, AuxNs3690 σ (m i)) :
    AuxNs3690 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_12576 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem aux_le_lem_6400 {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * aux_sym_9945 m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have h_step_20551 : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, aux_sym_9945, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have aux_sym_5417 : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← h_step_20551]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold aux_sym_9945
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity : (0 : ℝ) ≤ m * m)]

theorem AuxNs3690.aux_lem_12967 (h : AuxNs3690 σ m) : AuxNs3748 σ (fun J => m J * aux_sym_9945 (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine AuxNs3748.aux_lem_43 (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := aux_le_lem_6400 hε
  filter_upwards [hc, eventually_lem_13 σ, eventually_filter_le_lem_8 σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem log_le_lem_468 (m : ℕ) : m * Real.log 2 ≤ aux_sym_9945 m ∧ aux_sym_9945 m ≤ m * aux_sym_9945 m := by
  unfold aux_sym_9945
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem AuxNs3690.aux_le_lem_5963 (h : AuxNs3690 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), aux_sym_9945 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.aux_lem_12967 ε hε] with J h₁
  linarith [(log_le_lem_468 (m J)).2]

theorem AuxNs3690.exp_le_lem_216 (h : AuxNs3690 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.aux_le_lem_5963 (mul_pos hε h2)] with J aux_sym_5952
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(log_le_lem_468 (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end AuxNs3690

def AuxNs6104 (σ : AuxNs4239) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def AuxNs5455 (σ : AuxNs4239) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (g J) (Real.exp ((a + ε) * σ.u J))

section AuxNs5455
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem eventually_filter_le_lem_60 (σ : AuxNs4239) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (eventually_filter_le_lem_8 σ C hε).mono fun J aux_sym_5952 => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_eq_lem_27 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem aux_lem_28410 (σ : AuxNs4239) (x : ℚ) : AuxNs6104 σ 0 fun _ => x := fun ε hε =>
  (eventually_filter_le_lem_60 σ |(x : ℝ)| hε).mono fun J aux_sym_5952 => by rwa [zero_add]

theorem AuxNs6104.mul (h : AuxNs6104 σ a c) (h' : AuxNs6104 σ b c') :
    AuxNs6104 σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_27 a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem of_eventually_filter_lem_36 (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    AuxNs6104 σ a c := by
  intro ε hε
  filter_upwards [h, eventually_filter_le_lem_8 σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem aux_lem_24711 (σ : AuxNs4239) (ϑ : ℝ) : AuxNs6104 σ ϑ fun J => expDef_84 (σ.u J) ϑ :=
  of_eventually_filter_lem_36 (fun _ => aux_lt_lem_458 _ _) ((eventually_lem_13 σ).mono fun J aux_sym_5952 => by
    linarith [(abs_le.1 (log_le_lem_117 aux_sym_5952.le ϑ)).2])

theorem aux_lem_5584 (σ : AuxNs4239) (ϑ : ℝ) : AuxNs6104 σ (-ϑ) fun J => (expDef_84 (σ.u J) ϑ)⁻¹ :=
  of_eventually_filter_lem_36 (fun _ => inv_pos.2 (aux_lt_lem_458 _ _)) ((eventually_lem_13 σ).mono fun J aux_sym_5952 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_le_lem_117 aux_sym_5952.le ϑ)).1])

theorem AuxNs5455.mono (h : AuxNs5455 σ a g) (le : a ≤ b) : AuxNs5455 σ b g := fun ε hε =>
  ((h ε hε).and (eventually_lem_13 σ)).mono fun _ aux_sym_5952 k i =>
    (aux_sym_5952.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [aux_sym_5952.2]))

theorem of_eventually_filter_lem_28 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (g J) (Real.exp (a * σ.u J))) :
    AuxNs5455 σ a g := fun ε hε => (h.and (eventually_lem_13 σ)).mono fun _ aux_sym_5952 k i =>
  (aux_sym_5952.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [aux_sym_5952.2]))

theorem aux_lem_676 {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : AuxNs5455 σ 0 g := by
  intro ε hε
  filter_upwards [eventually_filter_le_lem_60 σ C hε] with J aux_sym_5952
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem matrix_lem_132 : AuxNs5455 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem aux_lem_20821 (f : ∀ J, κ J → ι J) : AuxNs5455 σ 0 fun J => aux_sym_10991 ℚ (f J) := by
  refine aux_lem_676 (C := 1) fun J k i => ?_
  simp only [aux_sym_10991]
  split_ifs <;> simp

theorem of_matrix_lem_163 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    AuxNs5455 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact aux_lem_676 fun _ k i => hC ⟨(k, i), rfl⟩

theorem AuxNs5455.matrix_lem_3 (h : AuxNs5455 σ a g) : AuxNs5455 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ aux_sym_5952 k i => aux_sym_5952 i k

theorem AuxNs5455.smul (hc : AuxNs6104 σ a c) (h : AuxNs5455 σ b g) : AuxNs5455 σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_eq_lem_27 a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem AuxNs5455.add (h : AuxNs5455 σ a g) (h' : AuxNs5455 σ a g') : AuxNs5455 σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    eventually_filter_le_lem_8 σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem AuxNs5455.mul [∀ J, Fintype (κ J)] (aux_sym_5339 : AuxNs3690 σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : AuxNs5455 σ a s) (h : AuxNs5455 σ b g) :
    AuxNs5455 σ (a + b) fun J => s J * g J := by
  intro ε hε
  have h_step_11661 : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) h_step_11661, h (ε / 3) h_step_11661, aux_sym_5339.exp_le_lem_216 h_step_11661] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem AuxNs5455.matrix_lem_2 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : AuxNs5455 σ a g) (h' : AuxNs5455 σ a g') :
    AuxNs5455 σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem AuxNs5455.aux_decl_341 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, AuxNs5455 σ a (g i)) :
    AuxNs5455 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J aux_sym_5952
  intro k p
  exact aux_sym_5952 p.1 k p.2

end AuxNs5455

end AuxNs1252
end aux_sym_4249
