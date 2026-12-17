module

public import Proofs.Measure.MeasureMatrixDetLe2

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

theorem exp_lt_lem_15 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem aux_lt_lem_458 (u ϑ : ℝ) : 0 < expDef_84 u ϑ := by
  unfold expDef_84
  split_ifs
  exacts [exp_lt_lem_15 _, inv_pos.2 (exp_lt_lem_15 _)]

theorem exp_log_le_lem_104 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith

theorem log_le_lem_117 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expDef_84 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expDef_84
  split_ifs with h
  · simpa using exp_log_le_lem_104 (mul_nonneg h hu)
  · have := exp_log_le_lem_104 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring

variable {σ : AuxNs4239}

theorem eventually_lem_13 (σ : AuxNs4239) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.aux_sym_6638.eventually_gt_atTop 0

theorem eventually_filter_le_lem_8 (σ : AuxNs4239) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.aux_sym_6638.const_mul_atTop hε).eventually_ge_atTop C

def AuxNs3748 (σ : AuxNs4239) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section AuxNs3748
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem AuxNs3748.aux_lem_43 {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    AuxNs3748 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J aux_sym_5952 => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at aux_sym_5952

theorem AuxNs3748.trans (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g h) : AuxNs3748 σ f h :=
  .aux_lem_43 two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith

theorem AuxNs3748.aux_le_lem_62 (H : AuxNs3748 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_lem_13 σ] with J aux_sym_5952 pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]

theorem AuxNs3748.of_tendsto_nhds_lem (H : AuxNs3748 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.aux_le_lem_62 hε)

theorem tendsto_nhds_lem_190 (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (aux_sym_10758 σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_nhds_lem_109 σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.aux_le_lem_62 one_pos, h₂.aux_le_lem_62 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_nhds_lem_250 (h₁ : AuxNs3748 σ f g) (h₂ : AuxNs3748 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_nhds_lem_190 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.of_tendsto_nhds_lem hf hg) (h₂.of_tendsto_nhds_lem hg hf)]

theorem tendsto_nhds_lem_174 (σ : AuxNs4239) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_lem_13 σ).mono fun _ aux_sym_5952 => (mul_div_cancel_right₀ _ aux_sym_5952.ne').symm)

theorem tendsto_nhds_lem_105 (σ : AuxNs4239) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expDef_84 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendsto_nhds_lem_250 (fun ε hε => ?_) (fun ε hε => ?_) (tendsto_nhds_lem_174 σ ϑ) <;>
  filter_upwards [eventually_lem_13 σ, eventually_filter_le_lem_8 σ (Real.log 2) hε] with J pos aux_sym_5952 <;>
  linarith [abs_le.1 (log_le_lem_117 pos.le ϑ)]
end AuxNs3748

def AuxNs3690 (σ : AuxNs4239) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section AuxNs3690
variable {m m' : ℕ → ℕ}

theorem aux_lem_12576 (σ : AuxNs4239) (k : ℕ) : AuxNs3690 σ fun _ => k :=
  ⟨1, eventually_filter_le_lem_8 σ _ one_pos⟩

theorem AuxNs3690.add (h : AuxNs3690 σ m) (h' : AuxNs3690 σ m') : AuxNs3690 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith

theorem AuxNs3690.aux_sym_39 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, AuxNs3690 σ (m i)) :
    AuxNs3690 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_12576 σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem aux_le_lem_6400 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * aux_sym_9945 m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * aux_sym_9945 k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (aux_le_lem_949 k)
    rw [aux_sym_9945]
    nlinarith
  · have : (m : ℝ) * aux_sym_9945 m ≤ k * aux_sym_9945 k :=
      mul_le_mul (by exact_mod_cast h) (aux_lem_27594 h) (aux_le_lem_949 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith

theorem AuxNs3690.aux_lem_12967 (h : AuxNs3690 σ m) : AuxNs3748 σ (fun J => m J * aux_sym_9945 (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aux_lem_43 (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := aux_le_lem_6400 hε
  filter_upwards [h, eventually_lem_13 σ, eventually_filter_le_lem_8 σ C hε] with J aux_sym_5952 pos h_step_23322
  have := mul_le_mul_of_nonneg_left (aux_sym_5952.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]

theorem AuxNs3690.aux_le_lem_5963 (h : AuxNs3690 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), aux_sym_9945 (m J) ≤ ε * σ.u J := by
  filter_upwards [h.aux_lem_12967 ε hε] with J aux_sym_5952
  refine le_trans ?_ (aux_sym_5952.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, aux_sym_9945]
  · exact le_mul_of_one_le_left (aux_le_lem_949 _) (by exact_mod_cast pos)

theorem AuxNs3690.exp_le_lem_216 (h : AuxNs3690 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.aux_le_lem_5963 hε, eventually_lem_13 σ] with J aux_sym_5952 pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) aux_sym_5952
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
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
  ring_nf

theorem aux_lem_28410 (σ : AuxNs4239) (x : ℚ) : AuxNs6104 σ 0 fun _ => x := fun ε hε => by
  simpa using eventually_filter_le_lem_60 σ _ hε

theorem AuxNs6104.mul (h : AuxNs6104 σ a c) (h' : AuxNs6104 σ b c') : AuxNs6104 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_27]
  gcongr

theorem of_eventually_filter_lem_36 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    AuxNs6104 σ a c := fun ε hε => by
  filter_upwards [h, eventually_filter_le_lem_8 σ (Real.log 2) hε] with J h aux_sym_5952
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith

theorem aux_lem_24711 (σ : AuxNs4239) (ϑ : ℝ) : AuxNs6104 σ ϑ fun J => expDef_84 (σ.u J) ϑ :=
  of_eventually_filter_lem_36 (fun _ => aux_lt_lem_458 _ _) <| (eventually_lem_13 σ).mono fun J aux_sym_5952 => by
    linarith [(abs_le.1 (log_le_lem_117 aux_sym_5952.le ϑ)).2]

theorem aux_lem_5584 (σ : AuxNs4239) (ϑ : ℝ) : AuxNs6104 σ (-ϑ) fun J => (expDef_84 (σ.u J) ϑ)⁻¹ :=
  of_eventually_filter_lem_36 (fun _ => inv_pos.2 (aux_lt_lem_458 _ _)) <| (eventually_lem_13 σ).mono fun J aux_sym_5952 => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (log_le_lem_117 aux_sym_5952.le ϑ)).1]

theorem AuxNs5455.mono (h : AuxNs5455 σ a g) (le : a ≤ b) : AuxNs5455 σ b g := fun ε hε => by
  filter_upwards [h ε hε, eventually_lem_13 σ] with J h pos k i
  exact (h k i).trans (by gcongr)

theorem of_eventually_filter_lem_28 (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrixDef_16 (g J) (Real.exp (a * σ.u J))) : AuxNs5455 σ a g :=
  fun ε hε => by
    filter_upwards [h, eventually_lem_13 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)

theorem aux_lem_676 {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : AuxNs5455 σ 0 g := fun ε hε => by
  filter_upwards [eventually_filter_le_lem_60 σ C hε] with J aux_sym_5952 k i
  rw [zero_add]
  exact (h J k i).trans aux_sym_5952

theorem matrix_lem_132 : AuxNs5455 σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]

theorem aux_lem_20821 (f : ∀ J, κ J → ι J) : AuxNs5455 σ 0 fun J => aux_sym_10991 ℚ (f J) :=
  aux_lem_676 (C := 1) fun J k i => by unfold aux_sym_10991; split_ifs <;> simp

theorem of_matrix_lem_163 {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : AuxNs5455 σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact aux_lem_676 fun _ k i => hC ⟨(k, i), rfl⟩

theorem AuxNs5455.matrix_lem_3 (h : AuxNs5455 σ a g) : AuxNs5455 σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ aux_sym_5952 k i => aux_sym_5952 i k

theorem AuxNs5455.smul (hc : AuxNs6104 σ a c) (h : AuxNs5455 σ b g) : AuxNs5455 σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_eq_lem_27]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)

theorem AuxNs5455.add (h : AuxNs5455 σ a g) (h' : AuxNs5455 σ a g') : AuxNs5455 σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), eventually_filter_le_lem_60 σ 2 (half_pos hε)] with J h h' two k i
  have e := exp_eq_lem_27 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]

theorem AuxNs5455.mul [∀ J, Fintype (κ J)] (aux_sym_5339 : AuxNs3690 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : AuxNs5455 σ a s) (h : AuxNs5455 σ b g) : AuxNs5455 σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', aux_sym_5339.exp_le_lem_216 (half_pos hε)] with J hs h hm k i
  have e := exp_eq_lem_27 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← exp_eq_lem_27]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr

theorem AuxNs5455.matrix_lem_2 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : AuxNs5455 σ a g) (h' : AuxNs5455 σ a g') :
    AuxNs5455 σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]

theorem AuxNs5455.aux_decl_341 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, AuxNs5455 σ a (g i)) : AuxNs5455 σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ aux_sym_5952 k p => aux_sym_5952 p.1 k p.2
end AuxNs5455

end AuxNs1252
end aux_sym_4249
