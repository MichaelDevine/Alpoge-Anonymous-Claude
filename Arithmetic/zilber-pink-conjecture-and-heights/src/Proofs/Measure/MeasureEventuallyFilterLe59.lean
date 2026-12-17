module

public import Proofs.Measure.MeasureEventuallyFilterEq5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.MeasureEventuallyNs
open AuxNs6363 Function

variable {R : AuxNs6363} {σ : Type}

theorem aux_sym_7805 (𝔭 : aux_sym_360) (i : ℕ) : 0 ≤ 𝔭.aux_sym_199 i := by
  cases 𝔭 <;> simp [aux_sym_360.aux_sym_199]
theorem aux_lem_31464 {Y : auxDef_6683} {N N' : ℕ → ℝ} (h : R.AuxNs1162 Y N) (u : auxDef_283)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.AuxNs1162 (u • Y) N' := by
  unfold AuxNs6363.AuxNs1162 at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, aux_eq_lem_15198, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def aux_sym_4519 [DecidableEq σ] (α γ : σ) (u : auxDef_283) (Z : σ → auxDef_6683) : σ → auxDef_6683 :=
  update Z α (Z α + u • Z γ)

section AuxNs972
variable [DecidableEq σ] {α β γ : σ}

theorem aux_eq_lem_6493 (aux_sym_8036 : α ≠ γ) (u : auxDef_283) (Z : σ → auxDef_6683) :
    aux_sym_4519 α γ u (aux_sym_4519 α γ (-u) Z) = Z := by
  simp [aux_sym_4519, aux_sym_8036.symm]
theorem aux_eq_lem_10037 (hαβ : α ≠ β) (h_step_12523 : β ≠ γ) (hαγ : α ≠ γ) (u v : auxDef_283)
    (Z : σ → auxDef_6683) :
    aux_sym_4519 α β (-u) (aux_sym_4519 β γ (-v) (aux_sym_4519 α β u (aux_sym_4519 β γ v Z))) = aux_sym_4519 α γ (u * v) Z := by
  funext δ i ω
  simp only [aux_sym_4519, update_apply, hαβ, h_step_12523, hαγ, hαβ.symm, h_step_12523.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem of_eventually_filter_lem_17 {Z : σ → auxDef_6683} {s} (h : R.AuxNs212 Z s) (aux_sym_8036 : α ≠ γ) {u : auxDef_283}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.AuxNs212 (aux_sym_4519 α γ u Z) s := by
  refine (of_exp_lem_6 h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ aux_sym_8036.symm]) ⟨1, aux_lem_31464 (h.aux_sym_10048 γ).aux_sym_277 u ?_⟩).1
  filter_upwards [hu, R.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : AuxStruct239 R) (𝔭 : aux_sym_360) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def AuxNs5301 (α γ : σ) (u : auxDef_283) : Prop := ∀ Z : σ → auxDef_6683, R.AuxNs212 Z s →
  R.AuxNs212 (aux_sym_4519 α γ u Z) s ∧ W.ν 𝔭 (W.K (aux_sym_4519 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem AuxNs5301.aux_lem_513 (hαβ : α ≠ β) (h_step_12523 : β ≠ γ) (hαγ : α ≠ γ) {u v : auxDef_283}
    (hu : AuxNs5301 W 𝔭 s a α β u) (hu' : AuxNs5301 W 𝔭 s a α β (-u)) (aux_sym_6589 : AuxNs5301 W 𝔭 s a β γ v)
    (hv' : AuxNs5301 W 𝔭 s a β γ (-v)) :
    AuxNs5301 W 𝔭 s a α γ (u * v) := by
  intro Z aux_sym_5944
  obtain ⟨h1, e1⟩ := aux_sym_6589 Z aux_sym_5944
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, aux_sym_7858⟩ := hv' _ h2
  obtain ⟨h4, aux_sym_755⟩ := hu' _ h3
  rw [← aux_eq_lem_10037 hαβ h_step_12523 hαγ u v Z]
  exact ⟨h4, aux_sym_755.trans (aux_sym_7858.trans (e2.trans e1))⟩
theorem of_eventually_filter_lem_7 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (aux_sym_8036 : α ≠ γ) (hE : W.AuxNs57 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.aux_sym_199 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) :
    AuxNs5301 W 𝔭 s a α γ 𝔭.aux_sym_199 ∧ AuxNs5301 W 𝔭 s a α γ (-𝔭.aux_sym_199) := by
  have hc : ∀ {Z : σ → auxDef_6683}, R.AuxNs212 Z s → ∀ u : auxDef_283, (u = 𝔭.aux_sym_199 ∨ u = -𝔭.aux_sym_199) →
      R.AuxNs212 (aux_sym_4519 α γ u Z) s := fun aux_sym_5944 u hu' => of_eventually_filter_lem_17 aux_sym_5944 aux_sym_8036 (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, aux_sym_7805] using hi)
  have key : ∀ Z, R.AuxNs212 Z s → W.ν 𝔭 (W.K (aux_sym_4519 α γ 𝔭.aux_sym_199 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z aux_sym_5944 => hE Z s α γ a aux_sym_8036 aux_sym_5944 rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z aux_sym_5944 => ⟨hc aux_sym_5944 _ (.inl rfl), key Z aux_sym_5944⟩, fun Z aux_sym_5944 => ⟨hc aux_sym_5944 _ (.inr rfl), ?_⟩⟩
  have := key _ (hc aux_sym_5944 _ (.inr rfl))
  rwa [aux_eq_lem_6493 aux_sym_8036, eq_comm] at this
theorem aux_lem_19456 {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.aux_sym_199 ^ (k + 1)) ∧
      AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.aux_sym_199 ^ (k + 1)) := by
  have st : ∀ k < r, AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) 𝔭.aux_sym_199 ∧
      AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.aux_sym_199) := fun k hk => by
    refine of_eventually_filter_lem_7 hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact aux_lem_6924 _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.aux_lem_513 d1 d2 d3 h2 h3 h4, h2.aux_lem_513 d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end AuxNs972

theorem exp_le_lem_59 {W : AuxStruct239 R} {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.aux_sym_199 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.tendsto_filter_lem_9.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.aux_sym_199 i := by exact_mod_cast aux_sym_7805 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end aux_sym_4249.AuxNs1028.MeasureEventuallyNs
