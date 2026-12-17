module

public import Proofs.Measure.MeasureEventuallyFilterEq2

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
  refine AuxNs803.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, aux_eq_lem_15198, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def aux_sym_4519 [DecidableEq σ] (α γ : σ) (u : auxDef_283) (Z : σ → auxDef_6683) : σ → auxDef_6683 := update Z α (Z α + u • Z γ)

section AuxNs972
variable [DecidableEq σ] {α β γ : σ}

theorem aux_eq_lem_6493 (aux_sym_8036 : α ≠ γ) (u : auxDef_283) (Z : σ → auxDef_6683) : aux_sym_4519 α γ u (aux_sym_4519 α γ (-u) Z) = Z := by
  simp [aux_sym_4519, aux_sym_8036.symm]

theorem aux_eq_lem_10037 (hαβ : α ≠ β) (h_step_12523 : β ≠ γ) (hαγ : α ≠ γ) (u v : auxDef_283) (Z : σ → auxDef_6683) :
    aux_sym_4519 α β (-u) (aux_sym_4519 β γ (-v) (aux_sym_4519 α β u (aux_sym_4519 β γ v Z))) = aux_sym_4519 α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, aux_sym_4519, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne h_step_12523.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, aux_sym_4519, update_self, update_of_ne hαβ.symm, update_of_ne h_step_12523.symm, update_of_ne hαγ.symm]
      module
    · simp only [aux_sym_4519, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem of_eventually_filter_lem_17 {Z : σ → auxDef_6683} {s} (h : R.AuxNs212 Z s) (aux_sym_8036 : α ≠ γ) {u : auxDef_283}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.AuxNs212 (aux_sym_4519 α γ u Z) s := by
  refine (of_exp_lem_6 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ aux_sym_8036.symm)) ⟨1, ?_⟩).1
  refine aux_lem_31464 (h.aux_sym_10048 γ).aux_sym_277 u ?_
  filter_upwards [hu, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  rw [le_div_iff₀ aux_sym_5952]
  linarith

variable (W : AuxStruct239 R) (𝔭 : aux_sym_360) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def AuxNs5301 (α γ : σ) (u : auxDef_283) : Prop := ∀ Z : σ → auxDef_6683, R.AuxNs212 Z s →
  R.AuxNs212 (aux_sym_4519 α γ u Z) s ∧ W.ν 𝔭 (W.K (aux_sym_4519 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem AuxNs5301.aux_lem_513 (hαβ : α ≠ β) (h_step_12523 : β ≠ γ) (hαγ : α ≠ γ) {u v : auxDef_283} (hu : AuxNs5301 W 𝔭 s a α β u)
    (hu' : AuxNs5301 W 𝔭 s a α β (-u)) (aux_sym_6589 : AuxNs5301 W 𝔭 s a β γ v) (hv' : AuxNs5301 W 𝔭 s a β γ (-v)) :
    AuxNs5301 W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := aux_sym_6589 Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← aux_eq_lem_10037 hαβ h_step_12523 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem of_eventually_filter_lem_7 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (aux_sym_8036 : α ≠ γ) (hE : W.AuxNs57 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.aux_sym_199 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : aux_sym_437 (fun j => a (α, j)) fun j => a (γ, j)) :
    AuxNs5301 W 𝔭 s a α γ 𝔭.aux_sym_199 ∧ AuxNs5301 W 𝔭 s a α γ (-𝔭.aux_sym_199) := by
  have habs : ∀ i, |(𝔭.aux_sym_199 i : ℝ)| = 𝔭.aux_sym_199 i := fun i => abs_of_nonneg (by exact_mod_cast aux_sym_7805 𝔭 i)
  have step : ∀ Z, R.AuxNs212 Z s → W.ν 𝔭 (W.K (aux_sym_4519 α γ 𝔭.aux_sym_199 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a aux_sym_8036 h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨of_eventually_filter_lem_17 h aux_sym_8036 (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.AuxNs212 (aux_sym_4519 α γ (-𝔭.aux_sym_199) Z) s :=
    of_eventually_filter_lem_17 h aux_sym_8036 (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', aux_eq_lem_6493 aux_sym_8036]⟩

theorem aux_lem_19456 {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.aux_sym_199 ^ (k + 1)) ∧ AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.aux_sym_199 ^ (k + 1)) := by
  have step : ∀ k < r, AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) 𝔭.aux_sym_199 ∧ AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.aux_sym_199) := by
    intro k hk
    refine of_eventually_filter_lem_7 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact aux_lem_6924 _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.aux_lem_513 h₁ h₂ h₃ p' q q', p'.aux_lem_513 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end AuxNs972

theorem exp_le_lem_59 {W : AuxStruct239 R} {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.aux_sym_199 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, tendsto_filter_lem_9.eventually_ge_atTop 1] with i h₁ h₂ aux_sym_5952
    have h0 : (0 : ℝ) ≤ 𝔭.aux_sym_199 i := by exact_mod_cast aux_sym_7805 𝔭 i
    have h₃ : 𝔭.aux_sym_199 i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) aux_sym_5952
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end aux_sym_4249.AuxNs1028.MeasureEventuallyNs
