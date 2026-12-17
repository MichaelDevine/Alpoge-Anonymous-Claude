module

public import Proofs.Measure.MeasurableMeasureFilterEq2
public import Proofs.Measure.MeasureEventuallyFilterLe9

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1524
open AuxNs6363 AuxStruct239 MeasureEventuallyNs L2

variable {R : AuxNs6363} {W : AuxStruct239 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem aux_lem_19456 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : aux_sym_360}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.aux_sym_199 ^ (k + 1)) ∧ AuxNs5301 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.aux_sym_199 ^ (k + 1)) := by
  have step : ∀ k < r, AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) 𝔭.aux_sym_199 ∧ AuxNs5301 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.aux_sym_199) := by
    intro k hk
    refine of_eventually_filter_lem_7 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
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

def nnrealDef_158 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def aux_decl_713 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def nnrealDef_138 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def aux_sym_643 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => nnrealDef_158 w r (α, p.2)) 0

private def aux_decl_373 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem aux_sym_10105 {𝔭 : aux_sym_360} {𝔖 r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, aux_decl_373 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem aux_lem_18444 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {𝔭 : aux_sym_360} {𝔖 r z} (hr : 0 < r)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    AuxNs5301 W 𝔭 (aux_decl_373 z r m) (aux_sym_643 w r m + nnrealDef_138 w r l) (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) := by
  have h := aux_lem_19456 hw (a := aux_sym_643 w r m + nnrealDef_138 w r l) hl (aux_sym_10105 hl m) (aux_decl_713 r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [aux_decl_713, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold aux_decl_713
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold aux_decl_713
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold aux_decl_713
    split_ifs with h₀ h₁
    · simp [aux_sym_643, nnrealDef_138, nnrealDef_158, h₀]
    · simp [aux_sym_643, nnrealDef_138]
    · simp [aux_sym_643, nnrealDef_138, nnrealDef_158, show k = r by omega]

private theorem sum_eq_lem_818 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) (l l' : Fin m) :
    aux_sym_6129 (W.K Z (nnrealDef_138 w r l)) (W.K Z (nnrealDef_138 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.sum_lem_44 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ aux_sym_8036 => by simp [nnrealDef_138, aux_sym_8036]) (by simp)]
  split_ifs with hl <;> simp [nnrealDef_138, hl]

private theorem aux_eq_lem_7187 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → auxDef_6683} (h : AuxStruct302 R Z) :
    W.K Z (aux_sym_643 w r m) = W.K (Z ∘ .inl) (nnrealDef_158 w r) :=
  W.aux_sym_3356 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [aux_sym_643])

theorem aux_eq_lem_15083 (hw : ∀ i, aux_sym_437 (w (i + 1)) (w i)) {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.auxDef_5240 𝔭 𝔖 r z) {Z Y : auxDef_6683} (h : R.AuxNs212 ![Z, Y] ![z 0, z r]) :
    R.AuxNs212 ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (nnrealDef_158 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] (nnrealDef_158 w r)) := by
  have aux_sym_5050 : ∀ m : ℕ, ∃ V : Fin m × Fin r → auxDef_6683, R.AuxNs212 (Sum.elim ![Z, Y] V) (aux_decl_373 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := aux_exists_lem_49 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have aux_sym_6262 : ∀ {m : ℕ} (V : Fin m × Fin r → auxDef_6683),
      aux_sym_4519 (.inl 0) (.inl 1) (𝔭.aux_sym_199 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.aux_sym_199 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := aux_sym_5050 1
    exact aux_sym_6262 V ▸ (aux_lem_18444 hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := aux_sym_5050 (m + 1)
  have hV' := (aux_lem_18444 hw hr hl 0 _ hV).1
  have hF := AuxStruct302.aux_lem_28384 hV
  have hF' := AuxStruct302.aux_lem_28384 hV'
  refine ⟨_, inferInstance, _, _, aux_sym_643 w r (m + 1), aux_sym_643 w r (m + 1), fun l => nnrealDef_138 w r l.succ,
    fun l => nnrealDef_138 w r l.succ, hF, hF', hc _ _ hV (aux_sym_10105 hl _), hc _ _ hV' (aux_sym_10105 hl _),
    aux_eq_lem_7187 hF, by rw [aux_eq_lem_7187 hF', aux_sym_6262], fun l => W.aux_eq_lem_13452 hF hF' _ ?_, fun l => ?_, fun l l' aux_sym_8036 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [aux_sym_4519]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [AuxNs4291.aux_sym_9005, sum_eq_lem_818 hF, ite_eq_left rfl]
  · exact (sum_eq_lem_818 hF _ _).trans (ite_eq_right fun e => aux_sym_8036 (Fin.succ_injective _ e))
  · rw [(aux_lem_18444 hw hr hl l.succ _ hV).2, dist_self]

theorem of_prod_lem_6 {Z Y : auxDef_6683} (aux_sym_5944 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))) :
    R.AuxNs1655 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (aux_sym_5944 i)).prodMk (measurable_lem_45 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_lem_45 (hY i))] at this

theorem aux_lem_4318 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y)
    (h : R.AuxNs1655 Y fun _ : Unit => X) : R.AuxNs212 ![X, Y] ![x, y] := by
  have := (AuxNs212.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end aux_sym_4249.AuxNs1028.AuxNs1524
