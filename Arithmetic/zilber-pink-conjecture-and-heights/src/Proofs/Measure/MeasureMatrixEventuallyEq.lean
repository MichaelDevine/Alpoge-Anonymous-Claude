module

public import Proofs.Measure.MeasurableMeasureEventuallyEq
public import Proofs.Measure.MeasurableMeasureTendsto5

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2210
open AuxNs6363 AuxStruct239

variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then top n t p.2 else 0

theorem eq_of_nnreal_lem_452 [DecidableEq σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) :=
  W.eq_of_nnreal_lem_26 h α (top R.n t)

theorem mem_of_nnreal_lem_5 {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, eq_of_nnreal_lem_452 W h t α⟩

theorem eq_zero_of_nnreal_lem_11 {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) {α γ : σ} (aux_sym_8036 : α ≠ γ) (s t : ℝ≥0) :
    aux_sym_6129 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← eq_of_nnreal_lem_452 W h s α, ← eq_of_nnreal_lem_452 W h t γ, W.sum_lem_44 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp_all [only]

theorem eq_of_nnreal_lem_222 {X Y : auxDef_6683} (h : AuxStruct302 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y :=
  W.of_nnreal_lem_251 h _

theorem aux_eq_lem_9785 (X V : auxDef_6683) (β : auxDef_283) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : auxDef_283) • ![X, V] 1) = ![V + β • X, V] := by
  funext j
  fin_cases j <;> simp [add_comm]

private theorem aux_lem_7422 : R.AuxNs408 1 := ⟨0, Eventually.of_forall fun i => by simp⟩

theorem of_eventually_filter_lem_25 {X V : auxDef_6683} (h : AuxStruct302 R ![X, V]) {β : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.AuxNs131 (V + β • X) z) :
    AuxStruct302 R ![V + β • X, V] := by
  have := h.aux_sym_4519 (α := 0) (γ := 1) (by decide) (χ := 1) hβ h0 ⟨z, by simpa [add_comm] using hs⟩
  rwa [aux_eq_lem_9785] at this

theorem eq_of_eventually_filter_lem_20 {X V : auxDef_6683} (h : AuxStruct302 R ![X, V]) {β : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.AuxNs131 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← eq_of_nnreal_lem_222 W (of_eventually_filter_lem_25 h hβ h0 hs) t, ← eq_of_nnreal_lem_222 W h t, ← aux_eq_lem_9785 X V β]
  exact W.aux_sym_10435 _ 0 1 β 1 _ (by decide) h.1 h.2 hβ aux_lem_7422 h0
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem eq_of_nnreal_lem_537 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (t : ℝ≥0) (z x : W.X) :
    W.aux_decl_368 𝔭 (t • z) x = t * W.aux_decl_368 𝔭 z x := by
  simp only [aux_decl_368, W.aux_sym_1544 𝔭 t z _ h_step_13091, AuxNs4291.eq_of_nnreal_lem_418]
  ring

theorem dist_le_lem_170 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {x' x'' ω : W.X} (h : aux_sym_6129 x' ω ≤ aux_sym_6129 x'' ω)
    {δ : ℝ} (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * aux_sym_2804 ω + 4 * δ ^ 2 + 8 * W.aux_decl_368 𝔭 ω x' := by
  nlinarith [W.dist_le_lem_67 h_step_13091 x' x'' ω h,
    mul_le_mul_of_nonneg_right hδ (dist_nonneg : 0 ≤ aux_sym_2804 ω),
    pow_le_pow_left₀ dist_nonneg hδ 2]

structure AuxNs4827 (R : AuxNs6363) (𝔭 : aux_sym_360) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : auxDef_6683) (aux_sym_10236 aux_sym_10856 : ℕ → ℝ)
    (β : auxDef_283) : Prop where
  aux_sym_6269 : R.AuxNs131 X aux_sym_10236
  fld_2494 : R.AuxNs131 L aux_sym_10856
  aux_sym_5191 : ∀ i, Loc (Y i)
  exp : R.AuxNs408 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.AuxNs2649 L (β • X + (𝔭.aux_sym_199 ^ r) • Y)
  below : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i
  aux_sym_7269 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (aux_sym_10236 i) ≤ Real.exp (z 0 i)

variable {𝔭 : aux_sym_360} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : auxDef_6683} {aux_sym_10236 aux_sym_10856 : ℕ → ℝ}
  {β : auxDef_283}

theorem AuxNs4827.aux_decl_367 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.aux_sym_6269.1 () i, d.fld_2494.1 () i, d.aux_sym_5191 i]

theorem AuxNs4827.aux_lem_4200 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (hV : R.AuxNs131 V (z 0))
    (hi : R.AuxNs1655 V ![X, L, Y]) : R.AuxNs131 (V + β • X) (z 0) ∧ R.AuxNs1655 (V + β • X) ![X, L, Y] := by
  refine of_exp_lem_15 hV d.aux_decl_367 hi β 0 (aux_lem_31464 d.aux_sym_6269.aux_sym_277 ?_)
  filter_upwards [d.aux_sym_7269, tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  rw [le_div_iff₀ aux_sym_5952]
  push_cast at hi ⊢
  linarith

theorem AuxNs4827.aux_lem_10352 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (V : auxDef_6683) :
    R.AuxNs2649 (V + L) (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) := by
  rw [add_assoc]
  exact aux_lem_18041 V d.form

theorem AuxNs4827.aux_lem_18012 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (hl : W.auxDef_5240 𝔭 𝔖 r z)
    (hV : R.AuxNs131 V (z 0)) (hi : R.AuxNs1655 V ![X, L, Y]) :
    R.AuxNs131 (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) (z 0) := by
  obtain ⟨hs, hn⟩ := d.aux_lem_4200 hV hi
  refine (of_exp_lem_15 hs d.aux_decl_367 hn (𝔭.aux_sym_199 ^ r) 2 (aux_lem_31464 d.below ?_)).1
  filter_upwards [exp_le_lem_59 (aux_sym_7805 𝔭) fun α hα => (hl.2 α hα).2,
    tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi aux_sym_5952.le

private theorem aux_lem_24896 {A B : auxDef_6683} (hA : ∀ i, Loc (A i)) (hB : ∀ i, Loc (B i)) (i : ℕ) :
    Loc ((A + B) i) :=
  ((hA i).aux_sym_352 (hB i)).comp fun p : ℤ × ℤ => p.1 + p.2

theorem AuxNs4827.aux_sym_302 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) (hV : R.AuxNs131 V (z 0)) (hi : R.AuxNs1655 V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 + 8 * r * W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hs, hn⟩ := d.aux_lem_4200 hV hi
  have hS := d.aux_lem_18012 W hl hV hi
  have h_step_22745 : R.AuxNs131 (V + (1 : auxDef_283) • L) (z 0) := by
    rw [one_smul]
    exact aux_lem_16515 hS (aux_lem_24896 (fun i => hV.1 () i) fun i => d.fld_2494.1 () i)
      (d.aux_lem_10352 V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := .of_forall fun _ => one_ne_zero
  have hX : AuxStruct302 R ![X, V] := AuxStruct302.aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 0 d.aux_sym_6269))
  have hL : AuxStruct302 R ![L, V] := AuxStruct302.aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 1 d.fld_2494))
  have eA : W.ζ r (V + (1 : auxDef_283) • L) = W.ζ r (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) :=
    W.aux_sym_1419 _ _ _ (fun _ => ⟨_, h_step_22745⟩) (fun _ i => hS.1 () i) fun _ => by
      rw [one_smul]
      exact d.aux_lem_10352 V
  have aux_sym_9003 := eq_zero_of_nnreal_lem_11 W (of_eventually_filter_lem_25 hX d.exp d.ne hs) (α := 0) (γ := 1) (by decide) r r
  have aux_sym_6212 := eq_zero_of_nnreal_lem_11 W (of_eventually_filter_lem_25 hL aux_lem_7422 h1 h_step_22745) (α := 0) (γ := 1) (by decide) r r
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eA] at aux_sym_9003 aux_sym_6212
  have key := dist_le_lem_170 W h_step_13091 (aux_sym_9003.trans aux_sym_6212.symm).le
    (W.dist_le_of_exp_prod_lem h_step_13091 hc hl hs d.aux_sym_5191 (aux_lem_10201 (fun i => hs.1 () i) d.aux_decl_367 hn 2) d.below)
  rw [eq_of_eventually_filter_lem_20 W hX d.exp d.ne hs, ← eA, eq_of_eventually_filter_lem_20 W hL aux_lem_7422 h1 h_step_22745, W.eq_of_nnreal_lem_450 hV, W.eq_of_nnreal_lem_96 hV r,
    eq_of_nnreal_lem_537 W h_step_13091, NNReal.coe_natCast] at key
  rw [W.eq_of_nnreal_lem_96 hV r]
  have hz := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg R.n) W.fld_2002.le)
  exact key.trans_eq (by unfold aux_sym_619; linear_combination (32 * R.n * r + 64 * R.n ^ 2 : ℝ) * hz)

theorem eq_of_nnreal_lem_209 (h_step_13091 : 𝔭.AuxNs149 R) {V' : auxDef_6683} {v} (h : R.AuxNs212 ![V, X] ![v, aux_sym_10236])
    (h' : R.AuxNs212 ![V', X] ![v, aux_sym_10236]) (hs : R.AuxNs131 (V + β • X) v) (t : ℝ≥0) :
    W.aux_decl_368 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 h.1 h'.1 (h.aux_lem_15678 h')
  have e1 := hg (ρ := Unit) (fun _ _ y => y 0) (fun _ => ⟨v, h.aux_sym_10048 0⟩) fun p => top R.n 1 p.2
  have e2 := hg (ρ := Unit) (fun _ i y => y 0 + β i * y 1) (fun _ => ⟨v, hs⟩) fun p => top R.n t p.2
  calc W.aux_decl_368 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.aux_decl_368 𝔭 (g • W.ζ 1 V) (g • W.ζ t (V + β • X)) :=
        (congrArg₂ (W.aux_decl_368 𝔭) e1 e2).symm
    _ = _ := W.aux_eq_lem_4545 h_step_13091 g _ _

theorem dist_le_of_nnreal_lem_43 (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖) (hX : R.AuxNs131 X aux_sym_10236) (hL : R.AuxNs131 L aux_sym_10856)
    (hX' : aux_sym_10236 ∈ 𝔖) (hL' : aux_sym_10856 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (aux_sym_6589 : R.AuxNs2477 v) (hv' : v ∈ 𝔖)
    (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.AuxNs131 V v → R.AuxNs1655 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := by
    intro α i
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ e (t * √W.aux_sym_619) fun m => ?_
  obtain ⟨C, hC, hind, aux_sym_9549⟩ := aux_exists_lem_49 l (τ := Fin m) (w := fun _ => v) fun _ => aux_sym_6589
  have aux_sym_8599 := aux_sym_9549 (ρ := Unit) (fun _ _ y => y 0) (fun _ => aux_sym_10236) hX
  have aux_sym_9065 := aux_sym_9549 (ρ := Unit) (fun _ _ y => y 1) (fun _ => aux_sym_10856) hL
  have aux_sym_6232 := AuxStruct302.aux_lem_28384 aux_sym_8599
  have fL := AuxStruct302.aux_lem_28384 aux_sym_9065
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun k => only R.n t (.inr k), fun k => only R.n t (.inr k), aux_sym_6232, fL,
    hc _ _ aux_sym_8599 (Sum.forall.2 ⟨fun _ => hX', fun _ => hv'⟩),
    hc _ _ aux_sym_9065 (Sum.forall.2 ⟨fun _ => hL', fun _ => hv'⟩),
    eq_of_nnreal_lem_452 W aux_sym_6232 t _, eq_of_nnreal_lem_452 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W fL]
    rfl
  · rw [eq_of_nnreal_lem_452 W aux_sym_6232]
    exact (W.eq_of_nnreal_lem_450 (hC.aux_sym_10048 k) t).le
  · dsimp only
    rw [eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W aux_sym_6232]
    exact eq_zero_of_nnreal_lem_11 W aux_sym_6232 (by simpa using hk) t t
  · dsimp only
    rw [W.aux_eq_lem_10984 aux_sym_6232, W.aux_eq_lem_10984 fL, eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W fL, eq_of_nnreal_lem_452 W fL]
    exact h (C k) (hC.aux_sym_10048 k) (aux_lem_14241 (fun i => hC.1 k i) l fun i =>
      (hind i).comp (measurable_pi_apply k) measurable_id)

end aux_sym_4249.AuxNs1028.AuxNs2210
