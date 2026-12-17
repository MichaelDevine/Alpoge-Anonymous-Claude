module

public import Proofs.Measure.MeasurableMeasureFilterEq2
public import Proofs.Measure.MeasurableMeasureTendsto2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2210
open AuxNs6363 AuxStruct239

variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ]

def only [DecidableEq σ] (n : ℕ) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 := if p.1 = α then top n t p.2 else 0

theorem eq_of_nnreal_lem_452 [DecidableEq σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (only R.n t α) = W.ζ t (Z α) := W.eq_of_nnreal_lem_26 h α (top R.n t)

theorem mem_of_nnreal_lem_5 {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) : W.ζ t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, eq_of_nnreal_lem_452 W h t α⟩

theorem eq_zero_of_nnreal_lem_11 {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) {α γ : σ} (aux_sym_8036 : α ≠ γ) (s t : ℝ≥0) :
    aux_sym_6129 (W.ζ s (Z α)) (W.ζ t (Z γ)) = 0 := by
  classical
  rw [← eq_of_nnreal_lem_452 W h, ← eq_of_nnreal_lem_452 W h, W.sum_lem_44 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [only, hδ, aux_sym_8036]
  · simp [only, hδ]

theorem eq_of_nnreal_lem_222 {X Y : auxDef_6683} (h : AuxStruct302 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => top R.n t p.2) = W.ζ t X ⊞ W.ζ t Y := W.of_nnreal_lem_251 h _

theorem aux_eq_lem_9785 (X V : auxDef_6683) (β : auxDef_283) :
    Function.update ![X, V] 0 (β • ![X, V] 0 + (1 : auxDef_283) • ![X, V] 1) = ![V + β • X, V] := by
  funext a
  fin_cases a
  · simp [add_comm]
  · simp

theorem of_eventually_filter_lem_25 {X V : auxDef_6683} (h : AuxStruct302 R ![X, V]) {β : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.AuxNs131 (V + β • X) z) : AuxStruct302 R ![V + β • X, V] := by
  rw [← aux_eq_lem_9785]
  exact h.aux_sym_4519 zero_ne_one hβ h0 ⟨z, by simpa [add_comm] using hs⟩

theorem eq_of_eventually_filter_lem_20 {X V : auxDef_6683} (h : AuxStruct302 R ![X, V]) {β : auxDef_283} (hβ : R.AuxNs408 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) {z} (hs : R.AuxNs131 (V + β • X) z) (t : ℝ≥0) :
    (W.ζ t (V + β • X) ⊞ W.ζ t V : W.X) = W.ζ t X ⊞ W.ζ t V := by
  rw [← eq_of_nnreal_lem_222 W h, ← eq_of_nnreal_lem_222 W (of_eventually_filter_lem_25 h hβ h0 hs), ← aux_eq_lem_9785]
  exact W.aux_sym_10435 _ 0 1 β 1 _ zero_ne_one h.1 h.2 hβ (aux_lem_2524 1) h0 ⟨z, by simpa [add_comm] using hs⟩
    fun _ => le_rfl

theorem eq_of_nnreal_lem_537 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) (t : ℝ≥0) (z x : W.X) : W.aux_decl_368 𝔭 (t • z) x = t * W.aux_decl_368 𝔭 z x := by
  rw [aux_decl_368, aux_decl_368, W.aux_sym_1544 _ _ _ _ h_step_13091, AuxNs4291.eq_of_nnreal_lem_418, mul_sub]

theorem dist_le_lem_170 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {x' x'' ω : W.X} (h : aux_sym_6129 x' ω ≤ aux_sym_6129 x'' ω) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ≤ δ) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * δ * aux_sym_2804 ω + 4 * δ ^ 2 + 8 * W.aux_decl_368 𝔭 ω x' := by
  refine (W.dist_le_lem_67 h_step_13091 x' x'' ω h).trans ?_
  gcongr

structure AuxNs4827 (R : AuxNs6363) (𝔭 : aux_sym_360) (r : ℕ) (z : ℕ → ℕ → ℝ) (X L Y : auxDef_6683) (aux_sym_10236 aux_sym_10856 : ℕ → ℝ) (β : auxDef_283) : Prop where
  aux_sym_6269 : R.AuxNs131 X aux_sym_10236
  fld_2494 : R.AuxNs131 L aux_sym_10856
  aux_sym_5191 : ∀ i, Loc (Y i)
  exp : R.AuxNs408 β
  ne : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0
  form : R.AuxNs2649 L (β • X + (𝔭.aux_sym_199 ^ r) • Y)
  below : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i
  aux_sym_7269 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (aux_sym_10236 i) ≤ Real.exp (z 0 i)

variable {𝔭 : aux_sym_360} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : auxDef_6683} {aux_sym_10236 aux_sym_10856 : ℕ → ℝ} {β : auxDef_283}

theorem AuxNs4827.aux_decl_367 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (α i) : Loc (![X, L, Y] α i) := by
  fin_cases α
  exacts [d.aux_sym_6269.1 () i, d.fld_2494.1 () i, d.aux_sym_5191 i]

theorem AuxNs4827.aux_lem_4200 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (hV : R.AuxNs131 V (z 0))
    (hi : R.AuxNs1655 V ![X, L, Y]) : R.AuxNs131 (V + β • X) (z 0) ∧ R.AuxNs1655 (V + β • X) ![X, L, Y] := by
  refine of_exp_lem_15 hV d.aux_decl_367 hi β 0 (aux_lem_31464 d.aux_sym_6269.aux_sym_277 ?_)
  filter_upwards [d.aux_sym_7269, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  rw [le_div_iff₀ aux_sym_5952]
  push_cast at hi
  linarith

theorem AuxNs4827.aux_lem_10352 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (V : auxDef_6683) :
    R.AuxNs2649 (V + L) (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) := by
  rw [add_assoc]
  exact aux_lem_18041 V d.form

theorem AuxNs4827.aux_lem_18012 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (hl : W.auxDef_5240 𝔭 𝔖 r z) (hV : R.AuxNs131 V (z 0))
    (hi : R.AuxNs1655 V ![X, L, Y]) : R.AuxNs131 (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) (z 0) := by
  obtain ⟨hW, hi'⟩ := d.aux_lem_4200 hV hi
  refine (of_exp_lem_15 hW d.aux_decl_367 hi' _ 2 (aux_lem_31464 d.below ?_)).1
  filter_upwards [exp_le_lem_59 (aux_sym_7805 𝔭) fun α hα => (hl.2 α hα).2, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hi aux_sym_5952.le

theorem AuxNs4827.aux_sym_302 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β) (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) (hV : R.AuxNs131 V (z 0)) (hi : R.AuxNs1655 V ![X, L, Y]) :
    dist (W.ν 𝔭 (W.ζ r X ⊞ W.ζ r V)) (W.ν 𝔭 (W.ζ r L ⊞ W.ζ r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 + 8 * r * W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  obtain ⟨hW, hi'⟩ := d.aux_lem_4200 hV hi
  have hsum := d.aux_lem_18012 W hl hV hi
  have h_step_24667 : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).aux_sym_352 (d.fld_2494.1 () i)).comp fun c => c.1 + c.2
  have h_step_22745 : R.AuxNs131 (V + (1 : auxDef_283) • L) (z 0) := by
    rw [one_smul]
    exact aux_lem_16515 hsum h_step_24667 (d.aux_lem_10352 V).symm
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have aux_sym_6232 : AuxStruct302 R ![X, V] := .aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 0 d.aux_sym_6269))
  have fL : AuxStruct302 R ![L, V] := .aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 1 d.fld_2494))
  have h5 := W.dist_le_of_exp_prod_lem h_step_13091 hc hl hW d.aux_sym_5191 (aux_lem_10201 (hW.1 ()) d.aux_decl_367 hi' 2) d.below
  have e : W.ζ r (V + β • X + (𝔭.aux_sym_199 ^ r) • Y) = W.ζ r (V + (1 : auxDef_283) • L) := by
    rw [one_smul]
    exact W.aux_sym_1419 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_step_24667) fun _ => (d.aux_lem_10352 V).symm
  rw [e] at h5
  have p₁ : aux_sym_6129 (W.ζ r (V + β • X)) (W.ζ r V) = 0 := eq_zero_of_nnreal_lem_11 W (of_eventually_filter_lem_25 aux_sym_6232 d.exp d.ne hW) zero_ne_one r r
  have p₂ : aux_sym_6129 (W.ζ r (V + (1 : auxDef_283) • L)) (W.ζ r V) = 0 :=
    eq_zero_of_nnreal_lem_11 W (of_eventually_filter_lem_25 fL (aux_lem_2524 1) h1 h_step_22745) zero_ne_one r r
  have h4 := dist_le_lem_170 W h_step_13091 (p₁.trans p₂.symm).le h5
  rw [eq_of_eventually_filter_lem_20 W aux_sym_6232 d.exp d.ne hW, eq_of_eventually_filter_lem_20 W fL (β := 1) (aux_lem_2524 1) h1 h_step_22745, W.eq_of_nnreal_lem_450 hV] at h4
  refine h4.trans_eq ?_
  have hz : √W.aux_sym_619 ^ 2 = W.aux_sym_619 := Real.sq_sqrt (mul_nonneg R.n.cast_nonneg W.fld_2002.le)
  rw [W.eq_of_nnreal_lem_96 hV r, eq_of_nnreal_lem_537 W h_step_13091, NNReal.coe_natCast]
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz

theorem eq_of_nnreal_lem_209 (h_step_13091 : 𝔭.AuxNs149 R) {V' : auxDef_6683} {v} (h : R.AuxNs212 ![V, X] ![v, aux_sym_10236]) (h' : R.AuxNs212 ![V', X] ![v, aux_sym_10236])
    (hs : R.AuxNs131 (V + β • X) v) (t : ℝ≥0) :
    W.aux_decl_368 𝔭 (W.ζ 1 V') (W.ζ t (V' + β • X)) = W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ t (V + β • X)) := by
  obtain ⟨g, hg⟩ := W.aux_decl_130 h.1 h'.1 (h.aux_lem_15678 h')
  have e₁ : g • W.ζ 1 V = W.ζ 1 V' := hg (fun (_ : Unit) _ x => x 0) (fun _ => ⟨v, h.aux_sym_10048 0⟩) _
  have e₂ : g • W.ζ t (V + β • X) = W.ζ t (V' + β • X) :=
    hg (fun (_ : Unit) i x => x 0 + β i * x 1) (fun _ => ⟨v, hs⟩) _
  rw [← e₁, ← e₂, W.aux_eq_lem_4545 h_step_13091]

theorem dist_le_of_nnreal_lem_43 (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖) (hX : R.AuxNs131 X aux_sym_10236) (hL : R.AuxNs131 L aux_sym_10856)
    (hX' : aux_sym_10236 ∈ 𝔖) (hL' : aux_sym_10856 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (aux_sym_6589 : R.AuxNs2477 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.AuxNs131 V v → R.AuxNs1655 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.ζ t X ⊞ W.ζ t V)) (W.ν 𝔭 (W.ζ t L ⊞ W.ζ t V)) ≤ e) :
    dist (W.ν 𝔭 (W.ζ t X)) (W.ν 𝔭 (W.ζ t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ e (t * √W.aux_sym_619) fun m => ?_
  obtain ⟨V, hV, hi, h_step_36678⟩ := aux_exists_lem_49 l (w := fun _ : Fin m => v) fun _ => aux_sym_6589
  have aux_sym_8599 : R.AuxNs212 (Sum.elim (fun _ : Unit => X) V) _ := h_step_36678 (fun _ _ x => x 0) _ hX
  have aux_sym_9065 : R.AuxNs212 (Sum.elim (fun _ : Unit => L) V) _ := h_step_36678 (fun _ _ x => x 1) _ hL
  have aux_sym_6232 := AuxStruct302.aux_lem_28384 aux_sym_8599
  have fL := AuxStruct302.aux_lem_28384 aux_sym_9065
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, only R.n t (.inl ()), only R.n t (.inl ()),
    fun l => only R.n t (.inr l), fun l => only R.n t (.inr l), aux_sym_6232, fL,
    hc _ _ aux_sym_8599 (by rintro (_ | _) <;> assumption), hc _ _ aux_sym_9065 (by rintro (_ | _) <;> assumption),
    eq_of_nnreal_lem_452 W aux_sym_6232 t _, eq_of_nnreal_lem_452 W fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W fL]
    rfl
  · rw [eq_of_nnreal_lem_452 W aux_sym_6232]
    exact (W.eq_of_nnreal_lem_450 (hV.aux_sym_10048 k) t).le
  · simp only [eq_of_nnreal_lem_452 W aux_sym_6232]
    exact eq_zero_of_nnreal_lem_11 W aux_sym_6232 (Sum.inr_injective.ne hk) t t
  · rw [W.aux_eq_lem_10984 aux_sym_6232, W.aux_eq_lem_10984 fL, eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W aux_sym_6232, eq_of_nnreal_lem_452 W fL, eq_of_nnreal_lem_452 W fL]
    exact h (V k) (hV.aux_sym_10048 k) (aux_lem_14241 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

end aux_sym_4249.AuxNs1028.AuxNs2210
