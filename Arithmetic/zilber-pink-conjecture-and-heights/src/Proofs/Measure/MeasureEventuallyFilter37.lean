module

public import Proofs.Measure.MeasureMatrixFilter24
public import Proofs.Measure.MeasurableMeasureTendstoLe4
public import Proofs.Measure.MeasureMatrixEventuallyEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs811
open AuxNs6363 AuxStruct239 AuxNs2210

variable {R : AuxNs6363} (W : AuxStruct239 R) {σ : Type} [Fintype σ] (o : Fin R.n)

def nnrealDef_123 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then aux_sym_10420 o t p.2 else 0

theorem eq_of_nnreal_lem_196 [DecidableEq σ] {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (nnrealDef_123 o t α) = W.aux_sym_10063 o t (Z α) :=
  W.eq_of_nnreal_lem_26 h α (aux_sym_10420 o t)

theorem eq_zero_of_nnreal_lem_32 {Z : σ → auxDef_6683} (h : AuxStruct302 R Z) {α γ : σ} (aux_sym_8036 : α ≠ γ) (s t : ℝ≥0) :
    aux_sym_6129 (W.aux_sym_10063 o s (Z α)) (W.aux_sym_10063 o t (Z γ)) = 0 := by
  classical
  rw [← eq_of_nnreal_lem_196 W o h s α, ← eq_of_nnreal_lem_196 W o h t γ, W.sum_lem_44 h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α <;> simp [nnrealDef_123, hδ, aux_sym_8036]

theorem eq_of_nnreal_lem_457 {X Y : auxDef_6683} (h : AuxStruct302 R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => aux_sym_10420 o t p.2) = W.aux_sym_10063 o t X ⊞ W.aux_sym_10063 o t Y :=
  W.of_nnreal_lem_251 h _

theorem eq_of_nnreal_lem_212 {X V : auxDef_6683} (h : AuxStruct302 R ![X, V]) {z}
    (hs : R.AuxNs131 (V + (1 : auxDef_283) • X) z) (t : ℝ≥0) :
    (W.aux_sym_10063 o t (V + (1 : auxDef_283) • X) ⊞ W.aux_sym_10063 o t V : W.X) = W.aux_sym_10063 o t X ⊞ W.aux_sym_10063 o t V := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := .of_forall fun _ => one_ne_zero
  rw [← eq_of_nnreal_lem_457 W o h, ← eq_of_nnreal_lem_457 W o (of_eventually_filter_lem_25 h (β := 1) (aux_lem_2524 1) h1 hs),
    ← aux_eq_lem_9785]
  exact W.aux_sym_10435 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (aux_lem_2524 1) (aux_lem_2524 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl

theorem aux_le_lem_4448 : 0 ≤ W.aux_sym_619 :=
  mul_nonneg (Nat.cast_nonneg _) W.fld_2002.le

variable {𝔭 : aux_sym_360} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : auxDef_6683} {aux_sym_10236 aux_sym_10856 : ℕ → ℝ}

theorem dist_le_lem_328 (d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 1) (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖)
    (hl : W.auxDef_5240 𝔭 𝔖 r z) (hV : R.AuxNs131 V (z 0)) (hi : R.AuxNs1655 V ![X, L, Y])
    (hcd : W.aux_decl_368 𝔭 (W.aux_sym_10063 o r V) (W.aux_sym_10063 o r (V + (1 : auxDef_283) • X)) = 0) :
    dist (W.ν 𝔭 (W.aux_sym_10063 o r X ⊞ W.aux_sym_10063 o r V)) (W.ν 𝔭 (W.aux_sym_10063 o r L ⊞ W.aux_sym_10063 o r V)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 := by
  obtain ⟨hW, hi'⟩ := d.aux_lem_4200 hV hi
  have hsum := d.aux_lem_18012 W hl hV hi
  have h_step_24667 : ∀ i, Loc ((V + L) i) := fun i =>
    ((hV.1 () i).aux_sym_352 (d.fld_2494.1 () i)).comp fun c => c.1 + c.2
  have h_step_22745 : R.AuxNs131 (V + (1 : auxDef_283) • L) (z 0) := by
    rw [one_smul]
    exact aux_lem_16515 hsum h_step_24667 (d.aux_lem_10352 V).symm
  have aux_sym_6232 : AuxStruct302 R ![X, V] := .aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 0 d.aux_sym_6269))
  have fL : AuxStruct302 R ![L, V] := .aux_lem_28384 (aux_lem_20338 (aux_lem_10028 hV d.aux_decl_367 hi 1 d.fld_2494))
  have hloc := W.dist_le_of_exp_prod_lem_2 (o := o) h_step_13091 hc hl hW d.aux_sym_5191
    (aux_lem_10201 (hW.1 ()) d.aux_decl_367 hi' 2) d.below
  have e : W.aux_sym_10063 o r (V + (1 : auxDef_283) • X + (𝔭.aux_sym_199 ^ r) • Y) = W.aux_sym_10063 o r (V + L) :=
    W.aux_sym_1419 _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => h_step_24667) fun _ => (d.aux_lem_10352 V).symm
  rw [e, ← one_smul auxDef_283 L] at hloc
  have key := dist_le_lem_170 W h_step_13091
    ((eq_zero_of_nnreal_lem_32 W o (of_eventually_filter_lem_25 aux_sym_6232 d.exp d.ne hW) zero_ne_one r r).trans
    (eq_zero_of_nnreal_lem_32 W o (of_eventually_filter_lem_25 fL (β := 1) (aux_lem_2524 1) (.of_forall fun _ => one_ne_zero) h_step_22745)
      zero_ne_one r r).symm).le hloc
  dsimp at key
  rw [eq_of_nnreal_lem_212 W o aux_sym_6232 hW, eq_of_nnreal_lem_212 W o fL h_step_22745, hcd, mul_zero, add_zero] at key
  have hN := W.le_of_nnreal_lem_123 (o := o) hV r
  rw [NNReal.coe_natCast] at hN
  have ho : ((o : ℕ) : ℝ) ≤ R.n := by exact_mod_cast o.2.le
  have hs : √W.aux_sym_619 ^ 2 = W.aux_sym_619 := Real.sq_sqrt (aux_le_lem_4448 W)
  refine key.trans ?_
  calc _ ≤ 8 * (4 * (o : ℕ) * √W.aux_sym_619) * (r * √W.aux_sym_619) + 4 * (4 * (o : ℕ) * √W.aux_sym_619) ^ 2 := by
        gcongr
    _ = (32 * (o : ℕ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * W.aux_sym_619 := by
        linear_combination (32 * ((o : ℕ) : ℝ) * r + 64 * ((o : ℕ) : ℝ) ^ 2) * hs
    _ ≤ _ := mul_le_mul_of_nonneg_right (by gcongr) (aux_le_lem_4448 W)

theorem dist_le_of_nnreal_lem_82 (h_step_13091 : 𝔭.AuxNs149 R) (hc : W.auxDef_6635 𝔭 𝔖) (hX : R.AuxNs131 X aux_sym_10236)
    (hL : R.AuxNs131 L aux_sym_10856) (hX' : aux_sym_10236 ∈ 𝔖) (hL' : aux_sym_10856 ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v}
    (aux_sym_6589 : R.AuxNs2477 v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.AuxNs131 V v → R.AuxNs1655 V ![X, L, Y] →
      dist (W.ν 𝔭 (W.aux_sym_10063 o t X ⊞ W.aux_sym_10063 o t V)) (W.ν 𝔭 (W.aux_sym_10063 o t L ⊞ W.aux_sym_10063 o t V)) ≤ e) :
    dist (W.ν 𝔭 (W.aux_sym_10063 o t X)) (W.ν 𝔭 (W.aux_sym_10063 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.dist_le_of_nnreal_lem_24 h_step_13091 _ _ e (t * √W.aux_sym_619) fun m => ?_
  obtain ⟨V, hV, hi, h_step_36678⟩ := aux_exists_lem_49 l (w := fun _ : Fin m => v) fun _ => aux_sym_6589
  have aux_sym_8599 : R.AuxNs212 (Sum.elim (fun _ : Unit => X) V) _ := h_step_36678 (fun _ _ x => x 0) _ hX
  have aux_sym_9065 : R.AuxNs212 (Sum.elim (fun _ : Unit => L) V) _ := h_step_36678 (fun _ _ x => x 1) _ hL
  have aux_sym_6232 := AuxStruct302.aux_lem_28384 aux_sym_8599
  have fL := AuxStruct302.aux_lem_28384 aux_sym_9065
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, nnrealDef_123 o t (.inl ()), nnrealDef_123 o t (.inl ()),
    fun k => nnrealDef_123 o t (.inr k), fun k => nnrealDef_123 o t (.inr k), aux_sym_6232, fL,
    hc _ _ aux_sym_8599 (by rintro (_ | _) <;> assumption), hc _ _ aux_sym_9065 (by rintro (_ | _) <;> assumption),
    eq_of_nnreal_lem_196 W o aux_sym_6232 t _, eq_of_nnreal_lem_196 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_,
    fun k => ?_⟩
  · simp only [eq_of_nnreal_lem_196 W o aux_sym_6232, eq_of_nnreal_lem_196 W o fL]
    rfl
  · rw [eq_of_nnreal_lem_196 W o aux_sym_6232]
    exact W.le_of_nnreal_lem_123 (hV.aux_sym_10048 k) t
  · simp only [eq_of_nnreal_lem_196 W o aux_sym_6232]
    exact eq_zero_of_nnreal_lem_32 W o aux_sym_6232 (Sum.inr_injective.ne hk) t t
  · simp only [W.aux_eq_lem_10984 aux_sym_6232, W.aux_eq_lem_10984 fL, eq_of_nnreal_lem_196 W o aux_sym_6232, eq_of_nnreal_lem_196 W o fL]
    exact h (V k) (hV.aux_sym_10048 k) (aux_lem_14241 (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)

theorem aux_sym_714 {z : ℕ → ℝ} (h : AuxStruct14 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

theorem of_eventually_filter_lem_41 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i)
    (hg : W.aux_sym_8606 𝔖 P) {z} (hz : AuxStruct14 R 𝔖 z) (hs : R.AuxNs2477 z) (r : ℕ) :
    W.auxDef_5240 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * aux_decl_713 R i := by
  refine ⟨fun α _ => ⟨hz _, aux_lem_4818 hs _⟩, fun α hα => ?_⟩
  have e : ∀ i, 1 ≤ R.J i → Real.exp (z i + (r + 1 - α : ℕ) * aux_decl_713 R i) =
      2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * aux_decl_713 R i) := fun i aux_sym_5952 => by
    rw [← exp_eq_lem_8 aux_sym_5952, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) ?_, ?_⟩
  · filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
    exact (e i aux_sym_5952).ge
  · filter_upwards [hP, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hPi aux_sym_5952
    have hm : ((aux_sym_360.fin P).aux_sym_199 i : ℝ) = P i := by simp [aux_sym_360.aux_sym_199]
    have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.aux_lem_5941 hPi aux_sym_5952).2.2.2
    rw [e i aux_sym_5952, hm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hJ2 : R.J i ≤ R.J i ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hle (zero_le_one.trans aux_sym_5952),
      mul_le_mul_of_nonneg_right hJ2 (Nat.cast_nonneg (α := ℝ) (R.P₀ i))]

theorem eventually_filter_le_lem_31 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * aux_decl_713 R i) := by
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by
    nlinarith [mul_le_mul_of_nonneg_left (aux_le_lem_513 aux_sym_5952) (sq_nonneg (R.J i))]
  rw [Real.exp_add, Real.exp_nat_mul, exp_eq_lem_8 aux_sym_5952, mul_comm (Real.exp _)]
  gcongr
  exact h2.trans (le_self_pow₀ (aux_le_lem_4897 aux_sym_5952) (by omega))

theorem aux_lem_3800 {P : ℕ → ℕ} {x} {X₂ : auxDef_6683} (h : R.AuxNs131 X x)
    (h₂ : R.AuxNs131 X₂ x) (hc : R.aux_decl_141 (fun i => P i ^ r) X X₂) :
    AuxNs4827 R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * aux_decl_713 R i) X X₂
      (aux_decl_310 (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, aux_lem_25790 _ (h.1 ()) (h₂.1 ()), aux_lem_2524 1, .of_forall fun _ => one_ne_zero,
    ?_, of_eventually_filter_lem_27 _ h h₂ ?_, ?_⟩
  · rw [one_smul]
    convert aux_lem_7995 hc using 3
    funext i
    simp [aux_sym_360.aux_sym_199]
  · filter_upwards [eventually_filter_le_lem_31 (R := R) x (k := r + 1 - r) (by omega),
      tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
    rw [le_div_iff₀ (by linarith)]
    linarith
  · filter_upwards [eventually_filter_le_lem_31 (R := R) x (k := r + 1 - 0) (by omega),
      tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi aux_sym_5952
    have := mul_pos (show 0 < R.J i by linarith) (Real.exp_pos (x i))
    simp only [Pi.one_apply, Int.cast_one, abs_one, mul_one]
    linarith

theorem dist_le_of_eventually_filter_lem_9 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i)
    (hg : W.aux_sym_8606 𝔖 P) {x} (hx : AuxStruct14 R 𝔖 x) {X₂ : auxDef_6683} (h : R.AuxNs131 X x)
    (h₂ : R.AuxNs131 X₂ x) (r : ℕ) (hc : R.aux_decl_141 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.aux_sym_10063 o r X)) (W.ν (.fin P) (W.aux_sym_10063 o r X₂)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 := by
  have hl := of_eventually_filter_lem_41 W hP hg hx (h.2.1 ()) r
  have d := aux_lem_3800 (P := P) (r := r) h h₂ hc
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 := mul_nonneg (by positivity) (aux_le_lem_4448 W)
  obtain ⟨h_step_18726, h_step_45645⟩ := hl.1 0 r.zero_le
  refine (Real.le_sqrt dist_nonneg h0).1 <| dist_le_of_nnreal_lem_82 W o (of_eventually_filter_lem_12 hP) hg.1 h h₂
    (aux_sym_714 hx) (aux_sym_714 hx) d.aux_sym_5191 h_step_45645 h_step_18726 r fun V hV hi => Real.le_sqrt_of_sq_le ?_
  have aux_sym_3048 : R.AuxNs212 ![V, X] _ := aux_lem_10028 hV d.aux_decl_367 hi 0 h
  have aux_sym_425 : AuxStruct302 R ![V + (1 : auxDef_283) • X, V] :=
    of_eventually_filter_lem_25 (.aux_lem_28384 (aux_lem_20338 aux_sym_3048)) d.exp d.ne (d.aux_lem_4200 hV hi).1
  rw [one_smul] at aux_sym_425
  have clean := hg.2.1 _ _ aux_sym_3048 (Fin.forall_fin_two.2 ⟨h_step_18726, aux_sym_714 hx⟩)
    (d.aux_sym_7269.mono fun i hi => by simpa using hi)
  refine dist_le_lem_328 W o d (of_eventually_filter_lem_12 hP) hg.1 hl hV hi ?_
  rw [one_smul]
  exact clean _ (W.mem_of_nnreal_lem (o := o) aux_sym_425 r 0) _ (W.mem_of_nnreal_lem (o := o) aux_sym_425 r 1)
end aux_sym_4249.AuxNs1028.AuxNs811
