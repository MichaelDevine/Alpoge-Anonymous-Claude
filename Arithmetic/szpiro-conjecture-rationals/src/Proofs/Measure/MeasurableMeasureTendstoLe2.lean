module

public import Proofs.Measure.MeasurableMeasureFilterEq2
import Proofs.Measure.MeasureEventuallyFilterEq4

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

open AuxNs6363 AuxNs2210

private theorem aux_le_lem_4394 (n r : ℕ) : 0 ≤ aux_decl_401 n r := Real.sqrt_nonneg _

private theorem aux_eq_lem_3620 (n : ℕ) {r : ℕ} (hr : 0 < r) : (aux_decl_401 n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, aux_decl_401, Real.sq_sqrt (by positivity)]
  field_simp

private theorem aux_le_lem_690 (n r : ℕ) : aux_decl_401 n r ≤ auxDef_7463 n r := by
  have h0 := aux_le_lem_4394 n r
  have h : aux_decl_401 n r ≤ √(8 * aux_decl_401 n r + 4 * aux_decl_401 n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [auxDef_7463]
  linarith

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

private theorem aux_le_lem_4448 : 0 ≤ W.aux_sym_619 := mul_nonneg R.n.cast_nonneg W.fld_2002.le

theorem dist_le_of_eventually_filter_lem_3 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hl : W.auxDef_5240 𝔭 𝔖 r z) {X L Y V : auxDef_6683}
    {aux_sym_10236 aux_sym_10856} (hX : R.AuxNs131 X aux_sym_10236) (hL : R.AuxNs131 L aux_sym_10856) (hX' : aux_sym_10236 ∈ 𝔖) (hL' : aux_sym_10856 ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : auxDef_283} (hβ : R.AuxNs408 β) (h_step_45916 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_step_36575 : R.AuxNs2649 L (β • X + (𝔭.aux_sym_199 ^ r) • Y)) (hb : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i)
    (h_step_34892 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (aux_sym_10236 i) ≤ Real.exp (z 0 i))
    (hV : R.AuxNs131 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) aux_sym_7730) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 + 8 * r * W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β := ⟨hX, hL, hY, hβ, h_step_45916, h_step_36575, hb, h_step_34892⟩
  have hi' : R.AuxNs1655 V ![X, L, Y] := aux_lem_14241 (hV.1 ()) d.aux_decl_367 fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 + 8 * r * W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.aux_le_lem_4448
    have := W.aux_le_lem_5689 h_step_13091 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (dist_le_of_nnreal_lem_43 W h_step_13091 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← eq_of_nnreal_lem_209 W h_step_13091 (X := X) (aux_lem_10028 hV d.aux_decl_367 hi' 0 hX) (aux_lem_10028 hV' d.aux_decl_367 hi'' 0 hX)
    (d.aux_lem_4200 hV hi').1]
  exact d.aux_sym_302 W h_step_13091 hc hl hV' hi''

def AuxStruct14 (R : AuxNs6363) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem AuxStruct14.aux_sym_208 {𝔖} {z : ℕ → ℝ} (h : AuxStruct14 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem of_eventually_filter_lem_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P)
    {z} (hz : AuxStruct14 R 𝔖 z) (hs : R.AuxNs2477 z) (r : ℕ) :
    W.auxDef_5240 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * aux_decl_713 R i := by
  refine ⟨fun α _ => ⟨hz _, aux_lem_4818 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * aux_decl_713 R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * aux_decl_713 R i) := by
    filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
    rw [← exp_eq_lem_8 aux_sym_5952, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi hPi aux_sym_5952
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.aux_lem_5941 hPi aux_sym_5952).2.2.2
  calc R.J i * ((aux_sym_360.fin P).aux_sym_199 i : ℝ) = R.J i * P i := by simp [aux_sym_360.aux_sym_199]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ aux_sym_5952 two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem eventually_filter_le_lem_31 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * aux_decl_713 R i) := by
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
  rw [Real.exp_add, Real.exp_nat_mul, exp_eq_lem_8 aux_sym_5952, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (aux_le_lem_4897 aux_sym_5952) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ aux_sym_5952 two_ne_zero, aux_le_lem_513 aux_sym_5952]

theorem dist_le_of_eventually_filter_lem_5 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P) {z}
    (hz : AuxStruct14 R 𝔖 z) {X X₂ : auxDef_6683} (h : R.AuxNs131 X z) (h₂ : R.AuxNs131 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.aux_decl_141 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ aux_decl_401 R.n r * r * √W.aux_sym_619 := by
  have hl := W.of_eventually_filter_lem_41 hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have aux_sym_4378 := aux_lem_25790 Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, aux_decl_310 Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, aux_sym_4378 i]
  obtain ⟨V, hV, hi⟩ := aux_sym_2695 l (hl.1 0 r.zero_le).2
  have h_step_34892 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * aux_decl_713 R i) := by
    filter_upwards [eventually_filter_le_lem_31 (R := R) z (k := r + 1 - 0) (by omega), AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
    linarith [mul_pos aux_sym_5952 (Real.exp_pos (z i))]
  have d : AuxNs4827 R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * aux_decl_713 R i) X X₂ (aux_decl_310 Q X X₂) z z 1 := by
    refine ⟨h, h₂, aux_sym_4378, aux_lem_2524 1, Eventually.of_forall fun _ => one_ne_zero, ?_, of_eventually_filter_lem_27 Q h h₂ ?_, ?_⟩
    · have e : (aux_sym_360.fin P).aux_sym_199 ^ r = aux_sym_2745 Q := funext fun i => by simp [aux_sym_360.aux_sym_199, Q]
      rw [one_smul, e]
      exact aux_lem_7995 hc
    · filter_upwards [eventually_filter_le_lem_31 (R := R) z (k := r + 1 - r) (by omega), AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
      rw [le_div_iff₀ aux_sym_5952]
      linarith
    · simpa using h_step_34892
  have aux_sym_10106 := W.dist_le_of_eventually_filter_lem_3 (of_eventually_filter_lem_12 hP) hg.1 hl h h₂ hz.aux_sym_208 hz.aux_sym_208 aux_sym_4378 d.exp d.ne d.form d.below d.aux_sym_7269 hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.AuxNs1655 V ![X, X₂, aux_decl_310 Q X X₂] := aux_lem_14241 (hV.1 ()) l hi
  have aux_sym_3048 : R.AuxNs212 ![V, X] _ := aux_lem_10028 hV l hi' 0 h
  have aux_sym_425 : AuxStruct302 R ![V + (1 : auxDef_283) • X, V] :=
    of_eventually_filter_lem_25 (.aux_lem_28384 (aux_lem_20338 aux_sym_3048)) d.exp d.ne (d.aux_lem_4200 hV hi').1
  rw [one_smul] at aux_sym_425 aux_sym_10106
  have clean : W.AuxNs259 (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ aux_sym_3048 (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.aux_sym_208⟩) h_step_34892
  have hcd : W.aux_decl_368 (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (mem_of_nnreal_lem_5 W aux_sym_425 r 0) _ (mem_of_nnreal_lem_5 W aux_sym_425 1 1)
  rw [hcd, mul_zero, add_zero, ← aux_eq_lem_3620 R.n hr, ← Real.sq_sqrt W.aux_le_lem_4448, ← mul_pow] at aux_sym_10106
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (aux_le_lem_4394 _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 aux_sym_10106

private theorem dist_le_of_eventually_filter_lem_6 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P) {x y}
    (hx : AuxStruct14 R 𝔖 x) (hy : AuxStruct14 R 𝔖 y) {X X' Y : auxDef_6683} (h : R.AuxNs212 ![X, Y] ![x, y])
    (h' : R.AuxNs212 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.aux_decl_141 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * aux_decl_401 R.n r + 4 * aux_decl_401 R.n r ^ 2) * r * √W.aux_sym_619 := by
  have aux_sym_425 := AuxStruct302.aux_lem_28384 h
  have p : aux_sym_6129 (W.ζ r X) (W.ζ r Y) = 0 := eq_zero_of_nnreal_lem_11 W aux_sym_425 zero_ne_one r r
  have p' : aux_sym_6129 (W.ζ r X') (W.ζ r Y) = 0 := eq_zero_of_nnreal_lem_11 W (.aux_lem_28384 h') zero_ne_one r r
  have hcd : W.aux_decl_368 (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.aux_sym_208, hy.aux_sym_208⟩) _ (mem_of_nnreal_lem_5 W aux_sym_425 r 0) _ (mem_of_nnreal_lem_5 W aux_sym_425 r 1)
  have h4 := dist_le_lem_170 W (of_eventually_filter_lem_12 hP) (p.trans p'.symm).le (W.dist_le_of_eventually_filter_lem_5 hP hg hx (h.aux_sym_10048 0) (h'.aux_sym_10048 0) hr hc)
  rw [hcd, show aux_sym_2804 (W.ζ r Y) = _ from W.eq_of_nnreal_lem_450 (h.aux_sym_10048 1) r, NNReal.coe_natCast] at h4
  have h0 := aux_le_lem_4394 R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem dist_le_of_eventually_filter_lem_7 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P) {x y}
    (hx : AuxStruct14 R 𝔖 x) (hy : AuxStruct14 R 𝔖 y) {X Y X₂ Y₂ : auxDef_6683} (h : R.AuxNs212 ![X, Y] ![x, y])
    (h₂ : R.AuxNs212 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.aux_decl_141 (fun i => P i ^ r) X X₂)
    (hY : R.aux_decl_141 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ auxDef_7463 R.n r * r * √W.aux_sym_619 := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := exists_of_eventually_filter_lem h h₂ _ (eventually_filter_le_lem_111 hP (h.2.1 0) r) hX
  have s₁ := W.dist_le_of_eventually_filter_lem_6 hP hg hx hy h c₁ hr e₁
  have s₂ := W.dist_le_of_eventually_filter_lem_6 hP hg hy hx (aux_lem_20338 c₁) (aux_lem_20338 c₂) hr hY
  have s₃ := W.dist_le_of_eventually_filter_lem_6 hP hg hx hy c₂ h₂ hr e₂
  rw [AuxNs4291.aux_sym_7494 (W.ζ r Y), AuxNs4291.aux_sym_7494 (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [auxDef_7463]
  ring

theorem dist_nnreal_le_of_eventually_lem {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg : W.aux_sym_8606 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, AuxStruct14 R 𝔖 (z α) ∧ 0 < R.aux_decl_53 (z α))
    {Z Z₂ : σ → auxDef_6683} (h : R.AuxNs212 Z z) (h₂ : R.AuxNs212 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.aux_decl_141 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ auxDef_7463 R.n r * r * √W.aux_sym_619 := by
  have scale : ∀ {Z : σ → auxDef_6683}, AuxStruct302 R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun aux_sym_5944 => by
    rw [← W.eq_of_nnreal_lem_186 aux_sym_5944]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have aux_sym_425 := AuxStruct302.aux_lem_28384 h
  have h_step_14361 := AuxStruct302.aux_lem_28384 h₂
  rw [scale aux_sym_425, scale h_step_14361]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((aux_le_lem_4394 _ _).trans (aux_le_lem_690 _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.aux_eq_lem_7845 aux_sym_425 e, ← W.aux_eq_lem_7845 h_step_14361 e]
    refine (W.dist_le_of_eventually_filter_lem_5 hP hg (hz (e ())).1 (h.aux_sym_10048 _) (h₂.aux_sym_10048 _) hr (hc _)).trans ?_
    gcongr
    exact aux_le_lem_690 _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.AuxNs212 (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.AuxNs212 (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.aux_eq_lem_7845 aux_sym_425 e, ← W.aux_eq_lem_7845 h_step_14361 e]
    rw [pair, pair] at c c₂
    rw [pair, pair, eq_of_nnreal_lem_222 W (.aux_lem_28384 c), eq_of_nnreal_lem_222 W (.aux_lem_28384 c₂)]
    exact W.dist_le_of_eventually_filter_lem_7 hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end AuxStruct239
theorem tendsto_nhds_lem_172 (n : ℕ) : Tendsto (auxDef_7463 n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (aux_decl_401 n) atTop (𝓝 0) := by
    unfold aux_decl_401
    simpa using inner.sqrt
  unfold auxDef_7463
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end aux_sym_4249.AuxNs1028
