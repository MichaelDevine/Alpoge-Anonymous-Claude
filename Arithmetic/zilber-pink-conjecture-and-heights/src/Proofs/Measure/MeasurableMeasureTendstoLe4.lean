module

public import Proofs.Measure.MeasurableMeasureEventuallyEq
import Proofs.Measure.MeasureMatrixEventuallyEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028

open AuxNs6363 AuxNs2210

private theorem aux_le_lem_4394 (n r : ℕ) : 0 ≤ aux_decl_401 n r := by
  unfold aux_decl_401
  exact Real.sqrt_nonneg _

private theorem aux_eq_lem_3620 (n : ℕ) {r : ℕ} (hr : 0 < r) : (aux_decl_401 n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, aux_decl_401, Real.sq_sqrt (by positivity)]
  field_simp

private theorem aux_le_lem_690 (n r : ℕ) : aux_decl_401 n r ≤ auxDef_7463 n r := by
  unfold auxDef_7463
  have he := aux_le_lem_4394 n r
  have h2 : 2 * aux_decl_401 n r ≤ √(8 * aux_decl_401 n r + 4 * aux_decl_401 n r ^ 2) := by
    calc 2 * aux_decl_401 n r = √((2 * aux_decl_401 n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * aux_decl_401 n r + 4 * aux_decl_401 n r ^ 2)]

private theorem aux_le_lem_9343 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem aux_le_lem_4201 (R : AuxNs6363) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.aux_sym_5952.eventually_ge_atTop 1)

namespace AuxStruct239
variable {R : AuxNs6363} (W : AuxStruct239 R)

private theorem aux_le_lem_4448 : 0 ≤ W.aux_sym_619 :=
  mul_nonneg (Nat.cast_nonneg _) W.fld_2002.le

theorem dist_le_of_eventually_filter_lem_3 {𝔭 : aux_sym_360} (h_step_13091 : 𝔭.AuxNs149 R) {𝔖} (hc : W.auxDef_6635 𝔭 𝔖) {r z} (hl : W.auxDef_5240 𝔭 𝔖 r
    z) {X L Y V : auxDef_6683}
    {aux_sym_10236 aux_sym_10856} (hX : R.AuxNs131 X aux_sym_10236) (hL : R.AuxNs131 L aux_sym_10856) (hX' : aux_sym_10236 ∈ 𝔖) (hL' : aux_sym_10856 ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : auxDef_283} (hβ : R.AuxNs408 β) (h_step_45916 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_step_36575 : R.AuxNs2649 L (β • X + (𝔭.aux_sym_199 ^ r) • Y)) (hb : R.AuxNs1162 Y fun i => Real.exp (z r i) / R.J i)
    (h_step_34892 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (aux_sym_10236 i) ≤ Real.exp (z 0 i))
    (hV : R.AuxNs131 V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) aux_sym_7730) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.aux_sym_619 + 8 * r * W.aux_decl_368 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : AuxNs4827 R 𝔭 r z X L Y aux_sym_10236 aux_sym_10856 β := ⟨hX, hL, hY, hβ, h_step_45916, h_step_36575, hb, h_step_34892⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.AuxNs1655 V ![X, L, Y] := by
    refine aux_lem_14241 (hV.1 ()) hd.aux_decl_367 fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.aux_lem_4200 hV hiV).1
  have h_step_5169 : R.AuxNs212 ![V, X] ![z 0, aux_sym_10236] := aux_lem_10028 hV hd.aux_decl_367 hiV 0 hX
  have key := fun V' (h1 : R.AuxNs131 V' (z 0)) (h2 : R.AuxNs1655 V' ![X, L, Y]) => by
    have hst := hd.aux_sym_302 W h_step_13091 hc hl h1 h2
    rwa [eq_of_nnreal_lem_209 W h_step_13091 h_step_5169 (aux_lem_10028 h1 hd.aux_decl_367 h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := dist_le_of_nnreal_lem_43 W h_step_13091 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def AuxStruct14 (R : AuxNs6363) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem AuxStruct14.aux_sym_208 {𝔖} {z : ℕ → ℝ} (h : AuxStruct14 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem eventually_filter_lem_15 (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * aux_decl_713 R i) =
      Real.exp (z i + (k : ℝ) * aux_decl_713 R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [aux_le_lem_4201 R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, exp_eq_lem_8 hi]

private theorem of_eventually_filter_lem_41 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg
    : W.aux_sym_8606 𝔖 P)
    {z} (hz : AuxStruct14 R 𝔖 z) (hs : R.AuxNs2477 z) (r : ℕ) :
    W.auxDef_5240 (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * aux_decl_713 R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), aux_lem_4818 hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [eventually_filter_lem_15 z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [eventually_filter_lem_15 z (r + 1 - (α + 1)), aux_le_lem_4201 R, hP] with i hi aux_sym_5952 hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have h_step_5868 := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 h_step_5868.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have h_step_40482 : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_step_40482 (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right aux_sym_5952 h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * aux_decl_713 R i)
    simp only [aux_sym_360.aux_sym_199, Int.cast_natCast]
    nlinarith

private theorem eventually_filter_le_lem_31 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * aux_decl_713 R i) := by
  filter_upwards [aux_le_lem_4201 R] with i hi
  have h1 := aux_le_lem_4897 hi
  have hP : (1 : ℝ) ≤ R.P₀ i := aux_le_lem_513 hi
  have hk' : Real.exp (aux_decl_713 R i) ≤ Real.exp (k * aux_decl_713 R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [exp_eq_lem_8 hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem dist_le_of_eventually_filter_lem_5 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg :
    W.aux_sym_8606 𝔖 P) {z}
    (hz : AuxStruct14 R 𝔖 z) {X X₂ : auxDef_6683} (h : R.AuxNs131 X z) (h₂ : R.AuxNs131 X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.aux_decl_141 (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ aux_decl_401 R.n r * r * √W.aux_sym_619 := by
  have h_step_6258 := of_eventually_filter_lem_12 hP
  have hs : R.AuxNs2477 z := h.2.1 ()
  have aux_sym_7812 : ∀ i, Loc (X i) := h.1 ()
  have h_step_12708 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have h_step_34010 : R.AuxNs408 (1 : auxDef_283) := ⟨0, .of_forall fun i => by simp⟩
  have aux_sym_8036 : ∀ᶠ i in (R.U : Filter ℕ), (1 : auxDef_283) i ≠ 0 := .of_forall fun i => one_ne_zero
  have h_step_36575 : R.AuxNs2649 X₂ ((1 : auxDef_283) • X + ((aux_sym_360.fin P).aux_sym_199 ^ r) • aux_decl_310 (fun i => P i ^ r) X X₂) := by
    convert aux_lem_7995 hc using 2 <;> funext i ω <;> simp [aux_sym_360.aux_sym_199]
  have hb : R.AuxNs1162 (aux_decl_310 (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * aux_decl_713 R i) / R.J i := by
    refine of_eventually_filter_lem_27 _ h h₂ ?_
    filter_upwards [eventually_filter_le_lem_31 (R := R) z (k := r + 1 - r) (by omega), aux_le_lem_4201 R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_step_34892 : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : auxDef_283) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * aux_decl_713 R i)
          := by
    filter_upwards [eventually_filter_le_lem_31 (R := R) z (k := r + 1 - 0) (by omega), aux_le_lem_4201 R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : AuxNs4827 R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * aux_decl_713 R i) X X₂
      (aux_decl_310 (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, aux_lem_25790 _ aux_sym_7812 h_step_12708, h_step_34010, aux_sym_8036, h_step_36575, hb, h_step_34892⟩
  have hpos : 0 ≤ aux_decl_401 R.n r * r * √W.aux_sym_619 :=
    mul_nonneg (mul_nonneg (aux_le_lem_4394 _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine dist_le_of_nnreal_lem_43 W h_step_6258 hg.1 h h₂ hz.aux_sym_208 hz.aux_sym_208 (aux_lem_25790 (fun i => P i ^ r) aux_sym_7812 h_step_12708)
    (aux_lem_4818 hs _) (hz (r + 1 - 0)) _ fun V hV hiV => aux_le_lem_9343 hpos ?_
  have h_step_5169 : R.AuxNs212 ![V, X] ![_, z] := aux_lem_10028 hV hd.aux_decl_367 hiV 0 h
  have hF := of_eventually_filter_lem_25 (AuxStruct302.aux_lem_28384 (aux_lem_20338 h_step_5169)) h_step_34010 aux_sym_8036 (hd.aux_lem_4200 hV hiV).1
  have e1 : V + (1 : auxDef_283) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have aux_sym_446 := hg.2.1 ![V, X] _ h_step_5169 (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.aux_sym_208]) (by
    filter_upwards [h_step_34892] with i hi
    simpa using hi)
  have hst := hd.aux_sym_302 W h_step_6258 hg.1 (W.of_eventually_filter_lem_41 hP hg hz hs r) hV hiV
  have hcd : W.aux_decl_368 (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := aux_sym_446 _ (mem_of_nnreal_lem_5 W hF (r : ℝ≥0) 0) _ (mem_of_nnreal_lem_5
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, aux_eq_lem_3620 R.n hr, Real.sq_sqrt W.aux_le_lem_4448]
  exact hst

private theorem dist_le_of_eventually_filter_lem_6 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054
    i) (hg : W.aux_sym_8606 𝔖 P) {x y}
    (hx : AuxStruct14 R 𝔖 x) (hy : AuxStruct14 R 𝔖 y) {X X' Y : auxDef_6683} (h : R.AuxNs212 ![X, Y] ![x, y])
    (h' : R.AuxNs212 ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.aux_decl_141 (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * aux_decl_401 R.n r + 4 * aux_decl_401 R.n r ^ 2) * r * √W.aux_sym_619 := by
  have h_step_6258 := of_eventually_filter_lem_12 hP
  have hF : AuxStruct302 R ![X, Y] := AuxStruct302.aux_lem_28384 h
  have hF' : AuxStruct302 R ![X', Y] := AuxStruct302.aux_lem_28384 h'
  have hδ := W.dist_le_of_eventually_filter_lem_5 hP hg hx (X := X) (X₂ := X') (h.aux_sym_10048 0) (h'.aux_sym_10048 0) hr hc
  have hip : aux_sym_6129 (W.ζ r X) (W.ζ r Y) ≤ aux_sym_6129 (W.ζ r X') (W.ζ r Y) :=
    ((eq_zero_of_nnreal_lem_11 W hF (α := 0) (γ := 1) (by decide) _ _).trans (eq_zero_of_nnreal_lem_11 W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := dist_le_lem_170 W h_step_6258 hip hδ
  have aux_sym_446 := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.aux_sym_208, hy.aux_sym_208])
  have hcd : W.aux_decl_368 (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := aux_sym_446 _ (mem_of_nnreal_lem_5 W hF (r : ℝ≥0) 0) _ (mem_of_nnreal_lem_5 W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.eq_of_nnreal_lem_450 (X := Y) (z := y) (h.aux_sym_10048 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := aux_le_lem_4394 R.n r
  have h_step_21241 : 0 ≤ 8 * aux_decl_401 R.n r + 4 * aux_decl_401 R.n r ^ 2 := by nlinarith
  refine aux_le_lem_9343 (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.aux_sym_619 ^ 2)) * Real.sq_sqrt h_step_21241

private theorem dist_le_of_eventually_filter_lem_7 {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054
    i) (hg : W.aux_sym_8606 𝔖 P) {x y}
    (hx : AuxStruct14 R 𝔖 x) (hy : AuxStruct14 R 𝔖 y) {X Y X₂ Y₂ : auxDef_6683} (h : R.AuxNs212 ![X, Y] ![x, y])
    (h₂ : R.AuxNs212 ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.aux_decl_141 (fun i => P i ^ r) X X₂)
    (hY : R.aux_decl_141 (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ auxDef_7463 R.n r * r *
        √W.aux_sym_619 := by
  obtain ⟨X₃, h13, h23, h_step_4000, h_step_27303⟩ :=
    exists_of_eventually_filter_lem h h₂ (fun i => P i ^ r) (eventually_filter_le_lem_111 hP (h.2.1 0) r) hX
  have s1 := W.dist_le_of_eventually_filter_lem_6 hP hg hx hy h h13 hr h_step_4000
  have s2 := W.dist_le_of_eventually_filter_lem_6 hP hg hy hx (aux_lem_20338 h13) (aux_lem_20338 h23) hr hY
  rw [AuxNs4291.aux_sym_7494 (W.ζ r Y), AuxNs4291.aux_sym_7494 (W.ζ r Y₂)] at s2
  have aux_sym_7098 := W.dist_le_of_eventually_filter_lem_6 hP hg hx hy h23 h₂ hr h_step_27303
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) aux_sym_7098).trans (le_of_eq ?_))
  unfold auxDef_7463
  ring

theorem dist_nnreal_le_of_eventually_lem {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.aux_sym_3054 i) (hg :
    W.aux_sym_8606 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, AuxStruct14 R 𝔖 (z α) ∧ 0 < R.aux_decl_53 (z
        α))
    {Z Z₂ : σ → auxDef_6683} (h : R.AuxNs212 Z z) (h₂ : R.AuxNs212 Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.aux_decl_141 (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ auxDef_7463 R.n r * r * √W.aux_sym_619 := by
  have hpos : 0 ≤ auxDef_7463 R.n r * r * √W.aux_sym_619 := by
    unfold auxDef_7463
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → auxDef_6683, R.AuxNs212 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.aux_eq_lem_7845 (AuxStruct302.aux_lem_28384 hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.eq_of_nnreal_lem_96 (h.aux_sym_10048 α), ← W.eq_of_nnreal_lem_96 (h₂.aux_sym_10048 α)]
    refine (W.dist_le_of_eventually_filter_lem_5 hP hg (hz α).1 (h.aux_sym_10048 α) (h₂.aux_sym_10048 α) hr (hc α)).trans ?_
    gcongr
    exact aux_le_lem_690 _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have aux_sym_514 : ∀ Z' : σ → auxDef_6683, R.AuxNs212 Z' z → R.AuxNs212 ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → auxDef_6683, R.AuxNs212 Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.aux_eq_lem_7845 (AuxStruct302.aux_lem_28384 hZ') e, ← eq_of_nnreal_lem_222 W (AuxStruct302.aux_lem_28384 (aux_sym_514 Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, AuxNs4291.aux_sym_7451, AuxNs4291.aux_sym_7451, ← W.eq_of_nnreal_lem_96 (h.aux_sym_10048 (e 0)),
      ← W.eq_of_nnreal_lem_96 (h.aux_sym_10048 (e 1)), ← W.eq_of_nnreal_lem_96 (h₂.aux_sym_10048 (e 0)), ← W.eq_of_nnreal_lem_96 (h₂.aux_sym_10048 (e 1))]
    exact W.dist_le_of_eventually_filter_lem_7 hP hg (hz (e 0)).1 (hz (e 1)).1 (aux_sym_514 Z h) (aux_sym_514 Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end AuxStruct239

theorem tendsto_nhds_lem_172 (n : ℕ) : Tendsto (auxDef_7463 n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => aux_decl_401 n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold aux_decl_401
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * aux_decl_401 n r + 4 * aux_decl_401 n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end aux_sym_4249.AuxNs1028
