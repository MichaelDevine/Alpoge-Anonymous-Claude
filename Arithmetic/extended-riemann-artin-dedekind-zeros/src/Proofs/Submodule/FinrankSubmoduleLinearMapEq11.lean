module

public import Proofs.Measure.MeasureMatrixZmodDefs2
public import Proofs.Submodule.FinrankSubmoduleLinIndep8

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]
theorem aux_eq_lem_12062 {x y : X} (hx : aux_sym_2804 x ^ 2 ≤ aux_sym_6129 x y) (hy : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y :=
  dist_le_zero.1 (by nlinarith [aux_sym_10020.dist_lem x y, dist_nonneg (x := x) (y := y)])

variable [AuxNs355 X]
theorem aux_eq_lem_6650 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  have h := aux_sym_10020.dist_lem x (x ⊞₂ y)
  rw [aux_sym_10020.dist_eq_lem_127, aux_sym_10020.aux_eq_lem_15214] at h
  linarith

theorem aux_eq_lem_14494 {x y z : X} (hx : aux_sym_6129 x (y ⊞₂ z) ≤ aux_sym_6129 x y + aux_sym_6129 x z)
    (hy : aux_sym_6129 y (x ⊞₂ z) ≤ aux_sym_6129 y x + aux_sym_6129 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine aux_eq_lem_12062 ?_ ?_ <;> linarith [aux_lem_27896 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), aux_lem_27896 x y z,
    aux_lem_27896 (x ⊞₂ (y ⊞₂ z)) x z, aux_eq_lem_6650 x (y ⊞₂ z), aux_lem_27896 y x (y ⊞₂ z), aux_eq_lem_6650 y z,
    aux_lem_27896 z x (y ⊞₂ z), aux_lem_27896 z y z, aux_sym_2604 z, aux_eq_lem_15214 x (y ⊞₂ z), aux_eq_lem_15214 y z,
    aux_eq_lem_15214 y (x ⊞₂ z), aux_eq_lem_15214 x z,
    aux_sym_876 x y, aux_sym_876 x z, aux_sym_876 y z, aux_sym_876 (x ⊞₂ (y ⊞₂ z)) x, aux_sym_876 (x ⊞₂ (y ⊞₂ z)) y,
    aux_sym_876 (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  (Q : AuxNs6656 a)

def aux_sym_273 : ℝ := aux_sym_2804 (Q.F (e p 0)) ^ 2

private theorem aux_eq_lem_15705 (g : AuxNs6406 p) (z w : M.F) : a.aux_sym_4638 g (z ⊞₂ w) = a.aux_sym_4638 g z ⊞₂ a.aux_sym_4638 g w :=
  aux_sym_1736 _ _ z w


theorem aux_sym_2657 {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_2804 (Q.F d) ^ 2 = aux_sym_273 Q := by
  obtain ⟨g, hg, -⟩ := aux_lem_3416 (B := ⊥) (d := d) (by simpa using hd)
  rw [aux_sym_273, ← hg, ← Q.fld_196 g _ (aux_ne_zero_lem_5 0)]
  exact congrArg (· ^ 2) (aux_eq_lem_7493 _ _ _)

theorem aux_le_lem_4882 {u v : auxDef_270 p} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) : 0 ≤ aux_sym_6129 (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ aux_sym_215 u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.aux_sym_3689 c u fun hc => aux_sym_6589 (by simp [hc]), aux_sym_10020.aux_sym_2604]
    positivity
  obtain ⟨g, h0, h1⟩ := aux_lem_5438 hu huv
  rw [← h0, ← h1, ← Q.fld_196 g _ (aux_ne_zero_lem_5 0), ← Q.fld_196 g _ (aux_ne_zero_lem_5 1), aux_sym_876]
  exact ((aux_eq_lem_5471 _ _ _ _).trans Q.aux_sym_4337).ge

theorem flat {u v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (hu : u ∉ aux_sym_215 v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := aux_lem_5438 aux_sym_6589 hu
  have := congrArg (a.aux_sym_4638 g) Q.aux_sym_4246
  rwa [aux_eq_lem_15705, aux_eq_lem_15705, Q.fld_196 g _ fun h => by simpa using congrArg (finsuppDef_53 p 0) h,
    Q.fld_196 g _ (aux_ne_zero_lem_5 1), Q.fld_196 g _ (aux_ne_zero_lem_5 0),
    map_add, h0, h1] at this

inductive AuxNs5297 : aux_sym_5458 p → M.F → Prop
  | bot : AuxNs5297 ⊥ 0
  | step {B x d} : AuxNs5297 B x → d ∉ B → AuxNs5297 (aux_sym_215 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : aux_sym_5458 p} {x y ξ : M.F} {d : auxDef_270 p}
theorem aux_ne_zero_lem_578 (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem aux_lem_8004 (Q : AuxNs6656 a) (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] : ∃ x, AuxNs5297 Q B x :=
  aux_lem_4651 (P := fun D => ∃ x, AuxNs5297 Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace AuxNs5297
theorem fin (h : AuxNs5297 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : AuxNs5297 Q B x) (g : AuxNs6406 p) : AuxNs5297 Q (B.map g.1.toLinearMap) (a.aux_sym_4638 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.aux_sym_4638 g 0 = 0 from aux_eq_zero_lem_1355 _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, aux_eq_lem_15705,
      Q.fld_196 g d (aux_ne_zero_lem_578 hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, h_step_40688⟩ := mem_map.1 hm; rwa [← g.1.injective h_step_40688])

theorem aux_decl_66 (h : AuxNs5297 Q B x) {g : AuxNs6406 p} (hg : ∀ v ∈ B, g.1 v = v) : a.aux_sym_4638 g x = x := by
  induction h with
  | bot => exact aux_eq_zero_lem_1355 _ _
  | @step B x d h hd ih =>
    rw [aux_eq_lem_15705, Q.fld_196 g d (aux_ne_zero_lem_578 hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem aux_le_lem_7727 (h : AuxNs5297 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ aux_sym_6129 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ aux_sym_6129 ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [finrank_zmod_eq_lem_7 hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (aux_ne_zero_lem_578 hd),
      ih fun w hw => ht w (mem_sup_right hw), aux_lem_27896 ξ (Q.F d) x]

theorem aux_le_lem_8590 (h : AuxNs5297 Q B x) (hd : d ≠ 0) : 0 ≤ aux_sym_6129 (Q.F d) x := by
  simpa using h.aux_le_lem_7727 fun w _ hw => aux_le_lem_4882 Q hd hw

variable (hQ : Q.AuxNs3832)
include hQ
theorem aux_sym_8686 (h : AuxNs5297 Q B x) (hd : d ∉ B) : aux_sym_6129 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.aux_le_lem_8590 (aux_ne_zero_lem_578 hd))
  obtain ⟨g, hg, h_step_54295⟩ := aux_lem_3416 hd
  rw [← hg, ← Q.fld_196 g _ (aux_ne_zero_lem_5 0), ← AuxStruct247.aux_eq_lem_5438 (a := a) (x := x), ← mul_inv_cancel g,
    AuxStruct247.aux_eq_lem_7609]
  exact (aux_eq_lem_5471 _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [h_step_54295] with n hn using (h.map g⁻¹).aux_decl_66 hn

theorem aux_sym_9005 (h : AuxNs5297 Q B x) : aux_sym_2804 x ^ 2 = aux_sym_273 Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [aux_eq_lem_15214, ih, aux_sym_2657 Q (aux_ne_zero_lem_578 hd), h.aux_sym_8686 hQ hd, finrank_zmod_eq_lem_7 hd]
    ring

theorem swap {u v : auxDef_270 p} (h : AuxNs5297 Q C x) (hu : u ∉ C) (aux_sym_6589 : v ∉ aux_sym_215 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := aux_ne_zero_lem_578 hu
  have aux_sym_10642 := aux_ne_zero_lem_578 aux_sym_6589
  apply aux_eq_lem_14494
  · rw [(h.step hu).aux_sym_8686 hQ aux_sym_6589]
    linarith [aux_le_lem_4882 Q aux_sym_10642 hu0, h.aux_le_lem_8590 aux_sym_10642]
  · rw [(h.step fun h_step_22665 => aux_sym_6589 (mem_sup_right h_step_22665)).aux_sym_8686 hQ (aux_lem_30864 hu aux_sym_6589)]
    linarith [aux_le_lem_4882 Q hu0 aux_sym_10642, h.aux_le_lem_8590 hu0]

private theorem aux_eq_lem_15552 (h : AuxNs5297 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → aux_sym_273 Q ≤ aux_sym_6129 x (Q.F u))
    (h' : AuxNs5297 Q B y) :
    x = y := by
  have := h'.aux_le_lem_7727 lines
  exact aux_eq_lem_12062 (by rwa [h.aux_sym_9005 hQ]) (by rwa [h'.aux_sym_9005 hQ])

theorem aux_ne_zero_lem_987 (h : AuxNs5297 Q B x) : ∀ d ∈ B, d ≠ 0 → aux_sym_273 Q ≤ aux_sym_6129 x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, AuxNs5297 Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      aux_sym_273 Q ≤ aux_sym_6129 x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h aux_sym_6589 =>
  have := h.fin
  have aux_sym_10642 := aux_ne_zero_lem_578 aux_sym_6589
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), finrank_zmod_eq_lem_7 aux_sym_6589]
    linarith
  have aux_sym_3926 : ∀ u Y, u ≠ 0 → aux_sym_273 Q ≤ aux_sym_6129 Y (Q.F w) → aux_sym_273 Q ≤ aux_sym_6129 (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [aux_sym_876] at hY ⊢
    linarith [aux_lem_27896 (Q.F w) (Q.F u) Y, aux_le_lem_4882 Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact aux_sym_3926 v x aux_sym_10642 (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases aux_sym_9449 : t = 0
  · rw [aux_sym_9449, add_zero, Q.aux_sym_3689 r v hr, aux_sym_876, aux_eq_lem_6650, aux_sym_2657 Q aux_sym_10642]
    linarith [h.aux_le_lem_8590 aux_sym_10642]
  by_cases hle : B ≤ aux_sym_215 t
  · have hB : B = aux_sym_215 t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := aux_eq_lem_15552 hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [aux_sym_4274] using AuxNs5297.bot.step (Q := Q) (d := t) (by simpa using aux_sym_9449))
    rw [hx, ← Q.aux_sym_3689 r v hr,
      ← flat Q aux_sym_9449 fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      aux_sym_876, aux_eq_lem_6650, aux_sym_2657 Q hw0]
    linarith [aux_le_lem_4882 Q hw0 aux_sym_9449]
  obtain ⟨w', h_step_20806, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := aux_sym_3218 hwt
  have h_step_1004 : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := linear_map_eq_lem_23 h_step_20806 h_step_1004
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have h_step_37703 : w' ∉ D := fun hm => h_step_1004 (mem_inf.1 hm).2
  have h_step_50115 : v ∉ D := fun hm => aux_sym_6589 (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := aux_lem_8004 Q D
  rw [aux_eq_lem_15552 hQ h (ih _ hlt h rfl) (hsup ▸ hz.step h_step_37703), hz.swap hQ h_step_37703 (by rwa [hsup])]
  refine aux_sym_3926 w' _ (aux_ne_zero_lem_578 h_step_37703) (ih _ ?_ (hz.step h_step_50115) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), finrank_zmod_eq_lem_7 h_step_50115, ← finrank_linear_map_eq_lem_5 h_step_20806 h_step_1004]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem aux_lem_392 (h : AuxNs5297 Q B x) (h' : AuxNs5297 Q B y) : x = y :=
  aux_eq_lem_15552 hQ h (h.aux_ne_zero_lem_987 hQ) h'

end AuxNs5297

end aux_sym_4249.aux_sym_1256.Top
