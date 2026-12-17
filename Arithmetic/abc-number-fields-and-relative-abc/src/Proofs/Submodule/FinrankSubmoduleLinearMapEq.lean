module

public import Proofs.Measure.MeasureMatrixLinearMapDefs
public import Proofs.Submodule.FinrankSubmoduleLinIndep2

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X]
theorem aux_eq_lem_12062 {x y : X} (hx : aux_sym_2804 x ^ 2 ≤ aux_sym_6129 x y) (hy : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_lem]
  linarith
variable [AuxNs355 X]
theorem aux_eq_lem_6650 (x y : X) : aux_sym_6129 x (x ⊞₂ y) = aux_sym_2804 x ^ 2 + aux_sym_6129 x y := by
  rw [aux_sym_6129, aux_eq_lem_15214, dist_eq_lem_127]; ring
theorem aux_eq_lem_14494 {x y z : X} (hx : aux_sym_6129 x (y ⊞₂ z) ≤ aux_sym_6129 x y + aux_sym_6129 x z) (hy : aux_sym_6129 y (x ⊞₂ z) ≤ aux_sym_6129 y x + aux_sym_6129 y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  have expand : ∀ w, aux_sym_6129 w x + aux_sym_6129 w y + aux_sym_6129 w z ≤ aux_sym_6129 (x ⊞₂ (y ⊞₂ z)) w := fun w => by
    linarith [aux_lem_27896 w x (y ⊞₂ z), aux_lem_27896 w y z, aux_sym_876 w (x ⊞₂ (y ⊞₂ z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [aux_sym_2604] at h₁ h₂ h₃
  have h₄ := aux_lem_27896 (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z)
  have h₅ := aux_lem_27896 (x ⊞₂ (y ⊞₂ z)) x z
  refine aux_eq_lem_12062 ?_ ?_ <;> rw [aux_eq_lem_15214, aux_eq_lem_15214] <;> linarith [aux_sym_876 y x, aux_sym_876 z x, aux_sym_876 z y]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} (Q : AuxNs6656 a)

def aux_sym_273 : ℝ := aux_sym_2804 (Q.F (e p 0)) ^ 2
theorem aux_sym_2657 {d : auxDef_270 p} (hd : d ≠ 0) : aux_sym_2804 (Q.F d) ^ 2 = aux_sym_273 Q := by
  obtain ⟨g, hg, -⟩ := aux_lem_3416 (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.fld_196 g _ (aux_ne_zero_lem_5 0), AuxStruct247.aux_sym_4638, aux_eq_lem_7493, aux_sym_273]
theorem aux_le_lem_4882 {u v : auxDef_270 p} (hu : u ≠ 0) (aux_sym_6589 : v ≠ 0) : 0 ≤ aux_sym_6129 (Q.F u) (Q.F v) := by
  by_cases h : u ∈ aux_sym_215 v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.aux_sym_3689 r v (left_ne_zero_of_smul hu), aux_sym_2604]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := aux_lem_5438 aux_sym_6589 h
    rw [← Q.fld_196 g _ (aux_ne_zero_lem_5 0), ← Q.fld_196 g _ (aux_ne_zero_lem_5 1), AuxStruct247.aux_sym_4638, AuxStruct247.aux_sym_4638, aux_eq_lem_5471, Q.aux_sym_4337]
theorem flat {u v : auxDef_270 p} (aux_sym_6589 : v ≠ 0) (hu : u ∉ aux_sym_215 v) : Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, rfl, rfl⟩ := aux_lem_5438 aux_sym_6589 hu
  have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (finsuppDef_53 p 0) h
  rw [← map_add, ← Q.fld_196 g _ ne, ← Q.fld_196 g _ (aux_ne_zero_lem_5 0), ← Q.fld_196 g _ (aux_ne_zero_lem_5 1), AuxStruct247.aux_sym_4638, AuxStruct247.aux_sym_4638, AuxStruct247.aux_sym_4638,
    ← aux_sym_1736, ← aux_sym_1736, Q.aux_sym_4246]

inductive AuxNs5297 : aux_sym_5458 p → M.F → Prop
  | bot : AuxNs5297 ⊥ 0
  | step {B x d} : AuxNs5297 B x → d ∉ B → AuxNs5297 (aux_sym_215 d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : aux_sym_5458 p} {x y ξ : M.F} {d : auxDef_270 p}
theorem aux_ne_zero_lem_578 (hd : d ∉ B) : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
theorem aux_lem_8004 (Q : AuxNs6656 a) (B : aux_sym_5458 p) [FiniteDimensional (ZMod p) B] : ∃ x, AuxNs5297 Q B x :=
  aux_lem_4651 (P := fun B => ∃ x, AuxNs5297 Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩

namespace AuxNs5297
theorem fin (h : AuxNs5297 Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
theorem map (h : AuxNs5297 Q B x) (g : AuxNs6406 p) : AuxNs5297 Q (B.map g.1.toLinearMap) (a.aux_sym_4638 g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, AuxStruct247.aux_sym_4638, aux_eq_zero_lem_1355]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, AuxStruct247.aux_sym_4638, aux_sym_1736]
    change AuxNs5297 Q _ (a.aux_sym_4638 g _ ⊞₂ a.aux_sym_4638 g _)
    rw [Q.fld_196 g _ (aux_ne_zero_lem_578 hd)]
    exact ih.step (by simpa using hd)
theorem aux_decl_66 (h : AuxNs5297 Q B x) {g : AuxNs6406 p} (hg : ∀ v ∈ B, g.1 v = v) : a.aux_sym_4638 g x = x := by
  induction h with
  | bot => exact aux_eq_zero_lem_1355 _ _
  | step _ hd ih =>
    rw [AuxStruct247.aux_sym_4638, aux_sym_1736]
    change a.aux_sym_4638 g _ ⊞₂ a.aux_sym_4638 g _ = _
    rw [Q.fld_196 g _ (aux_ne_zero_lem_578 hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v aux_sym_6589 => hg v (mem_sup_right aux_sym_6589)]
theorem aux_le_lem_7727 (h : AuxNs5297 Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ aux_sym_6129 ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ aux_sym_6129 ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [finrank_zmod_eq_lem_7 hd]
    linarith [aux_lem_27896 ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (aux_ne_zero_lem_578 hd)]
theorem aux_le_lem_8590 (h : AuxNs5297 Q B x) (hd : d ≠ 0) : 0 ≤ aux_sym_6129 (Q.F d) x := by
  simpa using h.aux_le_lem_7727 fun u _ hu => aux_le_lem_4882 Q hd hu

variable (hQ : Q.AuxNs3832)
include hQ
theorem aux_sym_8686 (h : AuxNs5297 Q B x) (hd : d ∉ B) : aux_sym_6129 (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.aux_le_lem_8590 (aux_ne_zero_lem_578 hd))
  obtain ⟨g, rfl, aux_sym_3399⟩ := aux_lem_3416 hd
  have := hQ _ (aux_sym_3399.mono fun n hn => (h.map g⁻¹).aux_decl_66 hn)
  rwa [← aux_eq_lem_5471 (a.hom g) (a.aux_sym_6360 g Unit), ← AuxStruct247.aux_sym_4638, ← AuxStruct247.aux_sym_4638, ← AuxStruct247.aux_eq_lem_7609, mul_inv_cancel, AuxStruct247.aux_eq_lem_5438,
    Q.fld_196 g _ (aux_ne_zero_lem_5 0)] at this
theorem aux_sym_9005 (h : AuxNs5297 Q B x) : aux_sym_2804 x ^ 2 = aux_sym_273 Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [aux_eq_lem_15214, finrank_zmod_eq_lem_7 hd, ih, h.aux_sym_8686 hQ hd, aux_sym_2657 Q (aux_ne_zero_lem_578 hd)]
    ring
theorem swap {u v : auxDef_270 p} (h : AuxNs5297 Q C x) (hu : u ∉ C) (aux_sym_6589 : v ∉ aux_sym_215 u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hv' : v ∉ C := fun h => aux_sym_6589 (mem_sup_right h)
  have u0 := aux_ne_zero_lem_578 hu
  have v0 := aux_ne_zero_lem_578 aux_sym_6589
  refine aux_eq_lem_14494 ?_ ?_
  · rw [(h.step hu).aux_sym_8686 hQ aux_sym_6589]
    exact add_nonneg (aux_le_lem_4882 Q v0 u0) (h.aux_le_lem_8590 v0)
  · rw [(h.step hv').aux_sym_8686 hQ (aux_lem_30864 hu aux_sym_6589)]
    exact add_nonneg (aux_le_lem_4882 Q u0 v0) (h.aux_le_lem_8590 u0)
private theorem aux_eq_lem_15552 (h : AuxNs5297 Q B x) (lines : ∀ u ∈ B, u ≠ 0 → aux_sym_273 Q ≤ aux_sym_6129 x (Q.F u)) (h' : AuxNs5297 Q B y) :
    x = y := aux_eq_lem_12062 (h.aux_sym_9005 hQ ▸ h'.aux_le_lem_7727 lines) (h'.aux_sym_9005 hQ ▸ h'.aux_le_lem_7727 lines)
theorem aux_ne_zero_lem_987 (h : AuxNs5297 Q B x) : ∀ d ∈ B, d ≠ 0 → aux_sym_273 Q ≤ aux_sym_6129 x (Q.F d) := by
  induction hn : finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, aux_sym_6589⟩ := h
  · simp
  have := h.fin
  have dim : finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (finrank_zmod_eq_lem_7 aux_sym_6589).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := aux_ne_zero_lem_578 aux_sym_6589
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [aux_sym_876]
  obtain rfl | aux_sym_6612 := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [aux_lem_27896 (Q.F u) (Q.F v) x, aux_le_lem_4882 Q d0 v0, lines u hu d0, aux_sym_876 x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.aux_sym_3689 r v aux_sym_6612, aux_eq_lem_6650, aux_sym_2657 Q v0, h.aux_sym_8686 hQ aux_sym_6589, add_zero]
  by_cases hB : B ≤ aux_sym_215 u
  · obtain rfl : B = aux_sym_215 u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.aux_eq_lem_15552 hQ lines (AuxNs5297.bot.step (by simpa using u0)), aux_sym_4274, ← Q.aux_sym_3689 r v aux_sym_6612,
      ← flat Q u0 (by simpa [smul_mem_iff _ aux_sym_6612] using aux_sym_6589), aux_eq_lem_6650, aux_sym_2657 Q d0]
    exact le_add_of_nonneg_right (aux_le_lem_4882 Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := SetLike.not_le_iff_exists.1 hB
    obtain ⟨φ, -, h_step_39435, h_step_17852⟩ := aux_sym_3218 hwu
    have split := linear_map_eq_lem_23 hw (h_step_39435 ▸ one_ne_zero : φ w ≠ 0)
    obtain ⟨z, hz⟩ := aux_lem_8004 Q (B ⊓ LinearMap.ker φ)
    have hw' : w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [h_step_39435] using h.2
    have hv' : v ∉ B ⊓ LinearMap.ker φ := fun h => aux_sym_6589 h.1
    have dim' : finrank (ZMod p) ↥(aux_sym_215 v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have : (finrank (ZMod p) ↥(aux_sym_215 v ⊔ B ⊓ LinearMap.ker φ) : ℝ) = finrank (ZMod p) B := by
        rw [finrank_zmod_eq_lem_7 hv', finrank_linear_map_eq_lem_5 hw (h_step_39435 ▸ one_ne_zero : φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, h_step_17852 u (mem_span_singleton_self u)⟩)) d0
    rw [h.aux_eq_lem_15552 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ aux_sym_6589)]
    linarith [aux_lem_27896 (Q.F (r • v + u)) (Q.F w) (Q.F v ⊞₂ z), aux_le_lem_4882 Q d0 (aux_ne_zero_lem_578 hw'),
      aux_sym_876 (Q.F v ⊞₂ z) (Q.F (r • v + u))]
theorem aux_lem_392 (h : AuxNs5297 Q B x) (h' : AuxNs5297 Q B y) : x = y := h.aux_eq_lem_15552 hQ (h.aux_ne_zero_lem_987 hQ) h'
end AuxNs5297

end aux_sym_4249.aux_sym_1256.Top
