module

public import Proofs.Measure.MeasureTendstoNhdsEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem aux_lem_18324 {a c : (aux_sym_1797 → Γ) → W.M.F} (ha : AuxStruct273 a) (hc : AuxStruct273 c) (flat : Le c c)
    (compl : ∀ E, AuxNs2909 E → a E ⊞₂ c E = aux_sym_9505 W E) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 (aux_sym_352 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, aux_sym_34 E v → aux_sym_10020.aux_sym_5591 (a E') a' v) ∧
      (∀ x, aux_sym_34 E' x → AuxNs3846 x → aux_sym_6129 x (aux_sym_9505 W E') ≤ aux_sym_6129 x (a E') + aux_sym_6129 x (c E') → aux_sym_10020.aux_sym_5591 (a E') a' x) ∧
      ∀ b, aux_sym_34 (fun ω => E ω + E' ω) b → AuxNs3846 b →
        aux_sym_6129 b (aux_sym_9505 W fun ω => E ω + E' ω) ≤ aux_sym_6129 b (c fun ω => E ω + E' ω) → aux_sym_10020.aux_sym_5591 (a E') a' b := by
  obtain ⟨Z, -, aux_sym_5944⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 aux_sym_5944.symm
  have u₁ := aux_sym_9113 hE
  have aux_sym_2424 := aux_sym_10511 hE
  have ind := aux_lem_29603 hE
  have h_step_25984 := aux_lem_29603 (aux_lem_3356 hE)
  have ind₂ := aux_lem_29603 (aux_lem_10428 hE)
  have u₃ := aux_sym_10511 (aux_lem_3356 hE)
  have h_step_6862 : ∀ v : W.M.F, aux_sym_34 E v → B.aux_sym_7508 v := fun v aux_sym_6589 =>
    (aux_sym_6589.mono (Z' := aux_sym_352 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have h_step_24966 : ∀ v : W.M.F, aux_sym_34 E' v → B.aux_sym_7508 v := fun v aux_sym_6589 =>
    (aux_sym_6589.mono (Z' := aux_sym_352 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have h_step_49907 : ∀ v : W.M.F, aux_sym_34 (fun ω => E ω + E' ω) v → B.aux_sym_7508 v := fun v aux_sym_6589 =>
    (aux_sym_6589.mono (Z' := aux_sym_352 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := aux_sym_9660 (W := W) u₁.1
  have F₂ := aux_sym_9660 (W := W) aux_sym_2424.1
  have top : B.top W = aux_sym_9505 W E ⊞₂ aux_sym_9505 W E' := hB.top.trans (aux_sym_9780 ind).1
  have sum : a E' ⊞₂ (aux_sym_9505 W E ⊞₂ c E') = B.top W := by
    rw [aux_sym_7494 (a E'), ← (dist_eq_lem_62 ind (aux_lem_13361 u₁.1) F₁ (hc.eqv.aux_sym_35 aux_sym_2424) (ha.eqv.aux_sym_35 aux_sym_2424)).2,
      aux_sym_7494 (c E'), compl E' aux_sym_2424, top]
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934⟩ := aux_sym_158 ⟨ha.aux_sym_3123 _ aux_sym_2424, h_step_24966 _ (ha.eqv.aux_sym_35 aux_sym_2424)⟩
    ⟨(aux_eq_lem_716 ind (aux_lem_13361 u₁.1) F₁ (hc.eqv.aux_sym_35 aux_sym_2424)).2 (hc.aux_sym_3123 _ aux_sym_2424),
      (aux_sym_6925 B).1.box _ (h_step_6862 _ F₁) _ (h_step_24966 _ (hc.eqv.aux_sym_35 aux_sym_2424))⟩ sum
  have par : ∀ u, B.aux_sym_7508 u → aux_sym_6129 u (aux_sym_9505 W E ⊞₂ aux_sym_9505 W E') ≤ aux_sym_6129 u (a E') + aux_sym_6129 u (aux_sym_9505 W E ⊞₂ c E') →
      aux_sym_10020.aux_sym_5591 (a E') ((aux_sym_9505 W E ⊞₂ c E') ⊞₂ B.aux_sym_191 W) u := fun u hu h =>
    (aux_sym_2786.aux_sym_6701 u).1 ((aux_sym_10934 u hu).2 (top ▸ h))
  refine ⟨_, aux_sym_2786, fun v aux_sym_6589 => par v (h_step_6862 v aux_sym_6589) ?_, fun x hx hN h => par x (h_step_24966 x hx) ?_,
    fun b hb hN h => par b (h_step_49907 b hb) ?_⟩
  · rw [aux_sym_7494 (aux_sym_9505 W E), aux_sym_7494 (aux_sym_9505 W E), aux_sym_876 v, aux_sym_876 v, aux_sym_876 v,
      aux_eq_lem_5489 ind.symm (aux_lem_13361 aux_sym_2424.1) F₂ F₁ aux_sym_6589, aux_eq_lem_5489 ind.symm (hc.aux_sym_3123 _ aux_sym_2424) (hc.eqv.aux_sym_35 aux_sym_2424) F₁ aux_sym_6589,
      aux_eq_zero_lem_338 ind.symm (ha.aux_sym_3123 _ aux_sym_2424) (ha.eqv.aux_sym_35 aux_sym_2424) aux_sym_6589, zero_add]
  · rwa [aux_sym_876 x (_ ⊞₂ _), aux_sym_876 x (_ ⊞₂ _), aux_eq_lem_5489 ind (aux_lem_13361 u₁.1) F₁ F₂ hx,
      aux_eq_lem_5489 ind (aux_lem_13361 u₁.1) F₁ (hc.eqv.aux_sym_35 aux_sym_2424) hx, aux_sym_876 _ x, aux_sym_876 _ x]
  · have aux_sym_2044 : aux_sym_9505 W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, aux_sym_7494 (a E), aux_sym_7494 _ (c E'), aux_sym_7494 _ (c E'),
        (dist_eq_lem_62 ind.symm (hc.aux_sym_3123 _ aux_sym_2424) (hc.eqv.aux_sym_35 aux_sym_2424) (hc.eqv.aux_sym_35 u₁) (ha.eqv.aux_sym_35 u₁)).2]
    have h₁ := aux_lem_27896 b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := aux_lem_27896 b (c fun ω => E ω + E' ω) (c E')
    rw [aux_eq_zero_lem_338 h_step_25984.symm hN hb (ha.eqv.aux_sym_35 u₁)] at h₁
    rw [aux_eq_zero_lem_338 ind₂.symm hN hb (hc.eqv.aux_sym_35 aux_sym_2424)] at h₂
    rw [← aux_lem_10197 E E' hE, aux_sym_7494, aux_sym_876, aux_eq_lem_5489 ind₂ (aux_lem_13361 aux_sym_2424.1) F₂ (aux_sym_9660 u₃.1) hb, aux_sym_876, aux_sym_2044,
      aux_eq_zero_lem_338 ind₂.symm hN hb (ha.eqv.aux_sym_35 aux_sym_2424)]
    linarith

theorem of_nnreal_lem_227 {a c x b : (aux_sym_1797 → Γ) → W.M.F} (ha : AuxStruct273 a) (hc : AuxStruct273 c) (hx : AuxStruct273 x) (hb : AuxStruct273 b)
    (hxb : AuxStruct273 fun E => x E ⊞₂ b E) (flat : Le c c) (h_step_51610 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, AuxNs2909 E → x (fun ω => -E ω) = x E) (compl : ∀ E, AuxNs2909 E → a E ⊞₂ c E = aux_sym_9505 W E)
    (add : ∀ E, AuxNs2909 E → aux_sym_6129 (x E) (aux_sym_9505 W E) ≤ aux_sym_6129 (x E) (a E) + aux_sym_6129 (x E) (c E))
    (aux_sym_9193 : ∀ E, AuxNs2909 E → aux_sym_6129 (b E) (aux_sym_9505 W E) ≤ aux_sym_6129 (b E) (c E)) (ϱ : ℝ≥0) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', aux_sym_2786, h_step_49613, h_step_12939, h_step_23217⟩ := aux_lem_18324 ha hc flat compl hE
  have u₁ := aux_sym_9113 hE
  have aux_sym_2424 := aux_sym_10511 hE
  have h_step_25984 := aux_lem_29603 (aux_lem_3356 hE)
  have ind₂ := aux_lem_29603 (aux_lem_10428 hE)
  have u₃ := aux_sym_10511 (aux_lem_3356 hE)
  set S : aux_sym_1797 → Γ := fun ω => E ω + E' ω with hS
  have aux_sym_557 := (aux_lem_5172 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.aux_sym_35 aux_sym_2424)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [aux_sym_7494, (dist_eq_lem_62 ind₂.symm (hxb.aux_sym_3123 _ u₃) (hxb.eqv.aux_sym_35 u₃) (hx.eqv.aux_sym_35 aux_sym_2424) aux_sym_557).2, aux_sym_7494 _ (x E')]
  have aux_sym_4773 : aux_sym_10020.aux_sym_5591 (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(dist_eq_lem_62 ind₂ (hx.aux_sym_3123 _ aux_sym_2424) (hx.eqv.aux_sym_35 aux_sym_2424) (hx.eqv.aux_sym_35 u₃) (hb.eqv.aux_sym_35 u₃)).2, aux_sym_7494 (x E'),
      h_step_51610 E E' hE]
    exact aux_sym_10020.aux_sym_5591.box aux_sym_2786
      (aux_sym_10020.aux_sym_5591.box aux_sym_2786 (h_step_49613 _ (hx.eqv.aux_sym_35 u₁)) (h_step_12939 _ (hx.eqv.aux_sym_35 aux_sym_2424) (hx.aux_sym_3123 _ aux_sym_2424) (add _ aux_sym_2424)))
      (h_step_23217 _ (hb.eqv.aux_sym_35 u₃) (hb.aux_sym_3123 _ u₃) (aux_sym_9193 _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (aux_lem_17925 (aux_lem_3356 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := aux_lem_5172 (X := W.M.F) E
  rw [aux_decl_921, aux_eq_lem_6754 cone.1 cone.2 (z' := x E) fun v aux_sym_6589 => ?_]
  · exact aux_eq_lem_16652 (cone.1.aux_sym_571 cone.2) (hx.eqv.aux_sym_35 u₁)
  · rw [split, aux_sym_876, aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_lem_20007 aux_sym_2786 ϱ) (aux_sym_4773.aux_lem_238 ϱ) ((h_step_49613 v aux_sym_6589).aux_lem_238 ϱ), shift,
      aux_sym_876 v, aux_sym_876 v, aux_eq_zero_lem_338 (aux_lem_29603 hE).symm ((ha.aux_sym_3123 _ aux_sym_2424).smul ϱ) aux_sym_557 aux_sym_6589, add_zero, aux_sym_7494,
      aux_eq_lem_5489 h_step_25984.symm (hxb.aux_sym_3123 _ u₃) (hxb.eqv.aux_sym_35 u₃) (hx.eqv.aux_sym_35 u₁) aux_sym_6589]

end aux_sym_4249.aux_sym_1256.AuxNs1266
