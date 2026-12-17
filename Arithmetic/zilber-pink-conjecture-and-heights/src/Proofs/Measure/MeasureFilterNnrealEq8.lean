module

public import Proofs.Measure.MeasureTendstoNhdsEqZero3

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (Is aux_sym_10349 top)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788.Is (top)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788.Is
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (aux_sym_90 on)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
export _root_.aux_sym_4249.aux_sym_1256.Indep (symm)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Indep
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_11512 dist_eq_lem_138 aux_sym_9868 aux_sym_294 aux_eq_lem_6754)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2909 (aux_lem_17258)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2909
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem aux_eq_lem_16326 {Δ Θ : Type} {Z : aux_sym_1797 → Δ} {Z' : aux_sym_1797 → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : aux_sym_34 Z y) :
    aux_sym_6129 y (aux_sym_9505 W (aux_sym_352 Z Z')) = aux_sym_6129 y (aux_sym_9505 W Z) := by
  rw [(aux_sym_9780 h).1, aux_sym_10020.aux_sym_7494, aux_sym_10020.aux_sym_876,
    aux_eq_lem_5489 h.symm (aux_lem_13361 h.2.1) (aux_sym_9660 h.2.1) (aux_sym_9660 h.1) hy, aux_sym_10020.aux_sym_876]

theorem aux_lem_18324 {a c : (aux_sym_1797 → Γ) → W.M.F} (ha : AuxStruct273 a) (hc : AuxStruct273 c) (flat : Le c c)
    (compl : ∀ E, AuxNs2909 E → a E ⊞₂ c E = aux_sym_9505 W E) {E E' : aux_sym_1797 → Γ} (hE : AuxNs2909 (aux_sym_352 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, aux_sym_34 E v → aux_sym_10020.aux_sym_5591 (a E') a' v) ∧
      (∀ x, aux_sym_34 E' x → AuxNs3846 x → aux_sym_6129 x (aux_sym_9505 W E') ≤ aux_sym_6129 x (a E') + aux_sym_6129 x (c E') → aux_sym_10020.aux_sym_5591 (a E') a' x) ∧
      ∀ b, aux_sym_34 (fun ω => E ω + E' ω) b → AuxNs3846 b →
        aux_sym_6129 b (aux_sym_9505 W fun ω => E ω + E' ω) ≤ aux_sym_6129 b (c fun ω => E ω + E' ω) → aux_sym_10020.aux_sym_5591 (a E') a' b := by
  have u1 := aux_sym_9113 hE
  have aux_sym_8753 := aux_sym_10511 hE
  have ind := aux_lem_29603 hE
  have aux_sym_2517 := (aux_lem_29603 (aux_lem_10428 hE)).symm
  have h_step_53736 := aux_lem_29603 (aux_lem_3356 hE)
  obtain ⟨B, hB, -⟩ := AuxNs2909.aux_lem_17258 hE (Z := fun _ : aux_sym_1797 => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact of_finset_lem_76 (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, h_step_51668⟩ := AuxNs2909.aux_lem_17258 u1 ind
  obtain ⟨B₂, hB₂, h_step_16646⟩ := AuxNs2909.aux_lem_17258 aux_sym_8753 (Indep.symm ind)
  obtain ⟨B₃, h_step_1611, h_step_31122⟩ := AuxNs2909.aux_lem_17258 aux_sym_8753 (Indep.symm aux_sym_2517)
  obtain ⟨B₄, h_step_36888, h_step_31875⟩ := AuxNs2909.aux_lem_17258 u1 h_step_53736
  have aux_sym_5389 := aux_sym_9660 (W := W) u1.1
  have h_step_46425 := aux_lem_13361 (W := W) u1.1
  have h_step_28443 : ∀ {y : W.M.F} {Δ : Type} {Z : aux_sym_1797 → Δ}, aux_sym_34 Z y → auxDef_10189 Z (aux_sym_352 E E') → B.aux_sym_7508 y :=
    fun hy aux_sym_5944 => aux_sym_34.on (aux_sym_34.mono hy aux_sym_5944) hB.ge
  have fst : auxDef_10189 E (aux_sym_352 E E') := fun _ _ => congrArg Prod.fst
  have snd : auxDef_10189 E' (aux_sym_352 E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : aux_sym_788} {Δ : Type} {Z : aux_sym_1797 → Δ} {x y : W.M.F}, B'.Is Z → AuxNs3846 x → aux_sym_34 Z x →
      aux_sym_788.aux_sym_10349 W B' y → aux_sym_10020.aux_sym_6129 y x = 0 := fun aux_sym_5944 hx fx hy =>
    (aux_sym_10020.aux_sym_876 _ _).trans (aux_sym_9868 hx (aux_sym_34.on fx aux_sym_5944.ge) hy)
  set aux_sym_10735 := aux_sym_10020.box (aux_sym_9505 W E) (c E') with hxc
  have top : aux_sym_10020.box (a E') aux_sym_10735 = aux_sym_788.top W B := by
    have h₁ := (dist_eq_lem_138 h_step_46425 (aux_sym_34.on aux_sym_5389 hB₁.ge)
      (aux_sym_34.aux_sym_90 (hc.eqv.aux_sym_35 aux_sym_8753) h_step_51668) (aux_sym_34.aux_sym_90 (ha.eqv.aux_sym_35 aux_sym_8753) h_step_51668)).2
    rw [aux_sym_788.Is.top hB, (aux_sym_9780 ind).1, ← compl E' aux_sym_8753, hxc,
      aux_sym_10020.aux_sym_7494, ← h₁, aux_sym_10020.aux_sym_7494 (c E')]
  have cm := aux_sym_158 ⟨ha.aux_sym_3123 E' aux_sym_8753, h_step_28443 (ha.eqv.aux_sym_35 aux_sym_8753) snd⟩
    ⟨aux_lem_11512 h_step_46425 (aux_sym_34.on aux_sym_5389 hB₁.ge) (aux_sym_34.aux_sym_90 (hc.eqv.aux_sym_35 aux_sym_8753) h_step_51668)
      (hc.aux_sym_3123 E' aux_sym_8753), (aux_sym_6925 B).1.box _ (h_step_28443 aux_sym_5389 fst) _ (h_step_28443 (hc.eqv.aux_sym_35 aux_sym_8753) snd)⟩ top
  refine ⟨_, cm.1, fun v aux_sym_6589 => ?_, fun x hx aux_sym_8270 hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.aux_iff_lem_232, cm.2.2.2 v (h_step_28443 aux_sym_6589 fst), aux_sym_788.Is.top hB, aux_eq_lem_16326 ind aux_sym_6589]
    linarith [zero hB₂ (ha.aux_sym_3123 E' aux_sym_8753) (ha.eqv.aux_sym_35 aux_sym_8753) (aux_sym_34.aux_sym_90 aux_sym_6589 h_step_16646),
      zero hB₂ (hc.aux_sym_3123 E' aux_sym_8753) (hc.eqv.aux_sym_35 aux_sym_8753) (aux_sym_34.aux_sym_90 aux_sym_6589 h_step_16646), aux_sym_10020.aux_lem_27896 v (aux_sym_9505 W E) (c E')]
  · rw [← cm.1.aux_iff_lem_232, cm.2.2.2 x (h_step_28443 hx snd), aux_sym_788.Is.top hB,
      aux_eq_lem_12077 (Z' := aux_sym_352 E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      aux_eq_lem_16326 ind.symm hx]
    linarith [zero hB₁ h_step_46425 aux_sym_5389 (aux_sym_34.aux_sym_90 hx h_step_51668), aux_sym_10020.aux_lem_27896 x (aux_sym_9505 W E) (c E')]
  · have hu := h_step_28443 hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (dist_eq_lem_138 (hc.aux_sym_3123 E' aux_sym_8753) (aux_sym_34.on (hc.eqv.aux_sym_35 aux_sym_8753) hB₂.ge)
      (aux_sym_34.aux_sym_90 (hc.eqv.aux_sym_35 u1) h_step_16646) (aux_sym_34.aux_sym_90 (ha.eqv.aux_sym_35 u1) h_step_16646)).2
    have split : aux_sym_10735 = aux_sym_10020.box (a E) (aux_sym_10020.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, aux_sym_10020.aux_sym_7494 (a E),
        aux_sym_10020.aux_sym_7494 (aux_sym_10020.box (c E) (a E)), aux_sym_10020.aux_sym_7494 (a E), aux_sym_10020.aux_sym_7494 (c E) (c E'),
        assoc]
    rw [← cm.1.aux_iff_lem_232, cm.2.2.2 b hu, aux_sym_788.Is.top hB,
      aux_eq_lem_12077 (Z' := aux_sym_352 (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [aux_sym_352]),
      aux_eq_lem_16326 aux_sym_2517 hb, ← hxc, split]
    linarith [zero h_step_1611 (ha.aux_sym_3123 E' aux_sym_8753) (ha.eqv.aux_sym_35 aux_sym_8753) (aux_sym_34.aux_sym_90 hb h_step_31122),
      zero h_step_1611 (hc.aux_sym_3123 E' aux_sym_8753) (hc.eqv.aux_sym_35 aux_sym_8753) (aux_sym_34.aux_sym_90 hb h_step_31122),
      zero h_step_36888 (ha.aux_sym_3123 E u1) (ha.eqv.aux_sym_35 u1) (aux_sym_34.aux_sym_90 hb h_step_31875),
      aux_sym_10020.aux_lem_27896 b (a E) (aux_sym_10020.box (c fun ω => E ω + E' ω) (c E')),
      aux_sym_10020.aux_lem_27896 b (c fun ω => E ω + E' ω) (c E')]

theorem of_nnreal_lem_227 {a c x b : (aux_sym_1797 → Γ) → W.M.F} (ha : AuxStruct273 a) (hc : AuxStruct273 c) (hx : AuxStruct273 x) (hb : AuxStruct273 b)
    (hxb : AuxStruct273 fun E => x E ⊞₂ b E) (flat : Le c c) (h_step_51610 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, AuxNs2909 E → x (fun ω => -E ω) = x E) (compl : ∀ E, AuxNs2909 E → a E ⊞₂ c E = aux_sym_9505 W E)
    (add : ∀ E, AuxNs2909 E → aux_sym_6129 (x E) (aux_sym_9505 W E) ≤ aux_sym_6129 (x E) (a E) + aux_sym_6129 (x E) (c E))
    (aux_sym_9193 : ∀ E, AuxNs2909 E → aux_sym_6129 (b E) (aux_sym_9505 W E) ≤ aux_sym_6129 (b E) (c E)) (ϱ : ℝ≥0) {E E' : aux_sym_1797 → Γ}
    (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', aux_sym_2786, p₁, p₂, p₃⟩ := aux_lem_18324 ha hc flat compl hE
  have v₁ := aux_sym_9113 hE
  have v₂ := aux_sym_10511 hE
  have v₃ := aux_sym_10511 (aux_lem_3356 hE)
  have i₁ := aux_lem_29603 (aux_lem_3356 hE)
  have i₂ := aux_lem_29603 (aux_lem_10428 hE)
  set T : aux_sym_1797 → Γ := fun ω => E ω + E' ω with hT
  have fa := (aux_lem_5172 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.aux_sym_35 v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [aux_sym_7494, (dist_eq_lem_62 i₂.symm (hxb.aux_sym_3123 _ v₃) (hxb.eqv.aux_sym_35 v₃) (hx.eqv.aux_sym_35 v₂) fa).2,
      aux_sym_7494 _ (x E')]
  have aux_sym_8905 : aux_sym_10020.aux_sym_5591 (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(dist_eq_lem_62 i₂ (hx.aux_sym_3123 _ v₂) (hx.eqv.aux_sym_35 v₂) (hx.eqv.aux_sym_35 v₃) (hb.eqv.aux_sym_35 v₃)).2,
      aux_sym_7494 (x E'), h_step_51610 E E' hE]
    exact aux_sym_10020.aux_sym_5591.box aux_sym_2786 (aux_sym_10020.aux_sym_5591.box aux_sym_2786 (p₁ _ (hx.eqv.aux_sym_35 v₁))
      (p₂ _ (hx.eqv.aux_sym_35 v₂) (hx.aux_sym_3123 _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.aux_sym_35 v₃) (hb.aux_sym_3123 _ v₃) (aux_sym_9193 _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (aux_lem_17925 (aux_lem_3356 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := aux_lem_5172 (X := W.M.F) E
  rw [aux_decl_921, aux_eq_lem_6754 K.1 K.2 (z' := x E) fun v aux_sym_6589 => ?_]
  · exact aux_eq_lem_16652 (K.1.aux_sym_571 K.2) (hx.eqv.aux_sym_35 v₁)
  rw [re, aux_sym_876, aux_sym_10020.aux_sym_5591.aux_lem_27896 (aux_lem_20007 aux_sym_2786 ϱ) (aux_sym_8905.aux_lem_238 ϱ) ((p₁ v aux_sym_6589).aux_lem_238 ϱ), sh,
    aux_sym_876 v, aux_sym_876 v, aux_eq_zero_lem_338 (aux_lem_29603 hE).symm ((ha.aux_sym_3123 _ v₂).smul ϱ) fa aux_sym_6589, add_zero,
    aux_sym_7494, aux_eq_lem_5489 i₁.symm (hxb.aux_sym_3123 _ v₃) (hxb.eqv.aux_sym_35 v₃) (hx.eqv.aux_sym_35 v₁) aux_sym_6589]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
