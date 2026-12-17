module

public import Proofs.Measure.MeasureLinearMapZmodEq
public import Proofs.General.NnrealEq4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 AuxNs112
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {X Y Z : AuxNs112 a}

theorem zmod_ne_lem_2 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
theorem zero_ne_one' : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ (1 : ZMod p) := OnePoint.coe_injective.ne zero_ne_one
theorem zmod_ne_lem_13 : OnePoint.infty ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := OnePoint.infty_ne_coe _
theorem zmod_eq_lem_25 : zmodDef_275 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by
  change e p 0 + (0 : ZMod p) • e p 1 = _
  rw [_root_.zero_smul, add_zero]
theorem zmod_eq_lem_157 : zmodDef_275 ((1 : ZMod p) : OnePoint (ZMod p)) = e p 0 + e p 1 := by
  change e p 0 + (1 : ZMod p) • e p 1 = _
  rw [_root_.one_smul]
theorem zmod_eq_lem_68 : auxDef_13650 ((1 : ZMod p) : OnePoint (ZMod p)) = finsuppDef_53 p 0 - finsuppDef_53 p 1 := by
  change (1 : ZMod p) • finsuppDef_53 p 0 - finsuppDef_53 p 1 = _
  rw [_root_.one_smul]
theorem zmod_eq_lem_23 (X : AuxNs112 a) : X.H (auxDef_13650 ((0 : ZMod p) : OnePoint (ZMod p))) = X.h 1 := by
  change X.H ((0 : ZMod p) • finsuppDef_53 p 0 - finsuppDef_53 p 1) = _
  rw [_root_.zero_smul, zero_sub, ← neg_one_smul (ZMod p), X.aux_sym_6056 _ _ (neg_ne_zero.2 one_ne_zero)]

theorem eq_of_zmod_lem_13 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') : ∃ g : AuxNs6406 p, ∀ X : AuxNs112 a,
      a.aux_sym_4638 g (X.aux_sym_9018 s) = X.aux_sym_9018 s' ∧ a.aux_sym_4638 g (X.aux_sym_9018 t) = X.aux_sym_9018 t' ∧ a.aux_sym_4638 g (X.aux_sym_9018 u) = X.aux_sym_9018 u' := by
  obtain ⟨g, -, π, hs, ht, hu, -, -, h⟩ := AuxNs6406.matrix_zmod_ne_zero_lem h₁ h₂ h₃ h₁' h₂' h₃'
  have move : ∀ (X : AuxNs112 a) c, a.aux_sym_4638 g (X.aux_sym_9018 c) = X.aux_sym_9018 (π c) := fun X c => by
    obtain ⟨⟨r, hr, e⟩, r', hr', e'⟩ := h c
    rw [nnreal_eq_lem_79, e, e', X.aux_sym_3689 r _ hr, X.aux_sym_6056 r' _ hr', aux_sym_9018]
  exact ⟨g, fun X => by simp only [move, hs, ht, hu, and_self]⟩
theorem aux_eq_lem_15705 (g : AuxNs6406 p) (x y : M.F) : a.aux_sym_4638 g (x ⊞₂ y) = a.aux_sym_4638 g x ⊞₂ a.aux_sym_4638 g y := aux_sym_1736 _ _ x y
theorem aux_eq_lem_3255 (g : AuxNs6406 p) (x y : M.F) : aux_sym_6129 (a.aux_sym_4638 g x) (a.aux_sym_4638 g y) = aux_sym_6129 x y := aux_eq_lem_5471 _ _ x y

theorem aux_eq_lem_16243 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) : aux_sym_6129 (X.aux_sym_9018 s) (Y.aux_sym_9018 t) = -aux_sym_1324 X Y / 2 := by
  classical
  rw [h.aux_eq_lem_5563, ite_eq_right hst]
theorem aux_lem_21263 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) : aux_sym_5591 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 s) :=
  (Y.aux_lem_15396 hst).aux_iff_lem_232.1 (h.aux_lem_26387 hst).1
theorem aux_lem_30185 (h : AuxNs415 X Y) {s t} (hst : s ≠ t) : aux_sym_5591 (Y.aux_sym_9018 s) (Y.aux_sym_9018 t) (X.aux_sym_9018 t) :=
  (Y.aux_lem_15396 hst).aux_iff_lem_232.1 (h.aux_lem_26387 hst).2
theorem aux_eq_lem_4459 (h : AuxNs415 Z X) {s t} (hst : s ≠ t) : Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t ⊞₂ X.aux_sym_9018 s = Z.aux_sym_9018 s :=
  aux_sym_5591.aux_lem_114 (X.aux_lem_15396 hst.symm) (aux_lem_21263 h hst).symm
theorem aux_eq_lem_15302 (h : AuxNs415 Z X) {s t} (hst : s ≠ t) :
    aux_sym_6129 (Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) (X.aux_sym_9018 s) = (aux_sym_1324 Z X - aux_sym_1324 X X) / 2 := by
  rw [aux_sym_876, aux_sym_5591.aux_lem_27896 (X.aux_lem_15396 hst.symm) (aux_lem_21263 h hst).symm (aux_lem_21263 X.aux_sym_9629 hst).symm,
    aux_eq_lem_16243 X.aux_sym_9629 hst, aux_sym_876, h.aux_eq_lem_4255]
  ring

def AuxNs1288 (Z X : AuxNs112 a) : Prop := ∀ s t u, s ≠ t → s ≠ u → Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t = Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 u

theorem aux_eq_lem_11777 (h : AuxNs415 Z X) {s t u} (hst : s ≠ t) (aux_sym_10045 : s ≠ u)
    (hN : -aux_sym_6129 (X.aux_sym_9018 u) (Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t) ≤ (aux_sym_1324 Z X - aux_sym_1324 X X) / 2) :
    Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 t = Z.aux_sym_9018 s ⊞₂ X.aux_sym_9018 u := by
  have aux_sym_2786 := X.aux_lem_15396 aux_sym_10045
  refine aux_sym_2786.aux_lem_114 ((aux_sym_2786.aux_sym_6701 _).2 (le_antisymm (aux_sym_2786.aux_le_lem_6218 _) ?_))
    (aux_sym_2786.aux_lem_29127 (h.aux_lem_26387 aux_sym_10045).1 aux_sym_2786.aux_lem_6816) ?_
  · rw [aux_eq_lem_15302 h hst, aux_sym_876]
    linarith
  · rw [aux_eq_lem_4459 h hst, aux_eq_lem_4459 h aux_sym_10045]

theorem AuxNs1288.aux_decl_343 (h : AuxNs1288 Z X) : AuxNs1288 Z.aux_decl_343 X.aux_decl_343 := by
  obtain ⟨γ, hγ⟩ := matrix_zmod_eq_lem_21 (K := K) (p := p)
  intro s t u hst aux_sym_10045
  simp only [hγ]
  exact h _ _ _ ((MulAction.injective γ).ne hst) ((MulAction.injective γ).ne aux_sym_10045)

end aux_sym_4249.aux_sym_1256.AuxNs5992
