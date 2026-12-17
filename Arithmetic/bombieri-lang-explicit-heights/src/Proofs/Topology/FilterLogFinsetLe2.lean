module

public import Proofs.Topology.FilterLogFinsetDefs
import Proofs.Finset.LogFinsetCard2
import Proofs.Finset.LogFinsetCard11
import Proofs.Finset.LogFinsetCard20

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem aux_sym_3116 (F : Flat) [Nonempty V] {D : AuxNs6751 B} {ε γ₀ G Φ : ℝ} (hD : D.aux_sym_8606 ε γ₀) (T : AuxStruct302 B Z W V X)
    (T₀ : AuxStruct302 B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → AuxNs119) (hG : Flat.aux_sym_9435 (D.auxDef_5393 y) ≤ G) (t : AuxNs5457 D Z W)
    (hact : t.aux_sym_1333 T ≠ 0)
    (hΦ : auxDef_13636 F.toAuxStruct18 (T.aux_sym_6806 T₀) y D.node D.pos Φ fun b => aux_sym_8658 (D.aux_sym_31 b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.aux_decl_754 i) :
    F.val (aux_sym_2072 (T₀.sumDef_5 D.node) (Sum.elim y D.pos)) + F.val (aux_sym_2072 (t.aux_sym_1333 T) (D.auxDef_5393 y)) ≤
      Φ + ∑ b, t.aux_decl_60 b + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), aux_sym_9906.finsetDef_249 t T T₀ s H ≠ 0 →
      F.val (aux_sym_2072 (aux_sym_9906.finsetDef_249 t T T₀ s H) (D.auxDef_5393 y)) ≤
        Φ + (∑ b, aux_sym_8658 (D.aux_sym_31 b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.aux_decl_60 b +
          ∑ i ∈ H, (aux_sym_8658 (D.pos '' {a | D.aux_sym_3239 a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using aux_sym_9906.aux_sym_9225 t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.aux_sym_1657 i)⟩
      have := aux_sym_9906.aux_lem_33439 t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, aux_sym_9899⟩ := aux_sym_9906.log_card_ne_zero_lem_4 t T T₀ hD F y h0 hact
  have aux_sym_3246 := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at aux_sym_3246
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end aux_sym_4249.AuxNs65
