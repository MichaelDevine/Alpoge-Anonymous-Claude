import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_5409 : auxDef_4488 := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.fld_2218
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.fld_1594 k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.fld_1076 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.aux_sym_3803 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : aux_sym_9762 k F) (P' : aux_sym_9762 (AlgebraicClosure F) G),
      (∀ f, P'.aux_sym_61 (algebraMap F G f) = P.aux_sym_61 f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.aux_sym_1768 _ _ P', c.aux_sym_1768 _ _ P]
      unfold aux_sym_9762.aux_decl_218
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := aux_eq_lem_1796 (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.aux_sym_1768 _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            aux_sym_4310 := fun e => ?_
            aux_sym_9579 := c.fld_2046 k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            aux_sym_7738 := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            aux_sym_1508 := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.fld_2684 F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end aux_sym_5167.AuxNs6291.AuxNs417
