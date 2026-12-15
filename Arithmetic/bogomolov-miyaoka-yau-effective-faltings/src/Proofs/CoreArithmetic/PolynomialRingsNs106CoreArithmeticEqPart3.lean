import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_4160 : IsMatrixLinearEqPred558 := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.val_fld_5046
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.val_fld_3606 k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.val_fld_2410 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.val_fld_2250 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : Place k F) (P' : Place (AlgebraicClosure F) G),
      (∀ f, P'.nat_deg_exists_lem (algebraMap F G f) = P.nat_deg_exists_lem f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.val_fld_892 _ _ P', c.val_fld_892 _ _ P]
      unfold Place.suppSumProdDef
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := artin_galois_eq_lem_1044 (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.val_fld_892 _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            core_arithmetic_prop_lem_1492 := fun e => ?_
            finrank_mem_lem_8 := c.val_fld_4672 k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            card_le_lem_860 := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            deriv_sum_eq_of_coeff_lem := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.val_fld_6060 F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
