import Proofs.Derivation.DerivationMvpolyPoly21
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly34
set_option autoImplicit false

namespace aux_sym_7646.G
open IntermediateFieldValuationNs29
theorem aux_lem_9199 : AuxStruct148 → AuxNs3464 → auxDef_8023 → auxDef_3096 → derivationPolyAevalDef_2 → polySubalgebraAevalDef_2 → auxDef_12549 := by
  intro o aux_sym_5243 aux_sym_741 cr aux_sym_1771 aux_sym_6762 N r K R _ _ _ _ x x' ψ v v' G O aux_sym_7136
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have aux_sym_4243 : aux_sym_9017.AuxStruct153 z D := ⟨aux_lem_433 g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := aux_sym_82 g (tb.1.transcendental 0)
  have h_step_18874 := aux_sym_82 g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, aux_sym_3⟩, h⟩ := aux_sym_5243 N K R x O x0 aux_sym_7136
  obtain ⟨B', e', -, ⟨l, aux_sym_7933, aux_sym_2765⟩, h'⟩ := aux_sym_5243 N K R x' O h_step_18874 aux_sym_7136
  have f := aux_sym_53 g i0 ((h i i0).1 aux_sym_3)
  have := aux_sym_4111 f
  have nm := (aux_sym_741 N 2 K R x z D O v aux_sym_4243 aux_sym_7136).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := aux_sym_6762 N K R B O (fun j => x' j / x' l) d nm aux_sym_2765 fun U aux_sym_1596 m j => by_contra fun n => by
    have aux_sym_1670 (c : K) : algebraMap K R c ∈ U := (aux_sym_1596 _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := aux_sym_5243 N K R x U x0 aux_sym_1670
    obtain ⟨A', a', dA, -, k'⟩ := aux_sym_5243 N K R x' U h_step_18874 aux_sym_1670
    have my := (k' l aux_sym_7933).1 m
    have nm' := (aux_sym_741 N 2 K R x' z D U v' aux_sym_4243 aux_sym_1670).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := aux_sym_216 o.aux_sym_1466 aux_sym_4243.fg tb aux_sym_1596 dA f (aux_sym_53 g' aux_sym_7933 my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := aux_sym_741 N 2 K R x z D U v aux_sym_4243 aux_sym_1670
    have le : A ≤ B := (k i i0).2 B aux_sym_1596 ((h i i0).1 aux_sym_3)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have aux_sym_4542 (j) : w j ∈ GeneralTypeCaseInternal.aux_sym_141 K x' U := by
      rw [← a']
      exact s j
    exact (aux_sym_1771 K R U z w u D aux_sym_4243 p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v aux_sym_4243 aux_sym_1670 N r x' ψ u w G c aux_sym_4542)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l aux_sym_7933).2 B d key)
end aux_sym_7646.G
