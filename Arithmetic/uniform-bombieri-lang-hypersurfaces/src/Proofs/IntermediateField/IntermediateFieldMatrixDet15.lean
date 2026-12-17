import Proofs.IntermediateField.IntermediateFieldDerivationMatrix14
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule

set_option autoImplicit false
namespace AuxNs2186.AuxNs3332.C
open IntermediateField aux_sym_9017 AuxNs2186.AuxNs6091 Set

theorem aux_lem_4082 (aux_sym_7269 : aux_sym_9017.auxDef_10264) (h : AuxNs1888) : auxDef_5693 := by
  intro n k K _ _ _ _ z D fg aux_sym_3431 tb du gt m hm
  have e : ∀ m g, AuxNs60 D (fun _ => 1) m g ↔ ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
      ∃ u : Fin n → O, O.valuation g ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m := fun m g => forall₃_congr fun O _ _ => by
    simp only [ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
    exact ⟨fun p => (IsDiscreteValuationRing.exists_irreducible O).elim p, fun p _ _ => p⟩
  have e' : ∀ g, GT.AuxNs315 D m g ↔ AuxNs60 D (fun _ => 1) m g := fun g => Iff.trans (forall₃_congr fun O _ _ => exists_comm.trans (exists_congr fun u => by
    rw [← map_pow, O.valuation_le_iff]
    exact exists_congr fun _ => eq_comm)) (e m g).symm
  simp only [e']
  obtain ⟨l, -, g, aux_sym_6713, q⟩ := (aux_sym_7269 k K fg (Fin n) z D ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ _ z).1 gt
  have s : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → AuxNs60 D (fun _ => 1) l (a * g) := fun a p => (e l _).2 fun O d c => by
    obtain ⟨u, u1, aux_sym_8753⟩ := (q O ⟨d, c⟩).smul (γ' := 1) (mul_inv_le_one_of_le₀ (p O) zero_le)
    exact ⟨fun i => ⟨u i, u1 i⟩, aux_sym_8753.trans_eq (one_mul _)⟩
  refine h n k K z D fg aux_sym_3431 tb du (fun _ => 1) ∅ (fun _ _ => rfl) ⟨l, ⟨fun a => (tb.isAlgebraic.1 a).tower_top_of_subalgebra_le (B := (aux_sym_6290 D (fun _ => 1) l).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin _ _ ⟨_, _, s _ (aux_le_lem_7029 z · i), s 1 fun O => (map_one _).trans_le (aux_le_lem_338 z O), ?_⟩))⟩⟩ m hm
  rw [one_mul, mul_div_cancel_right₀ _ aux_sym_6713]

end AuxNs2186.AuxNs3332.C
