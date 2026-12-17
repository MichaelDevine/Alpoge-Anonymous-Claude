import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldFinsetCardExists

set_option autoImplicit false
namespace AuxNs2186.AuxNs2683.W
open Set
open AuxNs2186.W (aux_sym_5701 E aux_sym_9049 aux_sym_2508)
theorem aux_lem_16526 (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : aux_sym_5701 7 3 s (s ^ 4 + 1) := .aux_decl_289 (.pow .aux_decl_256 .aux_sym_373)
  have n : aux_sym_5701 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.aux_decl_256 le_rfl) (.mul (.aux_decl_256 le_rfl) (.mul (.aux_decl_256 le_rfl) (.mul t t)))
  exact aux_sym_5701.mono (j := 9) (.add (.pow .aux_sym_373 n) (.mul n (aux_sym_5701.add t t).mono))
theorem aux_sym_4356 (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) (aux_sym_2449 : AuxNs2186.W.auxDef_5143) : AuxNs2186.W.cardDef_10 := by
  refine ⟨_, aux_lem_16526, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ ξ top cs x1 rel aux_sym_3836
  obtain ⟨μ, _, w, aux_sym_1713, r1, r2, aux_sym_1252⟩ := aux_decl_200 (n := s ^ 4) ξ
  replace aux_sym_1713 := aux_sym_1713.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, aux_sym_8663, ch⟩ := aux_decl_144 w
  have d := aux_sym_10414 k K
  have d1 : ∀ a, aux_sym_9049 k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, aux_sym_9049 k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, aux_sym_9049 k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases aux_sym_1252 i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have aux_sym_5663 := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos aux_sym_1713), x, r1.trans aux_sym_8663, ((d ι _ ξ x _ _).2.1 aux_sym_5663).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ aux_sym_1713))),
    fun m g h => aux_sym_2449 k K fg σ z D aux_sym_4243 ι ξ top s m g x1 rel aux_sym_3836 fun O u y i aux_sym_6357 c => ?_⟩
  obtain ⟨b, aux_sym_3389, aux_sym_7225, hb⟩ := ch O
  have aux_sym_8300 := (aux_sym_3308 k K fg σ O u i aux_sym_6357).2.1
  rcases c with ⟨c1, c2, aux_sym_10146⟩ | c
  · choose J aux_sym_5952 using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (aux_sym_10146.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext aux_sym_5952
    exact h O b J ⟨⟨aux_sym_3389, aux_sym_7225, u, i, aux_sym_6357, fun j n => hb _ (r1 (c1 j n)) (aux_sym_8300 j)⟩, .inl aux_sym_10146⟩
  · have aux_sym_6707 : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J aux_sym_5952 using fun a => hb (u a) (aux_sym_6707 a) (aux_sym_8300 a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext aux_sym_5952
    exact h O b J ⟨⟨aux_sym_3389, aux_sym_7225, _, i, aux_sym_6357, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => aux_sym_8663 (aux_sym_6707 j), i, aux_sym_6357⟩⟩
end AuxNs2186.AuxNs2683.W
