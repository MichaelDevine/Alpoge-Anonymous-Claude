import Proofs.Prime.RingHomCoprime
import Proofs.Polynomial.PolyIdealLocalRingEqZero

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2206.R
open aux_sym_6390.E

theorem aux_lem_14965 : ringHomCoprimeDef_4 := fun p V n R _ t hp _ v g S _ ι c => by
  obtain ⟨-, _, -⟩ := (aux_sym_7045 p n R t hp g).2 S ι c
  obtain ⟨c, i⟩ := aux_iff_lem_1207.1 c
  have := g.2.2
  have := aux_sym_9991 i
  obtain ⟨k, _, _, y, -, z⟩ := aux_decl_597 hp (aux_lem_29786 ι t ▸ (aux_lem_14480 g.1).comp i.aux_sym_4369) (r := 1) (mt aux_lem_436.2 one_ne_zero)
  cases nonempty_fintype k
  have := (CharP.charP_iff_prime_eq_zero hp).2 z
  have d : p ∣ Fintype.card k := (CharP.cast_eq_zero_iff _ p _).1 (FiniteField.cast_card_eq_zero _)
  obtain ⟨M, e⟩ := Nat.exists_eq_add_of_lt (Fintype.one_lt_card (α := k))
  obtain ⟨ω, h⟩ := IsCyclic.exists_monoid_generator (α := rootsOfUnity (1 + M) S)
  refine ⟨1 + M, ω.1, .of_dvd_right (e ▸ d) (by simp), (mem_rootsOfUnity' _ _).1 ω.2, fun x x' a r l =>
    (of_ring_hom_lem_79 hp g c i).1 V (x'.comp (Subring.subtype _)) (x.comp (Subring.subtype _)) v.toIsHausdorff (fun q τ b u => ?_) ⟨r, l⟩⟩
  replace u : τ.1 ^ q = τ := congrArg Subtype.val u
  have := eq_of_ring_hom_lem_56 b (by rw [pow_right_comm, u]) u y z ((map_pow y _ _).trans (FiniteField.pow_card _))
  rw [e, pow_succ, mul_left_eq_self₀] at this
  show x' τ.1 = x τ.1
  rcases this with w | w
  · obtain ⟨m, w⟩ := h (rootsOfUnity.mkOfPowEq _ w)
    rw [← show ω.1.1 ^ m = τ.1 from congrArg (·.1.1) w, map_pow, map_pow, a]
  · rw [w, map_zero, map_zero]

end aux_sym_6671.aux_sym_2206.R
