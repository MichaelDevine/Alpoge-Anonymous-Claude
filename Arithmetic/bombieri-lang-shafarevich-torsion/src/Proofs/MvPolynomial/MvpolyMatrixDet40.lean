import Proofs.MvPolynomial.MvpolyMatrixDet19
set_option autoImplicit false

namespace AuxNs3482.C.AuxNs1804
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open Fintype (card)

theorem aux_sym_68 : aux_sym_5374 where
  mono h := fun ⟨R, b, e⟩ => ⟨R, aux_lem_6453 h b, e⟩
  var t := ⟨X (.inl t), mvpoly_lem_228 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), mvpoly_lem_228 _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, mvpoly_lem_108, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', aux_lem_22836 b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', aux_lem_18098 b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, aux_lem_20122 b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (card_sum_of_mvpoly_lem_3 b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, det_card_of_mvpoly_lem_2 b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, aux_lem_6453 (le_of_eq (by ring)) (aeval_of_mvpoly_lem_7 (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [aux_lem_6453 (Nat.le_succ _) (d t), aux_lem_6453 (Nat.le_add_left _ _) (mvpoly_lem_228 _)]
    · simp only [e, f]
      exact mvpoly_aeval_lem_69 c Q R
  aux_sym_7649 := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      aux_lem_6453 ?_ (card_sum_of_mvpoly_lem_3 (g := 1 + (N + 1) * e) fun μ => aux_lem_18098 (mvpoly_lem_228 _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (card_sum_of_mvpoly_lem_3 (g := e) fun i : Fin (N + 1) => aux_lem_6453 (by have := (μ i).2; omega)
          (aux_lem_20122 (mvpoly_lem_228 (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact aux_sym_4556
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, aux_sym_10004.aux_sym_6281]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end AuxNs3482.C.AuxNs1804
