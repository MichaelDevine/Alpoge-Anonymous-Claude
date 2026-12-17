import Proofs.Padic.PadicMatrixTraceEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs1318
open Matrix L
open aux_sym_7836 (aux_sym_10647 aux_sym_3395)
open W (aux_sym_816 auxDef_194)
variable {D : AuxStruct54} {M N : ℕ}
def aux_sym_995 (D : AuxStruct54) : Subgroup (∀ l : aux_sym_7730, aux_sym_9710 D.n l) where
  carrier := {a | ∀ M, 0 < M → ∃ q ∈ Q D, ∀ l : aux_sym_7730, (a l)⁻¹ * aux_sym_8265 l q ∈ AuxNs6851 D M l}
  one_mem' _ _ := ⟨1, one_mem _, fun l => by simp⟩
  mul_mem' {a b} p q M m := by
    obtain ⟨y, aux_sym_2778, y2⟩ := q M m
    obtain ⟨N, n⟩ := aux_exists_lem_493 y
    obtain ⟨x, x1, aux_sym_9368⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x * y, mul_mem x1 aux_sym_2778, fun l => ?_⟩
    convert mul_mem (y2 l) (mem_of_norm_lem_12 n.1 (mem_of_prime_lem_57 aux_sym_2778 l) ((aux_iff_lem_142 n.1).2 n l) (aux_sym_9368 l)) using 1
    rw [map_mul, Pi.mul_apply]; group
  inv_mem' {a} p M m := by
    obtain ⟨y, aux_sym_2778, y2⟩ := p 1 one_pos
    obtain ⟨N, n⟩ := aux_exists_lem_493 y
    obtain ⟨x, x1, aux_sym_9368⟩ := p (M * N ^ 2) (mul_pos m (pow_pos n.1 2))
    refine ⟨x⁻¹, inv_mem x1, fun l => ?_⟩
    convert mem_of_norm_lem_12 n.1 (mul_mem (aux_mem_lem_2624 (y2 l)) (inv_mem (mem_of_prime_lem_57 aux_sym_2778 l))) (one_mul (‖(N : ℚ_[l])‖⁻¹) ▸ aux_lem_9406 (aux_lem_27778 (y2 l))
      (aux_lem_32661 ((aux_iff_lem_142 n.1).2 n l)) one_pos.le (by positivity)) (inv_mem (aux_sym_9368 l)) using 1
    rw [map_inv, Pi.inv_apply]; group
theorem le_of_prime_lem_84 (aux_sym_2719 : auxDef_9297) (l : ℕ) [Fact l.Prime] : aux_sym_9965 D.L ℚ_[l] ≤ G D.L ℚ_[l] := by
  obtain ⟨C, h⟩ := aux_sym_2719 (D.n + 2)
  exact (h _ D.L _ (aux_sym_10744 l) _ ⟨le_rfl, (inv_mul_cancel₀ ((aux_sym_10744 l).ν.ne_zero (mul_ne_zero
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (det_ne_zero_lem_7 D.mem)))).ge⟩).1
theorem comap_le_lem_8 (aux_sym_1539 : E.auxDef_6171) (aux_sym_2719 : auxDef_9297) (s : auxDef_194 D) (l : aux_sym_7730) : aux_sym_9965 D.L ℚ_[l] ≤ (aux_sym_995 D).comap (MonoidHom.mulSingle _ l) := by
  refine (Subgroup.closure_le _).2 fun g ⟨y, aux_sym_2778, y2⟩ M m => ?_
  obtain ⟨p, aux_sym_838, hp⟩ := Nat.exists_infinite_primes (l.1 + 3)
  haveI := Fact.mk hp
  have c : p.Coprime l := (Nat.coprime_primes hp l.2).2 (by omega)
  obtain ⟨e, M', d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m.ne' l l.2.ne_one
  obtain ⟨B, aux_sym_9577, hB⟩ := (Set.finite_range fun x : Fin D.n × Fin D.n => g⁻¹.1 x.1 x.2).isBounded.exists_pos_norm_le
  have o := aux_lem_9971 (p := l) (mul_pos m l.2.pos)
  obtain ⟨α, ⟨a1, ⟨j, a2⟩, a3⟩, aux_sym_6438⟩ := aux_sym_1539 D l (p * M') y (aux_sym_6833 s) (mul_pos hp.pos (Nat.pos_of_mul_pos_left m))
    (c.mul_left (l.2.coprime_iff_not_dvd.2 d).symm) aux_sym_2778 _ (div_pos o aux_sym_9577)
  obtain ⟨q, aux_sym_1323, rfl⟩ := eq_of_prime_coprime_lem_3 p (by omega) a1 c (dvd_mul_right _ _) a3
  refine ⟨q, aux_sym_1323, fun l' => ?_⟩
  rw [MonoidHom.mulSingle_apply]
  obtain rfl | o' := eq_or_ne l' l
  · rw [Pi.mulSingle_eq_same]
    have t := aux_sym_8736.mul (v := aux_sym_10744 l') (A := g⁻¹.1) (B := (aux_sym_8265 l' q).1 - g.1) (fun i j => hB _ ⟨(i, j), rfl⟩)
      (fun i j => (y2 ▸ aux_sym_6438 i j :).le) aux_sym_9577.le (div_pos o aux_sym_9577).le
    rw [mul_div_cancel₀ _ aux_sym_9577.ne', mul_sub, g.inv_mul] at t
    exact aux_lem_12616 (norm_nonneg _) (aux_lem_18451 _) (mul_mem (inv_mem (le_of_prime_lem_84 aux_sym_2719 _ (Subgroup.subset_closure ⟨y, aux_sym_2778, y2⟩))) (mem_of_prime_lem_57 aux_sym_1323 _))
      (of_matrix_lem_337 t (norm_le_lem_221 (dvd_mul_right _ _))) (of_matrix_lem_118 t o.le ((norm_le_lem_221 (dvd_mul_left _ _)).trans_lt Padic.norm_p_lt_one)
        (g⁻¹ * aux_sym_8265 l' q).mul_inv aux_lem_25994)
  · have c' := (Nat.coprime_primes l'.2 l.2).2 fun e => o' (Subtype.ext e)
    have u := Padic.norm_natCast_eq_one_iff.2 c'
    rw [Pi.mulSingle_eq_of_ne o', inv_one, one_mul]
    exact aux_lem_12616 (norm_nonneg _) (aux_lem_18451 _) (mem_of_prime_lem_57 aux_sym_1323 _) (of_matrix_lem_337 (norm_of_prime_coprime_lem a3 c') ((norm_le_lem_221 (dvd_mul_left _ _)).trans (by simp [u])))
      (of_matrix_lem_337 ((aux_iff_lem_142 a2.1).2 a2 l').2 (by simp [u]))
theorem aux_sym_7138 (aux_sym_1539 : E.auxDef_6171) (aux_sym_2719 : auxDef_9297) : AuxNs3054 := fun D s T g M m a b => by
  refine (?_ : g ∈ aux_sym_995 D) M m
  induction T using Finset.induction_on generalizing g with
  | empty => exact (funext fun l => b l (by simp) : g = 1) ▸ one_mem _
  | insert l T n ih =>
    convert mul_mem (Subgroup.mem_comap.1 (comap_le_lem_8 aux_sym_1539 aux_sym_2719 s l (a l (by simp)))) (ih (Function.update g l 1)
      (fun l' c => by rw [Function.update_of_ne (by rintro rfl; exact n c)]; exact a l' (by simp [c]))
      fun l' c => by by_cases e : l' = l <;> [(subst e; simp); (rw [Function.update_of_ne e]; exact b l' (by simp [c, e]))]) using 1
    funext l'
    rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
    obtain rfl | e := eq_or_ne l' l <;> simp [*]
end aux_sym_6671.aux_sym_6929.AuxNs1318
