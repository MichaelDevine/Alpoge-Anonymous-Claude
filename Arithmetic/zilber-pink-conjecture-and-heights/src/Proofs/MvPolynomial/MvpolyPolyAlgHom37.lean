import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.MvPolynomial.MvpolyRingHomFinsetLe4

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_4970
open Set AuxNs924
variable {K : Type} [Field K] {R k : ℕ}
theorem aux_lem_8175 [CharZero K] (R : ℕ) : {z : K | aux_sym_1701 R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem aux_lem_23133 (h : 2 ≤ R) : aux_sym_9391 fun c => {z : K | aux_sym_1701 (aux_sym_9569^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → aux_sym_1701 (aux_sym_9569^[c] R) (z : K) := fun c z a =>
    have := h.trans (aux_sym_2349 c R); aux_lem_17504 (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨aux_sym_8505 p (aux_sym_2349 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using aux_lem_24486 (i _ (-1) (by simp)) p (h.trans (aux_sym_2349 _ R)),
    fun b q => ⟨aux_lem_16060 p q (h.trans (aux_sym_2349 _ R)), aux_lem_24486 p q (h.trans (aux_sym_2349 _ R))⟩⟩
variable {T : aux_sym_4578 K} {α β : Type} [AuxNs165 K α] [AuxNs165 K β] {w w' : T.W} {a a' : α}
theorem aux_lem_18997 {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (aux_sym_2248 p l) (aux_sym_2248 q l)
theorem aux_lem_19064 (c : aux_decl_368 K α ≤ 2 * R) (h : AuxNs149 (T.r w) (T.r w') (aux_decl_224 ((ack 4)^[5] R) (aux_sym_9687 {z | aux_sym_1701 R z} (AuxNs165.e a) (AuxNs165.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + aux_decl_368 K α + 1 + (R + 1) ^ aux_decl_368 K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := aux_decl_362 (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (aux_decl_368 K α)).trans ((pow_mul 2 _ _).ge.trans
      (aux_decl_67 (aux_decl_396 (y := ack 4 R) (by omega) (by omega))))
    have := aux_decl_362 (aux_decl_362 (aux_decl_362 b))
    have := aux_decl_362 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (aux_sym_911 _ _ p.1 p.2) l) _ (up (aux_sym_911 _ _ q.1 q.2) l)
variable (ρ : ∀ w, aux_sym_3505 (T.r w))
include ρ
theorem aux_lem_15846 (o : 2 ≤ R) (l : R ≤ k) (c : aux_decl_368 K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    AuxNs149 (T.r w) (T.r w') (aux_decl_224 k (aux_sym_9687 {z | aux_sym_1701 R z} (AuxNs165.e a) (AuxNs165.e a'))) := by
  have b := aux_decl_362 (le_refl k)
  have e := aux_decl_67 (aux_decl_396 (x := 2 * k + 2 + 1) (z := aux_decl_368 K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (AuxNs165.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, aux_sym_1701 (aux_sym_9569^[4 * 2 ^ ((2 * k + 2 + 1) * (aux_decl_368 K α + 2))] R)
      (P.coeff m)) → AuxNs30 ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (aux_sym_6438 (aux_decl_67 (y := ack 4 k) (by omega)) 7), fun m => aux_sym_8505 (p.2 m)
        ((aux_le_lem_1168 _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := aux_sym_6438 l 4
          omega) (aux_decl_362 (aux_decl_362 (aux_decl_362 (aux_decl_362 (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine of_mvpoly_card_lem_11 _ _ (ρ w) (ρ w') (aux_lem_23133 o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem aux_exists_lem_520 (o : 2 ≤ R) (p : aux_decl_368 K α ≤ R) (q : aux_decl_368 K β ≤ R) (h : Eqv T ((ack 4)^[7 * aux_decl_368 K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * aux_decl_368 K β + 14 = 9 + (7 * aux_decl_368 K β + 5) by omega, Function.iterate_add_apply] at h
  have := aux_lem_15846 ρ o (aux_sym_6438 le_rfl _) (aux_sym_6438 p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := aux_decl_72 (ρ w) (ρ w') (c w w') (((aux_lem_8175 R).image _).union (finite_range _)) (AuxNs165.e b) Finset.univ _ this
  refine ⟨AuxNs165.e.symm b', aux_lem_19064 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (aux_lem_29683 ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (AuxNs165.e.apply_symm_apply b').symm i)⟩]
theorem aux_lem_15294 : aux_sym_4729.K.aux_sym_1728 T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  aux_exists_lem_520 ρ c (by omega) p q (aux_lem_18997 h (aux_sym_1912 (by omega) (by omega)))
end aux_sym_4729.aux_sym_4970
