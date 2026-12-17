import Proofs.General.AuxLemmas1036
import Proofs.MvPolynomial.MvpolyPolyAlgHom35

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_4970
open Set AuxNs924 MvPolynomial
attribute [local irreducible] aux_sym_9569
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : aux_sym_4578 K} {α β : Type} [AuxNs165 K α] [AuxNs165 K β] {w : T.W} (a : α)
variable (ρ : ∀ w, aux_sym_3505 (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : aux_decl_368 K α ≤ R) (q : aux_decl_368 K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * aux_decl_368 K β + 14] R) w (a, AuxNs165.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      AuxNs165.e b' j = z ∧ ∀ i, AuxNs165.e (K := K) b i ∈ aux_sym_676 (aux_sym_7644 R a) → AuxNs165.e (K := K) b' i ∈ aux_sym_676 (aux_sym_7644 R a) := by
  have l : aux_decl_368 K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show aux_decl_368 K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * aux_decl_368 K β + 14 = 9 + (7 * aux_decl_368 K β + 5) by omega, Function.iterate_add_apply] at h
  have := aux_lem_15846 ρ o (aux_sym_6438 le_rfl _) (aux_sym_6438 (y := ack 4 R) (l.trans (le_trans (by omega) (aux_decl_362 le_rfl))) (7 * aux_decl_368 K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := aux_decl_72 (ρ w) (ρ w) (c w w) (((aux_lem_8175 R).image _).union (finite_range _)) (AuxNs165.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (AuxNs165.e (K := K) (α := β)).surjective b'
  refine ⟨b', aux_lem_19064 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (aux_lem_29683 ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) aux_sym_65 _ (up (aux_sym_60 (k := 0) (aux_sym_363 (.inr ⟨j, by simp, rfl⟩)) (aux_sym_363 (.inl (.inr ⟨.inr (), rfl⟩)))) (aux_sym_6438 o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, AuxNs165.e (K := K) b i) w (a, AuxNs165.e (K := K) b' i) := aux_lem_19064 l (t.mono (aux_lem_29683 (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := mvpoly_lem_295 (σ := AuxNs165.ι K (α × K)) (aux_sym_738 (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [aux_sym_4729.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, eval_eq_of_mvpoly_lem_8] at s ⊢
  exact this.1 s
theorem aux_lem_25219 (o : ∀ w, One (T.r w)) : aux_sym_4729.K.auxDef_6781 T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => aux_sym_62 (x := (ack 4)^[7 * aux_decl_368 K β + 14] R') a (o w) (aux_sym_6438 (by omega) _)
    (aux_sym_6438 (x := aux_decl_368 K α + 1) (y := ack 4 R') (le_trans (by omega) (aux_decl_362 u)) (7 * aux_decl_368 K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * aux_decl_368 K β + 14] R')) = (ack 4)^[7 * aux_decl_368 K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (aux_decl_396 (le_refl R) le_rfl).trans (aux_sym_1912 (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (aux_sym_1912 (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (AuxNs165.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, AuxNs165.e (K := K) b' j ∈ aux_sym_676 (aux_sym_7644 ((ack 4)^[(7 * aux_decl_368 K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, aux_lem_9572 a fun j => aux_subset_lem_40 (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (aux_sym_6438 le_rfl ((7 * aux_decl_368 K β + 16) * s.card)) (AuxNs165.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (aux_sym_6438 (by omega) _) (aux_sym_6438 p _) (aux_sym_6438 q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (aux_lem_18997 v1 (aux_sym_6438 le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => aux_subset_lem_40 (aux_sym_6438 le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, AuxNs165.e (K := K) b j ∈ aux_sym_676 (aux_sym_7644 ((ack 4)^[7 * aux_decl_368 K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => AuxNs165.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := aux_le_lem_5608 (K := K) a (aux_sym_6438 p (7 * aux_decl_368 K β + 16))
  have g := aux_sym_6438 l (7 * aux_decl_368 K β + 16)
  exact ⟨aux_lem_9572 a fun j => aux_subset_lem_40 (n _ (by omega)) (t b h j), (aux_sym_4293 (poly_le_lem_56 u).1 _ t (AuxNs165.e (K := K) (α := β)).injective.injOn).2.trans
    ((aux_sym_32 (v.trans (Nat.le_add_right _ 2)) ((aux_sym_6438 q _).trans ((aux_sym_2349 5 _).trans (Nat.le_add_right _ 2)))).trans ((aux_le_lem_1168 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (aux_decl_362 (le_refl ((ack 4)^[7 * aux_decl_368 K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem aux_lem_6471 : aux_sym_4729.K.auxDef_5996 := aux_lem_25219 (T := auxDef_12410) (fun _ => aux_eq_lem_10982) (fun _ _ => aux_eq_lem_5874) fun _ => complex_eq_lem_136
end aux_sym_4729.aux_sym_4970
