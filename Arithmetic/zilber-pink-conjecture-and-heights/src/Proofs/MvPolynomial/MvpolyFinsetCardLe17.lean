import Proofs.NumberField.NumberFieldMatrixFinrank50
import Proofs.MvPolynomial.MvpolyPolyFinsetLe2
import Proofs.NumberField.NumberFieldDerivationMvpolyEq12

set_option autoImplicit false
namespace aux_sym_4729.Z.AuxNs2714
open aux_sym_9078.aux_sym_3096 MvPolynomial AuxNs893.AuxNs643
open aux_sym_3620 (aux_sym_8248)

theorem aux_sym_273 {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem aux_sym_2745 {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem aux_lem_13237 : complexCardDef_3 := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (aux_sym_3620.aux_le_lem_8309 3 _).trans (g _)
  have aux_sym_8675 : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (aux_sym_8675 n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (aux_lem_1501 ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, aux_lem_26195 (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, aux_sym_4537⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => aux_sym_2745 (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := aux_exists_lem_159 st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, aux_injective_lem_20 h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := aux_sym_4537 _ (aux_sym_1225 (aux_lem_30603 h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (aux_sym_273 (aux_sym_8675 i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ aux_sym_8995 Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem aux_le_lem_3308 (k R : ℕ) : aux_sym_8248 k (R + 1) ≤ AuxNs924.aux_sym_9569^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (AuxNs924.aux_sym_32 (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact AuxNs924.aux_sym_32 (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem aux_sym_1982 : auxDef_9219 := fun k _ s R w z b l ⟨Q, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ aux_sym_8995 some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at aux_sym_1492 aux_sym_4257
  have c : AuxStruct76 (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => aux_sym_2745 (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (aux_sym_2249.aux_decl_233 _ _ _ _ p).1)),
      Option.rec (aux_sym_10453.mono aux_sym_1323 R.le_succ) fun a => (aux_lem_27073 none (some a)).mono (by omega),
      Option.rec aux_sym_1492 fun a => by simp [aux_sym_8995], Option.rec aux_sym_4257 fun a => by simp, fun _ => rfl⟩
  have := (aux_sym_2832.aux_sym_7288.aux_sym_2880.aux_le_lem_1191 _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((aux_le_lem_3308 12 R).trans (AuxNs924.aux_le_lem_5047 b))) (add_nonneg (aux_sym_9449 _) zero_le_one)))
  rw [aux_sym_2832.aux_sym_7288.aux_sym_2880.aux_sym_9766, div_le_iff₀ aux_sym_295, aux_sym_2832.aux_sym_7288.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ aux_sym_295.ne'] at this
  exact this

end aux_sym_4729.Z.AuxNs2714
