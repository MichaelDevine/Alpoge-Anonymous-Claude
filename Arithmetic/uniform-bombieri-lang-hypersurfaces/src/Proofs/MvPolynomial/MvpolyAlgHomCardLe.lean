import Proofs.General.AuxModule88
import Proofs.MvPolynomial.MvpolyCardCoeff3
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace AuxNs3482.B
open MvPolynomial aux_sym_1217.aux_sym_7037 aux_sym_1217.AuxNs333 Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.aux_sym_6938 (h : 3 * g + 5 ≤ k) : auxDef_6344 (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : auxDef_6344 (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem AuxStruct302.aux_decl_348 (F : AuxStruct302 g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, aux_sym_388 k (p i) ∧ constantCoeff (p i) = 0) (f : AuxNs3832 fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, aux_sym_388 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.aux_decl_348 i
  obtain ⟨P, o, s, e⟩ := F.aux_sym_242 (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, aux_sym_8407, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := aux_sym_6938 h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : aux_sym_388 K P := aux_lem_8377 s
  have aux_sym_2422 : aux_sym_388 (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (aux_sym_2441 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, aux_lem_8377 ((aux_sym_3452 _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 aux_sym_2422 p fun i => (b i).1) ?_, (aux_sym_5461 (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := aux_le_lem_4708 0 K
  have : k ≤ T 0 K := aux_sym_8093 0
  have : Nat.card (Option σ) ≤ T 0 K := aux_sym_8093 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine aux_decl_769 8 0 ?_
  repeat' first | exact Le.aux_decl_256 (by with_reducible assumption) | (apply Le.aux_lem_283; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem AuxStruct302.aux_sym_216 (F : AuxStruct302 g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, aux_sym_388 k (p i) ∧ constantCoeff (p i) = 0) → (AuxNs3832 fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, aux_sym_388 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := aux_sym_6938 h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := aux_ne_lem_49 (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.aux_decl_348 (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, aux_lem_8377 r (aux_le_lem_5015 le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.aux_sym_242 (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, aux_sym_3389, aux_sym_8407, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := aux_sym_283 o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨aux_lem_8377 (aux_lem_2348 (aux_lem_8377 (b i).1)
        (aux_sym_1517 (aux_sym_10347 (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem aux_sym_1389 : auxDef_4396 := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.aux_sym_216 _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨aux_lem_8377 (aux_sym_768 i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, aux_lem_8377 b (aux_decl_548 (aux_le_lem_10082 (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .aux_decl_256 (aux_le_lem_4708 0 g)
  exact aux_decl_769 10 0 (.pow (.add (.mul .aux_sym_373 x) .aux_sym_373) (.pow (.add (.mul .aux_sym_373 (.pow (.add (.mul .aux_sym_373 x) .aux_sym_373) .aux_sym_373)) .aux_sym_373) (.aux_decl_256 (aux_sym_8093 0))))

end AuxNs3482.B
