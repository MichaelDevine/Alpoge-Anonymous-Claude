import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetTraceLe3
import Proofs.General.AuxLemmas520
import Proofs.Matrix.MatrixFinrankSubmodule
import Proofs.Polynomial.PolyMatrixDetLe3

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5
open aux_sym_9078 aux_sym_9078.aux_sym_7320 Polynomial IntermediateField
theorem aux_sym_9478 (k R : ℕ) : aux_sym_3620.E k R ≤ A k R := by
  have t : ∀ x j, aux_sym_3620.aux_sym_8248 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [aux_sym_3620.aux_eq_lem_13993, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [aux_sym_3620.aux_eq_lem_13095, A, Function.iterate_succ_apply']
    exact (t _ _).trans ((ack_mono_right 4 (show _ ≤ ack 2 (A k R) by rw [ack_two]; omega)).trans (ack_ack_lt_ack_max_add_two 4 2 _).le)
theorem aux_decl_229 {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [adjoin.finrank (h.isIntegral p).tower_top]
  exact (natDegree_le_of_dvd (minpoly.dvd ℚ z (p := X ^ n - C 1) (by simp [h.pow_eq_one])) (X_pow_sub_C_ne_zero p 1)).trans_eq
    natDegree_X_pow_sub_C
theorem aux_decl_290 (g M : ℕ) : Fintype.card (Equiv.Perm (aux_sym_6119 g M)) ≤ (M ^ (g + g)).factorial := by simp [Fintype.card_perm]
theorem aux_sym_180 {g R : ℕ} (h : g + g ≤ R) : Fintype.card (aux_sym_6975 g) ≤ R := by simpa using h
variable [Sc]
theorem aux_decl_580 {S : AuxStruct232} {β : Type} {F : β → AuxStruct232} {P : β → Prop} (j : ℕ) (o : ∃ c, P c)
    (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (aux_sym_3620.E j R) ∧ P c) : aux_sym_2678 S (Nat.add j 2) F P :=
  .aux_sym_1392 o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (aux_sym_9478 j R), x.2⟩
theorem aux_sym_9858 (g : ℕ) (c : ℝ) (hc : 0 < c) : aux_sym_2678 ((aux_sym_10453 g).aux_decl_400 (aux_sym_9554 c)) 4 aux_sym_9554 (aux_sym_2926 fun h : aux_sym_448 => h g c hc) :=
  aux_decl_580 2 (aux_lem_11003 g c hc) fun R b s => (aux_lem_20946 g c hc R b s.1 ((le_abs_self _).trans s.2)).imp fun _ h =>
    ⟨(abs_of_pos (inv_pos.2 h.2.1)).trans_le h.1, h.2⟩
theorem aux_sym_4813 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) (hc : 0 < c) :
    aux_sym_2678 ((aux_sym_10453 (Fintype.card κ)).aux_decl_400 (aux_sym_9554 c)) 7 aux_sym_10453 (aux_sym_2926 fun h : aux_sym_7618 => h κ c hc) :=
  aux_decl_580 5 (aux_lem_3321 κ c hc) fun R b s => let ⟨C, l, h⟩ := aux_lem_13601 κ c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨max C 0, (abs_of_nonneg (le_max_right _ _)).trans_le (max_le l (Nat.cast_nonneg _)), fun Q χ ν 𝒜 w n a A m e i j =>
      (h Q χ ν 𝒜 w n a A m e i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) n.le)⟩
theorem aux_sym_619 (κ : Type) [Fintype κ] [DecidableEq κ] : aux_sym_2678 (aux_sym_10453 (Fintype.card κ)) 4 aux_sym_10453 (aux_sym_2926 fun h : aux_sym_2859.aux_sym_8426 => h κ) :=
  aux_decl_580 2 (aux_sym_2859.Z.aux_sym_619 aux_sym_2859.aux_decl_167 aux_sym_2859.Z.aux_sym_7014 κ) (aux_sym_2859.Z.aux_lem_2048 aux_sym_2859.aux_decl_167 κ)
theorem aux_sym_4651 (o : aux_sym_2197) (g : ℕ) (c : ℝ) (hc : 0 < c) : aux_sym_2678 ((aux_sym_10453 g).aux_decl_400 (aux_sym_9554 c)) 15 aux_sym_10453 (aux_sym_2926 fun h : aux_sym_2197 => h g c hc) :=
  aux_decl_580 13 (o g c hc) fun R b s => aux_lem_1362 aux_lem_3471 aux_lem_31111 g c hc R b s.1 ((le_abs_self _).trans s.2)
theorem aux_sym_8421 (h2 : AuxNs459) (d : auxDef_7556) (f : aux_sym_2859.aux_sym_5369) (g M c 𝒯) (b : Base g M c 𝒯) (hM : 0 < M) :
    aux_sym_2678 ((aux_sym_10453 M).aux_decl_400 (aux_sym_10453 (M ^ (2 * g)))) 3 aux_sym_10453 (aux_sym_2926 fun h : aux_sym_7320.aux_sym_3388 => h g M c 𝒯 b hM) :=
  aux_decl_580 1 (T.aux_sym_8421 h2 d f g M c 𝒯 b hM) fun R B s => T.aux_lem_29138 h2 d f g M c 𝒯 b hM R B s.1 s.2
theorem aux_decl_362 (g : ℕ) (c : ℝ) (hc : 0 < c) : aux_sym_2678 ((aux_sym_10453 g).aux_decl_400 (aux_sym_9554 c)) 6 aux_sym_9554 (aux_sym_2926 fun h : AuxNs76 => h g c hc) :=
  aux_decl_580 4 (aux_lem_1878 g c hc) fun R b s => let ⟨x, η, l, h⟩ := aux_lem_1134.2.2.2.2.1 g c hc R b s.1 ((le_abs_self _).trans s.2)
    ⟨x, (abs_of_pos (inv_pos.2 h.1)).trans_le l, η, h⟩
theorem aux_sym_5190 (aux_sym_10261 : aux_sym_10314.auxDef_369) (aux_sym_3555 : aux_sym_10314.auxDef_12687) (g : ℕ) : aux_sym_10314.AuxNs1460 (aux_sym_326 2) (aux_sym_10453 g) fun M => ∃ 𝒯, aux_sym_9078.AuxNs5727 g M 𝒯 := by
  obtain ⟨c, hc, mv⟩ := aux_sym_3555 g
  obtain ⟨c', η, h1, h2, h3, h4⟩ := aux_decl_362 g c hc
  obtain ⟨M₀, m0, l⟩ := aux_sym_10261 g c' h1
  exact ⟨M₀, m0, fun M hM d => let ⟨f, 𝒯, b⟩ := l M hM d; ⟨𝒯, hM, f, c, c', η, h1, h2, h3, mv, h4, b⟩⟩
end aux_sym_4729.aux_sym_10314.IntermediateFieldPolyNs5
