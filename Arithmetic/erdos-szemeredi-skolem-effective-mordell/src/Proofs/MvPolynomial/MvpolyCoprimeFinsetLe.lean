module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open MvPolynomial

theorem aux_le_lem_7650 {a b : ℤ} (h : |a| ≤ |b|) : aux_sym_17 a ≤ aux_sym_17 b := by
  unfold aux_sym_17
  apply Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
  apply max_le_max le_rfl
  rw [← Int.cast_abs, ← Int.cast_abs]
  exact_mod_cast h

theorem aux_le_lem_9370 {c : ℕ} {y : ℤ} (hy : y ≠ 0) (h : c ∣ y.natAbs) : aux_sym_17 (c : ℤ) ≤ aux_sym_17 y := by
  apply aux_le_lem_7650
  rw [Nat.abs_cast, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.2 hy) h

theorem aux_le_lem_6497 {r v : ℕ} (hr : 1 ≤ r) (aux_sym_6589 : 1 ≤ v) : 1 ≤ aux_decl_552 r v := by
  unfold aux_decl_552 aux_decl_945
  split_ifs with h
  · simpa using aux_sym_6589
  · push_neg at h
    have hrv : r ≤ v := le_trans (Nat.le_self_pow two_ne_zero r) h.le
    have hk : 0 < v / r := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.div_eq_zero_iff]; omega
    rw [Nat.le_div_iff_mul_le hk, one_mul]
    exact Nat.div_le_self v r

theorem aux_lt_lem_1262 (r e : ℕ) (a₀ y m : ℤ) : 0 < prodDef_25 r e a₀ y m :=
  Finset.prod_pos fun l hl =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hl).1).pos _

theorem coprime_eq_of_mvpoly_lem (hM : mvpolyPrimeDef_30) (hS : primeCoprimeDef) {d : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_31313 : aux_sym_2598 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : aux_sym_2598 F x y ≠ 0) :
    aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) * aux_sym_3369 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) = y.natAbs ∧
      aux_sym_3369 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) ∣ (aux_sym_2598 F 1 0).natAbs ∧
      prodDef_27 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) ∣ (aux_sym_2598 F x y).natAbs ∧
      (aux_sym_2598 F x y).natAbs / prodDef_27 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) ∣ (aux_sym_2598 F 1 0).natAbs ∧
      Nat.Coprime (prodDef_27 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y)) (aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y)) :=
  hS _ _ _ h_step_31313 hy hm fun l k hl h1 h2 => hM d F x y l k hF hxy hl h1 h2

theorem eq_of_mvpoly_lem_252 (hM : mvpolyPrimeDef_30) (hS : primeCoprimeDef) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_31313 : aux_sym_2598 F 1 0 ≠ 0) {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y)
    (hm : aux_sym_2598 F x y ≠ 0) (hr : 1 ≤ r) : prodDef_25 r 0 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) = 1 := by
  have h_step_19773 := (coprime_eq_of_mvpoly_lem hM hS hF h_step_31313 hy hxy hm).2.2.1
  unfold prodDef_25
  apply Finset.prod_eq_one
  intro l hl
  exfalso
  obtain ⟨aux_sym_2961, aux_sym_7560⟩ := Finset.mem_filter.1 hl
  have aux_sym_2101 := Nat.prime_of_mem_primeFactors aux_sym_2961
  have h_step_42921 : l ∣ (aux_sym_2598 F x y).natAbs := (Nat.dvd_of_mem_primeFactors aux_sym_2961).trans h_step_19773
  have aux_sym_6589 : 1 ≤ (aux_sym_2598 F x y).natAbs.factorization l :=
    (aux_sym_2101.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.2 hm)).1 h_step_42921
  have := aux_le_lem_6497 hr aux_sym_6589
  omega

theorem eval_eq_zero_of_mvpoly_lem (hM : mvpolyPrimeDef_30) (hS : primeCoprimeDef) (hT : auxDef_1131) (hE : coprimeDef_3) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_step_31313 : aux_sym_2598 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : aux_sym_2598 F x y ≠ 0) (hr : 2 ≤ r) (j : auxDef_9981 (r ^ 2 + 1)) :
    eval (mvpolyDef_198 r F x y) (mvpolyDef_196 F (r ^ 2 + 1) j) = 0 := by
  obtain ⟨aux_sym_8200, -⟩ := coprime_eq_of_mvpoly_lem hM hS hF h_step_31313 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) hr hm
  have h2 : mvpolyDef_198 r F x y (Sum.inl 2) = aux_sym_2598 F x y := rfl
  rcases j with j | e
  · fin_cases j
    · show eval (mvpolyDef_198 r F x y) (X (Sum.inl 2) - rename (auxDef_2752 (r ^ 2 + 1)) F) = 0
      have hc : mvpolyDef_198 r F x y ∘ auxDef_2752 (r ^ 2 + 1) = ![x, y] := by
        funext i; fin_cases i <;> rfl
      rw [map_sub, eval_X, eval_rename, h2, hc, sub_eq_zero]
      rfl
    · show eval (mvpolyDef_198 r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      have h : y = (aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) * (aux_sym_3369 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) := by
        rw [← Nat.cast_mul, aux_sym_8200, Int.natAbs_of_nonneg hy.le]
      rw [map_sub, map_mul, eval_X, eval_X, eval_X, sub_eq_zero]
      exact h
  · have hd : (prodDef_25 r e (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (e : ℕ) ∣ aux_sym_2598 F x y := by
      rw [← Int.natAbs_dvd_natAbs]
      simpa [Int.natAbs_pow] using hdvd e
    have h0 : mvpolyDef_198 r F x y (Sum.inr (e, 0)) = (prodDef_25 r e (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) := by
      simp [mvpolyDef_198]
    have h1 : mvpolyDef_198 r F x y (Sum.inr (e, 1)) =
        aux_sym_2598 F x y / (prodDef_25 r e (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (e : ℕ) := by
      simp [mvpolyDef_198]
    show eval (mvpolyDef_198 r F x y) (X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X, h0, h1, h2, Int.mul_ediv_cancel' hd, sub_self]

theorem le_of_mvpoly_lem_171 (hM : mvpolyPrimeDef_30) (hS : primeCoprimeDef) (hT : auxDef_1131) (hE : coprimeDef_3) {d r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (h_step_31313 : aux_sym_2598 F 1 0 ≠ 0) {x y : ℤ} (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : aux_sym_2598 F x y ≠ 0) (hr : 2 ≤ r) {B : ℝ} (hxB : aux_sym_17 x ≤ B) (h_step_17361 : aux_sym_17 y ≤ B)
    (h_step_9677 : aux_sym_17 (aux_sym_2598 F x y) ≤ B) (l : auxDef_7383 (r ^ 2 + 1)) : aux_sym_17 (mvpolyDef_198 r F x y l) ≤ B := by
  obtain ⟨aux_sym_8200, -⟩ := coprime_eq_of_mvpoly_lem hM hS hF h_step_31313 hy.ne' hxy hm
  obtain ⟨hdvd, -⟩ := hE hT r (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) hr hm
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) hxB
  rcases l with i | ⟨e, b⟩
  · fin_cases i
    · exact hxB
    · exact h_step_17361
    · exact h_step_9677
    · exact (aux_le_lem_9370 hy.ne' (Dvd.intro _ aux_sym_8200)).trans h_step_17361
    · exact (aux_le_lem_9370 hy.ne' (Dvd.intro_left _ aux_sym_8200)).trans h_step_17361
  · obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have h0 : mvpolyDef_198 r F x y (Sum.inr (e, 0)) = (prodDef_25 r e (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) := by
        simp [mvpolyDef_198]
      rw [h0]
      rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
      · rw [he, eq_of_mvpoly_lem_252 hM hS hF h_step_31313    hy.ne' hxy hm (by omega)]
        simpa [aux_sym_17] using hB0
      · exact (aux_le_lem_9370 hm ((dvd_pow_self    _ he.ne').trans (hdvd e))).trans h_step_9677
    · have h1 : mvpolyDef_198 r F x y (Sum.inr (e, 1)) =
          aux_sym_2598 F x y / (prodDef_25 r e (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) : ℤ) ^ (e : ℕ) := by
        simp [mvpolyDef_198]
      rw [h1]
      exact (aux_le_lem_7650 (Int.abs_ediv_le_abs   _ _)).trans h_step_9677

theorem eval_lt_of_mvpoly_lem (hM : mvpolyPrimeDef_30) (hS : primeCoprimeDef) {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (h_step_31313 : aux_sym_2598 F 1 0 ≠ 0) {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : IsCoprime x y)
    (hm : aux_sym_2598 F x y ≠ 0) (j : ℕ) (f : auxDef_9974 (r ^ 2 + 1)) :
    0 < eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) j f) := by
  obtain ⟨aux_sym_8200, -⟩ := coprime_eq_of_mvpoly_lem hM hS hF h_step_31313 hy.ne' hxy hm
  have hu0 : 0 < aux_sym_4107 (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at aux_sym_8200
    exact (Int.natAbs_pos.2 hy.ne').ne aux_sym_8200
  rcases j with _ | j <;> rcases f with i | e
  · fin_cases i <;> simp [mvpolyDef_119, mvpolyDef_198, hu0]
  · simp [mvpolyDef_119, mvpolyDef_198, aux_lt_lem_1262]
  · fin_cases i <;> simp [mvpolyDef_119, mvpolyDef_198, hx, hy]
  · simp [mvpolyDef_119]

theorem eval_of_mvpoly_lem_7 (hS : primeCoprimeDef) (hT : auxDef_1131) (hE : coprimeDef_3) {r : ℕ}
    {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hxy : IsCoprime x y) (hm : aux_sym_2598 F x y ≠ 0) (hr : 2 ≤ r) (j : ℕ) :
    Pairwise fun f f' : auxDef_9974 (r ^ 2 + 1) =>
      IsCoprime (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) j f))
        (eval (mvpolyDef_198 r F x y) (mvpolyDef_119 (r ^ 2 + 1) j f')) := by
  obtain ⟨-, h_step_266, h_step_4308⟩ := hE hT r (aux_sym_2598 F 1 0) y (aux_sym_2598 F x y) hr hm
  intro f f' hff
  rcases j with _ | j <;> rcases f with i | e <;> rcases f' with i' | e'
  · fin_cases i <;> fin_cases i' <;> simp [mvpolyDef_119, mvpolyDef_198, isCoprime_one_left, isCoprime_one_right] at hff ⊢
  · fin_cases i <;> simp [mvpolyDef_119, mvpolyDef_198, isCoprime_one_left]
    exact (h_step_4308 e').symm
  · fin_cases i' <;> simp [mvpolyDef_119, mvpolyDef_198, isCoprime_one_right]
    exact h_step_4308 e
  · simp [mvpolyDef_119, mvpolyDef_198]
    exact h_step_266 _ _ fun h => hff (congrArg Sum.inr (Fin.ext h))
  · fin_cases i <;> fin_cases i' <;> simp [mvpolyDef_119, mvpolyDef_198] at hff ⊢
    · exact hxy
    · exact hxy.symm
  · simp [mvpolyDef_119, isCoprime_one_right]
  · simp [mvpolyDef_119, isCoprime_one_left]
  · simp [mvpolyDef_119, isCoprime_one_left]

end aux_sym_5167.AuxNs191
