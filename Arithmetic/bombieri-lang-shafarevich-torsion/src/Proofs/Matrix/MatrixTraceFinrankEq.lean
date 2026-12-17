import Proofs.Matrix.MatrixSubmoduleFinsetEq
import Proofs.Matrix.MatrixTraceSubmoduleEq6
set_option autoImplicit false
noncomputable section
namespace aux_sym_3085.P.AuxNs3942
open Matrix aux_sym_9716 aux_sym_9716.P.AuxStruct228
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822)
open Fintype (card)

theorem trace_eq_of_matrix_lem_24 {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (aux_sym_7266 : auxDef_12990) (aux_sym_1716 : auxDef_2683) (aux_sym_3763 : auxDef_3040) (aux_sym_2241 : matrixCardDef_7) (adj : auxDef_3765) (num : AuxNs1720) {h R : ℕ} {k : aux_sym_9078.aux_sym_7320.AuxStruct297} {W : aux_sym_3628 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (aux_sym_7136 : Over k W) (a : AuxNs196 h ℤ) (ha : aux_sym_364 ℝ a * -aux_sym_822 W = -aux_sym_822 W * aux_sym_364 ℝ a) :
    a ∈ AddSubgroup.closure {b : AuxNs196 h ℤ | aux_sym_364 ℝ b * -aux_sym_822 W = -aux_sym_822 W * aux_sym_364 ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ aux_sym_9569 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, aux_sym_10448⟩ := aux_sym_7266 h R k W sc fd aux_sym_7136
  obtain ⟨aux_sym_7269, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (aux_sym_9078.aux_sym_47 γ.1 W) _ := ⟨red, aux_sym_1716 h R _ _ 𝔥 aux_sym_7269 hR adm aux_sym_10448⟩
  obtain ⟨hact, aux_sym_2720, -, hα⟩ := aux_sym_9078.aux_lem_15994 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : aux_sym_364 ℝ (γ⁻¹).1 * aux_sym_364 ℝ γ.1 = 1 := by rw [← aux_sym_1428, h1, P.AuxNs61.aux_eq_lem_14325]
  have hcx : aux_sym_822 (aux_sym_9078.aux_sym_47 γ.1 W) = aux_sym_364 ℝ γ.1 * aux_sym_822 W * aux_sym_364 ℝ (γ⁻¹).1 := by
    have := ((hα _ (aux_sym_2720 γ).1).2 W aux_sym_7136.1).2.1
    rw [← hact] at this
    rw [this, P.AuxNs61.aux_eq_lem_8692, Matrix.inv_eq_left_inv hgi]
  clear red adm aux_sym_10448 hact aux_sym_2720 hα
  generalize aux_sym_9078.aux_sym_47 γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : aux_sym_364 ℝ γ.1 * -aux_sym_822 W = -aux_sym_822 τ * aux_sym_364 ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : aux_sym_364 ℝ (γ⁻¹).1 * -aux_sym_822 τ = -aux_sym_822 W * aux_sym_364 ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (aux_sym_6975 h) = h + h := by simp
  have o : aux_sym_364 ℝ (1 : AuxNs196 h ℤ) * -aux_sym_822 τ = -aux_sym_822 τ * aux_sym_364 ℝ (1 : AuxNs196 h ℤ) := by rw [P.AuxNs61.aux_eq_lem_14325, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (aux_sym_3763 (aux_sym_6975 h) h R _ τ (-aux_sym_822 τ) aux_sym_7269 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have aux_sym_6612 : (0 : ℝ) < aux_sym_9078.N.aux_sym_27 h := Nat.cast_pos.2 (aux_sym_9078.N.aux_lt_lem_743 h)
  obtain ⟨c', aux_sym_9789, c0, aux_sym_9858⟩ := aux_sym_9078.aux_lem_20946 h (1 / aux_sym_9078.N.aux_sym_27 h) (one_div_pos.2 aux_sym_6612) R aux_sym_7269 (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have aux_sym_4813 := (aux_sym_9858 τ core.1).1
  rw [← aux_lem_9372 m] at aux_sym_4813
  have aux_sym_10448 := aux_sym_2241 (aux_sym_6975 h) (aux_sym_3620.E 2 R) N c' _ _ _ (aux_sym_7269.E 2) (aux_sym_3620.aux_sym_8093 2 (by omega)) c0 aux_sym_9789 aux_sym_4813
    (adj Unit (aux_sym_6975 h) (.matrixDef_266 (-aux_sym_822 τ)) 1 _ ⊥ (aux_lem_31040 m)).1 pr
  have aux_sym_3129 : aux_sym_9569 12 (aux_sym_3620.E 2 R) N ≤ aux_sym_9569 19 R d := by
    rw [aux_sym_9569, aux_sym_3620.aux_eq_lem_9873]
    exact num.1 14 18 19 R N d aux_sym_7269 (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d aux_sym_7269 (by omega) (by omega)
      (num.1 9 16 17 R _ d aux_sym_7269 (by omega) (by omega) le_rfl)))
  have aux_sym_2778 := aux_le_lem_10351 19 R d
  have h_step_28263 : aux_sym_9569 19 R d ^ 7 ≤ aux_sym_9569 99 R d := ((num.2.1 0 R _ aux_sym_7269).2.2 7 (le_trans (by norm_num) aux_sym_7269)).2.1.trans
    (num.1 1 19 99 R _ d aux_sym_7269 (by omega) (by omega) le_rfl)
  generalize aux_sym_9569 19 R d = Y at aux_sym_3129 aux_sym_2778 h_step_28263
  generalize aux_sym_9569 99 R d = Z at h_step_28263 ⊢
  generalize aux_sym_9569 12 (aux_sym_3620.E 2 R) N = X at aux_sym_3129 aux_sym_10448
  have aux_sym_6754 : 1 ≤ Y := le_trans (by norm_num) (le_trans aux_sym_7269 aux_sym_2778)
  have aux_sym_2906 : card (aux_sym_6975 h) ≤ Y := by omega
  have aux_sym_9440 := aux_sym_10448 ((P.AuxNs61.subgroup_iff_of_matrix_lem (.matrixDef_266 (-aux_sym_822 τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [aux_sym_1428, aux_sym_1428]; exact conj e2 e1 ha))
  have aux_sym_10896 : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [aux_sym_10896]
  clear aux_sym_10896
  generalize γ.1 * a * (γ⁻¹).1 = x at aux_sym_9440
  induction aux_sym_9440 using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [aux_sym_1428, aux_sym_1428]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [trace_eq_of_matrix_lem_24 (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have aux_sym_8407 : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 aux_sym_3129)
    have aux_sym_6691 := le_of_matrix_card_lem (p := bᵀ) (fun i l => aux_sym_8407 l i) (fun i l => (aux_le_lem_701 i l).trans (Nat.one_le_cast.2 aux_sym_6754)) aux_sym_8407 aux_sym_2906
    have aux_sym_5404 := aux_le_lem_10267 (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using aux_le_lem_701 i l) aux_sym_6691 aux_sym_2906
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (aux_sym_5404 i i)).trans ?_
    have : card (aux_sym_6975 h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ aux_sym_2906).trans ((show _ = Y ^ 7 by ring).trans_le h_step_28263)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end aux_sym_3085.P.AuxNs3942
