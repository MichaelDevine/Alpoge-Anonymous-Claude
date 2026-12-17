import Proofs.Valuation.ValuationDerivationFinsetEq3

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

theorem aux_eq_lem_11931 (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_eq_lem_683 (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_le_lem_3290 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem matrix_det_eq_lem_22 (a c : Fin 4 → F) :
    aux_sym_14 D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold aux_sym_14; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem aux_eq_lem_359 (x y : Fin 4 → F) :
    aux_sym_14 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -aux_sym_14 D x y 1 := by
  rw [matrix_det_eq_lem_79, matrix_det_eq_lem_22]; simp [Matrix.det_fin_three] <;> ring
theorem aux_eq_lem_1225 (δ : F → F) (b : Fin 4 → F) : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 1 b) 0 = -aux_sym_4461.aux_sym_3 D δ b 1 := by
  show 4 * aux_sym_14 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * aux_sym_14 D b (δ ∘ b) 1)
  rw [aux_eq_lem_16199 δ b 1 0 3 2, aux_eq_lem_359]; ring

theorem aux_eq_zero_lem_464 (δ : F → F) (a : Fin 4 → F) :
    a 0 * aux_sym_4461.aux_sym_3 D δ a 0 - a 1 * aux_sym_4461.aux_sym_3 D δ a 1 + a 2 * aux_sym_4461.aux_sym_3 D δ a 2 - a 3 * aux_sym_4461.aux_sym_3 D δ a 3 = 0 := by
  simp only [aux_sym_4461.aux_sym_3]
  rw [matrix_det_eq_lem_79, matrix_det_eq_lem_22, matrix_det_eq_lem_73, matrix_det_eq_lem_71]
  simp [Matrix.det_fin_three] <;> ring

theorem aux_eq_lem_13230 (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la aux_sym_68
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem eq_of_valuation_lem_402 (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : aux_sym_4 w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ aux_sym_4 w c := aux_sym_4695 w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem le_of_valuation_lem_380 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : aux_sym_4461.aux_sym_9970 D a) (hO : aux_sym_4461.AuxStruct21 D w δ a ζ X)
    (hu' : ∀ i, w (a i) = aux_sym_4 w a) :
    aux_sym_4461.aux_sym_9735 D w δ a ≤ aux_sym_2 D w a ∧ aux_sym_2 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := le_of_valuation_lem_350 w δ h2 hz s hO
  obtain ⟨hnR, hxi, aux_sym_9403⟩ := hO
  have hnc : ¬ ∃ q, aux_sym_4461.aux_sym w (aux_sym_4461.aux_sym_78 a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold aux_sym_4461.aux_sym_5675 at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold aux_sym_4461.aux_sym_261 at aux_sym_9403
  rw [dif_neg hnR, dif_neg hnc] at aux_sym_9403
  have hX2 : max (aux_sym_2 D w a) (aux_sym_4461.aux_sym_9735 D w δ a) ^ 2 = X :=
    aux_eq_lem_10788 two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, aux_sym_4 w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have aux_sym_9796 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have h_step_4786 : ∀ k, N * w (aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 k a)) ≤ w 2 * X := by
    intro k
    have aux_sym_3246 : ∀ i, w (aux_sym_4461.aux_sym_634 k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [aux_sym_4461.aux_sym_634, aux_sym_648, hu]
    have hA := eq_of_valuation_lem_402 w _ N aux_sym_3246
    have h := (Finset.le_sup (f := fun k => aux_sym_4461.aux_sym_8363 D w δ (aux_sym_4461.aux_sym_634 k a)) (Finset.mem_univ k)).trans aux_sym_9403
    unfold aux_sym_4461.aux_sym_8363 at h
    rw [if_pos (by rw [hA]; exact aux_sym_3246 0), hA] at h
    exact h
  obtain ⟨E, h_step_42209⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : aux_sym_2 D w a = E / N ^ 2 := by unfold aux_sym_2; rw [h_step_42209, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ aux_sym_2 D w a := by
    intro i j
    have h_step_36498 : w (aux_sym_68 D a i j) ≤ E := by
      rw [← h_step_42209]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact h_step_36498)
  have hj : ∀ k, w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) = aux_sym_4461.aux_sym_6281 D w δ a k := by
    intro k
    unfold aux_sym_4461.aux_sym_6281
    rw [map_div₀, map_mul, hu, hwP, hNe, aux_eq_lem_683, mul_div_mul_left _ _ hN]
  have h_step_3397 : ∀ k, w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ aux_sym_4461.aux_sym_9735 D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := aux_sym_4461.aux_sym_6281 D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 aux_sym_9796))).2 ?_
    rw [aux_eq_lem_11931]
    exact mul_le_mul' (h_step_4786 k) le_rfl
  have e0 : (a 0 * aux_sym_4461.aux_sym_3 D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 0 a) = (aux_sym_4461.aux_sym_3 D δ a 0 ^ 2 + a 1 * a 2 * aux_sym_68 D a 1 3 * aux_sym_68 D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * aux_sym_4461.aux_sym_3 D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 1 a) = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 1 a) 0 ^ 2 +
      a 0 * a 3 * aux_sym_68 D a 0 2 * aux_sym_68 D a 3 2) / a 1 ^ 7 from rfl, aux_eq_lem_1225 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * aux_sym_4461.aux_sym_3 D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 2 a) = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 2 a) 0 ^ 2 +
      a 3 * a 0 * aux_sym_68 D a 3 1 * aux_sym_68 D a 0 1) / a 2 ^ 7 from rfl, aux_eq_lem_14710 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have aux_sym_7858 : (a 3 * aux_sym_4461.aux_sym_3 D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 3 a) = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 a) 0 ^ 2 +
      a 2 * a 1 * aux_sym_68 D a 2 0 * aux_sym_68 D a 1 0) / a 3 ^ 7 from rfl, aux_eq_lem_3314 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have aux_sym_7098 := hS 3 _ aux_sym_7858
  have hjs : ∀ k, w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (aux_sym_2 D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (aux_sym_2 D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl aux_sym_7098
  have hjm : aux_sym_4461.aux_sym_9735 D w δ a ≤ aux_sym_2 D w a := by
    by_contra hlt
    push_neg at hlt
    have h_step_22776 : X = aux_sym_4461.aux_sym_9735 D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (aux_sym_4461.aux_sym_6281 D w δ a)
    have hk' : w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) = aux_sym_4461.aux_sym_9735 D w δ a := by
      rw [hj]; exact hk.symm
    have h_step_36960 := hjs k
    rw [hk', ← h_step_22776] at h_step_36960
    have h_step_54353 : X ≠ 0 := by
      rw [h_step_22776]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have h_step_13577 : w 2 * X < X := by simpa using aux_lt_lem_579 h2 h_step_54353
    have h_step_28252 : aux_sym_2 D w a ^ 2 < X := by rw [h_step_22776]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd h_step_36960 (not_le.2 (max_lt h_step_13577 h_step_28252))
  have h_step_25101 : aux_sym_2 D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, h_step_25101, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => aux_eq_lem_13230 D a (s.ne i) (s.ne j)
  have h_step_41456 : ∀ k, w (a k * aux_sym_4461.aux_sym_3 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ aux_sym_2 D w a := fun k => (h_step_3397 k).trans hjm
  have hee : aux_sym_2 D w a * aux_sym_2 D w a = X := by rw [← pow_two]; exact h_step_25101
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set aux_sym_3336 := a 0 * aux_sym_4461.aux_sym_3 D δ a 0 / P with hj0
  set aux_sym_7167 := a 1 * aux_sym_4461.aux_sym_3 D δ a 1 / P with hj1
  set aux_sym_4350 := a 2 * aux_sym_4461.aux_sym_3 D δ a 2 / P with hj2
  set aux_sym_725 := a 3 * aux_sym_4461.aux_sym_3 D δ a 3 / P with h_step_16832
  have hrel : aux_sym_3336 - aux_sym_7167 + aux_sym_4350 - aux_sym_725 = 0 := by
    rw [hj0, hj1, hj2, h_step_16832]
    linear_combination (1 / P) * aux_eq_zero_lem_464 D δ a
  have h_step_7688 : (la D a 0 1 + la D a 2 3) ^ 2 =
      (aux_sym_3336 ^ 2 + la D a 1 3 * la D a 2 3) + (aux_sym_7167 ^ 2 + la D a 0 2 * la D a 3 2) -
      (aux_sym_4350 ^ 2 + la D a 3 1 * la D a 0 1) - (aux_sym_725 ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (aux_sym_3336 * aux_sym_7167 - aux_sym_4350 * aux_sym_725) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(aux_sym_3336 - aux_sym_7167 - aux_sym_4350 + aux_sym_725)) * hrel
  rw [h_step_7688]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) aux_sym_7098) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (h_step_41456 0) (h_step_41456 1)
    · rw [map_mul]; exact mul_le_mul' (h_step_41456 2) (h_step_41456 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem aux_lem_25300 : AuxNs6628.aux_sym_3199 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact le_of_valuation_lem_380 w δ h2 hz s hO hu

end
end aux_sym_5167.AuxNs1900
