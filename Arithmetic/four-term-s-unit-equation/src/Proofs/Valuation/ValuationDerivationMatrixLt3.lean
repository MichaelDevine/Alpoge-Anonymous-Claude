import Proofs.Valuation.ValuationDerivationAlgHom5

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
theorem aux_lt_lem_579 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem aux_lt_lem_1320 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact aux_lt_lem_579 h hc

theorem aux_lt_lem_178 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem aux_lt_lem_1164 {a b c : Γ} (h : c * a < c * b) : a < b :=
  aux_lt_lem_178 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem aux_le_lem_10572 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem aux_lt_lem_212 {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem aux_eq_lem_16634 (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem aux_eq_lem_5228 (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem aux_eq_lem_3333 (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem aux_eq_lem_6423 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_eq_lem_12644 (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_eq_lem_14132 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_eq_lem_5974 (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem aux_eq_lem_2797 (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem aux_eq_lem_3624 (a : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D a j i = -aux_sym_68 D a i j := by
  simp only [aux_sym_68]; ring

theorem aux_eq_zero_lem_2117 (a : Fin 4 → F) (i : Fin 4) : aux_sym_68 D a i i = 0 := by
  simp only [aux_sym_68]; ring

theorem aux_eq_lem_11233 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * aux_sym_68 D a i j = a j * aux_sym_68 D a i k - a i * aux_sym_68 D a j k := by
  simp only [aux_sym_68]; ring

theorem aux_eq_lem_12633 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem aux_eq_lem_11305 [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * aux_sym_68 D b 2 3 = b 0 ^ 7 * aux_sym_68 D b 0 3 - b 1 ^ 7 * aux_sym_68 D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, aux_eq_lem_12633 D, aux_eq_lem_12633 D, aux_eq_lem_12633 D, aux_eq_lem_12633 D] at h
    exact h
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_step_21241
  simp only [aux_sym_68]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem matrix_det_eq_lem_79 (a c : Fin 4 → F) :
    aux_sym_14 D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold aux_sym_14; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrix_det_eq_lem_73 (a c : Fin 4 → F) :
    aux_sym_14 D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold aux_sym_14; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem matrix_det_eq_lem_71 (a c : Fin 4 → F) :
    aux_sym_14 D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold aux_sym_14; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem aux_eq_lem_15679 (x y : Fin 4 → F) :
    aux_sym_14 D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = aux_sym_14 D x y 2 := by
  rw [matrix_det_eq_lem_79, matrix_det_eq_lem_73]; simp [Matrix.det_fin_three] <;> ring
theorem aux_eq_lem_4253 (x y : Fin 4 → F) :
    aux_sym_14 D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -aux_sym_14 D x y 3 := by
  rw [matrix_det_eq_lem_79, matrix_det_eq_lem_71]; simp [Matrix.det_fin_three] <;> ring
theorem aux_eq_lem_8373 (x y : Fin 4 → F) :
    aux_sym_14 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -aux_sym_14 D x y 3 := by
  rw [matrix_det_eq_lem_73, matrix_det_eq_lem_71]; simp [Matrix.det_fin_three] <;> ring

theorem aux_eq_lem_16199 (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem aux_eq_lem_14710 (δ : F → F) (b : Fin 4 → F) : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 2 b) 0 = aux_sym_4461.aux_sym_3 D δ b 2 := by
  show 4 * aux_sym_14 D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * aux_sym_14 D b (δ ∘ b) 2
  rw [aux_eq_lem_16199 δ b 2 3 0 1, aux_eq_lem_15679]
theorem aux_eq_lem_3314 (δ : F → F) (b : Fin 4 → F) : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 b) 0 = -aux_sym_4461.aux_sym_3 D δ b 3 := by
  show 4 * aux_sym_14 D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * aux_sym_14 D b (δ ∘ b) 3)
  rw [aux_eq_lem_16199 δ b 3 2 1 0, aux_eq_lem_4253]; ring
theorem aux_eq_lem_7417 (δ : F → F) (b : Fin 4 → F) : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 1 b) 2 = -aux_sym_4461.aux_sym_3 D δ b 3 := by
  show 4 * aux_sym_14 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * aux_sym_14 D b (δ ∘ b) 3)
  rw [aux_eq_lem_16199 δ b 1 0 3 2, aux_eq_lem_8373]; ring

theorem eq_of_valuation_lem_130 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : aux_sym_4 w c = aux_sym_4 w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact aux_sym_4695 w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact aux_sym_4695 w c i
end

end aux_sym_5167.AuxNs1900

namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem lt_of_valuation_lem_98 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D b)
    {X : Γ} (hem : aux_sym_4461.aux_sym w b < 1) (h1 : (aux_sym_4461.aux_sym w b * aux_sym_2 D w b) ^ 2 ≤ X)
    (h2 : aux_sym_4461.aux_sym_2030 D w b * aux_sym_2 D w b ≤ X) (h3 : aux_sym_4461.finsetDef_69 D w δ b < X) :
    aux_sym_4461.aux_sym_6281 D w δ b 2 ^ 2 < X ∧ aux_sym_4461.aux_sym_2030 D w b * aux_sym_2 D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, aux_sym_4 w b = N := ⟨_, rfl⟩
  obtain ⟨E, h_step_42209⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, h_step_14710⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact aux_sym_4695 w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have h_step_16365 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have h_step_36498 : ∀ i j, w (aux_sym_68 D b i j) ≤ E := fun i j => by
    rw [← h_step_42209]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_16741 : w (aux_sym_68 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.aux_sym_8187 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_step_16741) (h_step_36498 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have aux_sym_989 : w (b 0) ≤ M := by rw [← h_step_14710]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← h_step_14710]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold aux_sym_4461.aux_sym at h
    rw [hNe, h_step_14710] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have h_step_15949 : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have h_step_40211 : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have h_step_48525 : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold aux_sym_4461.aux_sym aux_sym_2 at h
    rw [hNe, h_step_14710, h_step_42209, aux_eq_lem_16634] at h
    exact (div_le_iff₀ (h_step_16365 6)).1 h
  have h2' : w (aux_sym_68 D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold aux_sym_4461.aux_sym_2030 aux_sym_2 at h
    rw [hNe, h_step_42209, aux_eq_lem_5228] at h
    exact (div_le_iff₀ (h_step_16365 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' aux_sym_989 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have h_step_41068 : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' aux_sym_989 8
  have h_step_22220 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h_step_8633 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := aux_eq_lem_4931 w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans aux_sym_989) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply aux_eq_lem_1076 w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe h_step_22220
  obtain ⟨aux_sym_5848, h_step_26305⟩ := h23
  have aux_sym_2220 : ∀ i j, w (aux_sym_68 D b j i) = w (aux_sym_68 D b i j) := fun i j => by
    rw [aux_eq_lem_3624 D, Valuation.map_neg]
  have h_step_30597 : N * w (aux_sym_68 D b 0 1) ≤ M * E := by
    have h := congrArg w (aux_eq_lem_11233 D b 0 1 3)
    rw [map_mul, h_step_26305] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (h_step_36498 0 3)
    · exact mul_le_mul' aux_sym_989 (h_step_36498 1 3)
  have h_step_31504 : N ^ 7 * w (aux_sym_68 D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (aux_eq_lem_11305 D b s.eq)
    rw [map_mul, map_pow, aux_sym_5848] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' aux_sym_989 7) (h_step_36498 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (h_step_36498 1 3)
  have h_step_11256 : N * w (aux_sym_68 D b 0 3) ≤ max (N * w (aux_sym_68 D b 0 2)) (M * w (aux_sym_68 D b 2 3)) := by
    have h := congrArg w (aux_eq_lem_11233 D b 0 3 2)
    rw [map_mul, aux_sym_5848] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' h_step_26305.le le_rfl
    · exact mul_le_mul' aux_sym_989 (aux_sym_2220 2 3).le
  have aux_sym_8796 : N * w (aux_sym_68 D b 1 2) ≤ max (N * w (aux_sym_68 D b 1 3)) (M * w (aux_sym_68 D b 2 3)) := by
    have h := congrArg w (aux_eq_lem_11233 D b 1 2 3)
    rw [map_mul, h_step_26305] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' aux_sym_5848.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have aux_sym_2763 : w (aux_sym_68 D b 0 1) < E :=
    aux_lt_lem_1164 (lt_of_le_of_lt h_step_30597 (aux_lt_lem_579 hMN hE))
  have h_step_45211 : w (aux_sym_68 D b 2 3) < E :=
    aux_lt_lem_1164 (lt_of_le_of_lt h_step_31504 (aux_lt_lem_579 h_step_8633 hE))
  have h_step_25511 : w (aux_sym_68 D b 0 3) ≤ max (w (aux_sym_68 D b 0 2)) (w (aux_sym_68 D b 2 3)) :=
    aux_le_lem_10572 (h_step_11256.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_step_27682 : w (aux_sym_68 D b 1 2) ≤ max (w (aux_sym_68 D b 1 3)) (w (aux_sym_68 D b 2 3)) :=
    aux_le_lem_10572 (aux_sym_8796.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have h_step_13830 : ∀ k, aux_sym_4461.aux_sym_8363 D w δ (aux_sym_4461.aux_sym_634 k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => aux_sym_4461.aux_sym_8363 D w δ (aux_sym_4461.aux_sym_634 k b)) (Finset.mem_univ k)) h3
  have aux_sym_3668 : w (aux_sym_4461.aux_sym_3 D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := h_step_13830 2
    have hA : aux_sym_4 w (aux_sym_4461.aux_sym_634 2 b) = N := by rw [← hNe]; exact aux_eq_lem_14347 w b
    have h0 : w (aux_sym_4461.aux_sym_634 2 b 0) = aux_sym_4 w (aux_sym_4461.aux_sym_634 2 b) := by rw [hA]; exact aux_sym_5848
    unfold aux_sym_4461.aux_sym_8363 at h
    rw [if_pos h0, hA] at h
    have e : aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 2 b) = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 2 b) 0 ^ 2 +
        b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, aux_sym_5848] at h
    have h' := aux_lt_lem_212 hN 6 h
    have hT : w (b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, h_step_26305, aux_sym_2220 1 3]
      calc N * w (b 0) * w (aux_sym_68 D b 1 3) * w (aux_sym_68 D b 0 1)
          ≤ N * M * (w (aux_sym_68 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl aux_sym_989) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_step_36498 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := aux_lt_lem_579 (aux_lt_lem_1320 hMN hN) h_step_15949
        _ = X * N ^ 6 := aux_eq_lem_6423 X N
    rw [← aux_eq_lem_14710 D δ b, ← map_pow]
    have e2 : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 2 b) 0 ^ 2 = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 2 b) 0 ^ 2 +
        b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1) - b 3 * b 0 * aux_sym_68 D b 3 1 * aux_sym_68 D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have aux_sym_1236 : w (aux_sym_4461.aux_sym_3 D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := h_step_13830 3
    have hA : aux_sym_4 w (aux_sym_4461.aux_sym_634 3 b) = N := by
      rw [← hNe]
      refine eq_of_valuation_lem_130 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (aux_sym_4461.aux_sym_634 3 b 0) = aux_sym_4 w (aux_sym_4461.aux_sym_634 3 b) := by rw [hA]; exact h_step_26305
    unfold aux_sym_4461.aux_sym_8363 at h
    rw [if_pos h0, hA] at h
    have e : aux_sym_4461.aux_decl_519 D δ (aux_sym_4461.aux_sym_634 3 b) = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 b) 0 ^ 2 +
        b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, h_step_26305] at h
    have h' := aux_lt_lem_212 hN 6 h
    have hT : w (b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, aux_sym_5848, aux_sym_2220 0 2, aux_sym_2220 0 1]
      calc N * w (b 1) * w (aux_sym_68 D b 0 2) * w (aux_sym_68 D b 0 1)
          ≤ N * M * (w (aux_sym_68 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (h_step_36498 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := aux_lt_lem_579 (aux_lt_lem_1320 hMN hN) h_step_15949
        _ = X * N ^ 6 := aux_eq_lem_6423 X N
    have aux_sym_7858 : aux_sym_4461.aux_sym_3 D δ b 3 = -aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 b) 0 := by rw [aux_eq_lem_3314 D δ b]; ring
    rw [aux_sym_7858, Valuation.map_neg, ← map_pow]
    have e2 : aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 b) 0 ^ 2 = (aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 3 b) 0 ^ 2 +
        b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0) - b 2 * b 1 * aux_sym_68 D b 2 0 * aux_sym_68 D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (aux_sym_68 D b 1 3) * w (aux_sym_68 D b 0 1) < X * N ^ 4 := by
    have h := h_step_13830 0
    have hA : aux_sym_4 w (aux_sym_4461.aux_sym_634 0 b) = N := hNe
    have aux_sym_1930 : ¬ w (aux_sym_4461.aux_sym_634 0 b 0) = aux_sym_4 w (aux_sym_4461.aux_sym_634 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt aux_sym_989 hMN)
    have aux_sym_514 : w (aux_sym_4461.aux_sym_634 0 b 2) = aux_sym_4 w (aux_sym_4461.aux_sym_634 0 b) := by rw [hA]; exact aux_sym_5848
    unfold aux_sym_4461.aux_sym_8363 at h
    rw [if_neg aux_sym_1930, if_pos aux_sym_514, hA] at h
    have e : aux_sym_4461.auxDef_6083 D δ (aux_sym_4461.aux_sym_634 0 b) = (b 0 ^ 7 * aux_sym_4461.aux_sym_3 D δ b 2 ^ 2 + aux_sym_68 D b 1 3 *
        (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * aux_sym_68 D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, aux_sym_5848] at h
    have h' := aux_lt_lem_212 hN 13 h
    have hA1 : w (b 0 ^ 7 * aux_sym_4461.aux_sym_3 D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (aux_sym_4461.aux_sym_3 D δ b 2) ^ 2 ≤ N ^ 7 * w (aux_sym_4461.aux_sym_3 D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := aux_lt_lem_1320 aux_sym_3668 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := aux_eq_lem_12644 X N
    have hA2 : w (aux_sym_68 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * aux_sym_68 D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (aux_sym_68 D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (aux_sym_68 D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_step_36498 1 3) (mul_le_mul' (mul_le_mul' hbe aux_sym_989) (h_step_36498 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := aux_eq_lem_14132 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_step_48525
        _ < N ^ 7 * (X * N ^ 6) := aux_lt_lem_579 h_step_8633 h_step_40211
        _ = X * N ^ 13 := aux_eq_lem_12644 X N
    have aux_sym_7858 : aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1) = (b 0 ^ 7 * aux_sym_4461.aux_sym_3 D δ b 2 ^ 2 + aux_sym_68 D b 1 3 *
        (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * aux_sym_68 D b 1 3)) -
        b 0 ^ 7 * aux_sym_4461.aux_sym_3 D δ b 2 ^ 2 - aux_sym_68 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * aux_sym_68 D b 1 3) := by ring
    have h_step_7688 : w (aux_sym_68 D b 1 3 * (b 2 ^ 8 * b 3 * aux_sym_68 D b 0 1)) < X * N ^ 13 := by
      rw [aux_sym_7858]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, aux_sym_5848, h_step_26305, aux_eq_lem_5974, aux_eq_lem_2797] at h_step_7688
    exact aux_lt_lem_178 h_step_7688
  have h_step_32407 : w (aux_sym_68 D b 0 2) * w (aux_sym_68 D b 0 1) < X * N ^ 4 := by
    have h := h_step_13830 1
    have hA : aux_sym_4 w (aux_sym_4461.aux_sym_634 1 b) = N := by
      rw [← hNe]
      refine eq_of_valuation_lem_130 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have aux_sym_1930 : ¬ w (aux_sym_4461.aux_sym_634 1 b 0) = aux_sym_4 w (aux_sym_4461.aux_sym_634 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have aux_sym_514 : w (aux_sym_4461.aux_sym_634 1 b 2) = aux_sym_4 w (aux_sym_4461.aux_sym_634 1 b) := by rw [hA]; exact h_step_26305
    unfold aux_sym_4461.aux_sym_8363 at h
    rw [if_neg aux_sym_1930, if_pos aux_sym_514, hA] at h
    have e : aux_sym_4461.auxDef_6083 D δ (aux_sym_4461.aux_sym_634 1 b) = (b 1 ^ 7 * aux_sym_4461.aux_sym_3 D δ (aux_sym_4461.aux_sym_634 1 b) 2 ^ 2 + aux_sym_68 D b 0 2 *
        (b 3 ^ 8 * b 2 * aux_sym_68 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * aux_sym_68 D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, aux_eq_lem_7417 D δ b, map_div₀, map_pow, h_step_26305] at h
    have h' := aux_lt_lem_212 hN 13 h
    have hA1 : w (b 1 ^ 7 * (-aux_sym_4461.aux_sym_3 D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (aux_sym_4461.aux_sym_3 D δ b 3) ^ 2 ≤ N ^ 7 * w (aux_sym_4461.aux_sym_3 D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := aux_lt_lem_1320 aux_sym_1236 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := aux_eq_lem_12644 X N
    have hA2 : w (aux_sym_68 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * aux_sym_68 D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (aux_sym_68 D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (aux_sym_68 D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (h_step_36498 0 2) (mul_le_mul' (mul_le_mul' h_step_41068 hb1) (h_step_36498 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := aux_eq_lem_14132 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl h_step_48525
        _ < N ^ 7 * (X * N ^ 6) := aux_lt_lem_579 h_step_8633 h_step_40211
        _ = X * N ^ 13 := aux_eq_lem_12644 X N
    have aux_sym_7858 : aux_sym_68 D b 0 2 * (b 3 ^ 8 * b 2 * aux_sym_68 D b 1 0) = (b 1 ^ 7 * (-aux_sym_4461.aux_sym_3 D δ b 3) ^ 2 + aux_sym_68 D b 0 2 *
        (b 3 ^ 8 * b 2 * aux_sym_68 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * aux_sym_68 D b 0 2)) -
        b 1 ^ 7 * (-aux_sym_4461.aux_sym_3 D δ b 3) ^ 2 - aux_sym_68 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * aux_sym_68 D b 0 2) := by ring
    have h_step_7688 : w (aux_sym_68 D b 0 2 * (b 3 ^ 8 * b 2 * aux_sym_68 D b 1 0)) < X * N ^ 13 := by
      rw [aux_sym_7858]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, h_step_26305, aux_sym_5848, aux_sym_2220 0 1, aux_eq_lem_5974, aux_eq_lem_2797] at h_step_7688
    exact aux_lt_lem_178 h_step_7688
  have h_step_38350 : w (aux_sym_68 D b 0 1) * w (aux_sym_68 D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (aux_lt_lem_1320 aux_sym_2763 h_step_16741) h2'
  have aux_sym_7657 : w (aux_sym_68 D b 0 1) * w (aux_sym_68 D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (aux_lt_lem_1320 h_step_45211 h_step_16741) h2'
  have h_step_22773 : w (aux_sym_68 D b 0 1) * w (aux_sym_68 D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact h_step_32407
  have aux_sym_4838 : w (aux_sym_68 D b 0 1) * w (aux_sym_68 D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (aux_sym_68 D b i i) = 0 := fun i => by rw [aux_eq_zero_lem_2117 D, map_zero]
  have key : ∀ i j, w (aux_sym_68 D b i j) ≤ w (aux_sym_68 D b 0 2) ∨ w (aux_sym_68 D b i j) ≤ w (aux_sym_68 D b 1 3) ∨
      w (aux_sym_68 D b i j) ≤ w (aux_sym_68 D b 0 1) ∨ w (aux_sym_68 D b i j) ≤ w (aux_sym_68 D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (aux_sym_2220 _ _))
      | exact Or.inr (Or.inl (le_of_eq (aux_sym_2220 _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (aux_sym_2220 _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (aux_sym_2220 _ _))))
      | exact (le_max_iff.1 h_step_25511).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((aux_sym_2220 _ _).trans_le h_step_25511)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 h_step_27682).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((aux_sym_2220 _ _).trans_le h_step_27682)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (aux_sym_68 D b 0 1) * w (aux_sym_68 D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_step_22773
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) aux_sym_4838
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) h_step_38350
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) aux_sym_7657
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D b q.1 q.2))
  rw [h_step_42209] at hq
  have h_step_26188 : w (aux_sym_68 D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold aux_sym_4461.aux_sym_6281 aux_sym_4461.aux_sym_2030 aux_sym_2
  rw [hNe, h_step_42209, aux_eq_lem_5228, aux_eq_lem_3333]
  exact ⟨(div_lt_iff₀ (h_step_16365 6)).2 aux_sym_3668, (div_lt_iff₀ (h_step_16365 4)).2 h_step_26188⟩

theorem aux_lem_21605 : AuxNs6628.AuxNs49 := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact lt_of_valuation_lem_98 w δ s hem h1 h2 h3

end
end aux_sym_5167.AuxNs1900
