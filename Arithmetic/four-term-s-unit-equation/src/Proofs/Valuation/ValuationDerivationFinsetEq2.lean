import Proofs.Valuation.ValuationDerivation

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564
open Classical aux_sym_5167.AuxNs899 Equiv

namespace AuxNs3652

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem aux_eq_lem_13914 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_165 D (a / b) = aux_sym_165 D a - aux_sym_165 D b := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  try ring

theorem aux_lem_25351 {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) :
    u 0 * aux_sym_165 D (u 0) + u 1 * aux_sym_165 D (u 1) + u 2 * aux_sym_165 D (u 2) + u 3 * aux_sym_165 D (u 3) = 0 := by
  have e : ∀ i, u i * aux_sym_165 D (u i) = D (u i) := fun i => by
    unfold aux_sym_165
    field_simp [hu.ne i]
  simp only [e]
  have h := congrArg D hu.eq
  rw [map_sum, Fin.sum_univ_four, map_zero] at h
  exact h

theorem aux_lem_15276 (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp
  rw [aux_eq_lem_13914 D (hu.ne i) (hu.ne i), sub_self]
  simp

theorem eq_of_valuation_lem_284 (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [aux_eq_lem_13914 D (hu.ne i) (hu.ne j), aux_eq_lem_13914 D (hu.ne j) (hu.ne i)]
  have : aux_sym_165 D (u j) - aux_sym_165 D (u i) = -(aux_sym_165 D (u i) - aux_sym_165 D (u j)) := by ring
  rw [this]
  simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg]
  rw [mul_comm (w (u i)) (w (u j))]

theorem le_of_valuation_lem_90 (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_5167.aux_sym_6426.aux_sym_9970 D u)
    (h_step_12017 : pp D w u 0 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) (h13 : pp D w u 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u)
    (h_step_32407 : pp D w u 0 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) (h12 : pp D w u 1 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u) :
    aux_sym_5167.aux_sym_6426.aux_sym_2 D w u ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
  have aux_sym_3145 : pp D w u 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
  have aux_sym_3246 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j, pp D w u i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
    intro i j
    rcases aux_sym_3246 i with rfl | rfl | rfl | rfl <;> rcases aux_sym_3246 j with rfl | rfl | rfl | rfl <;>
      first
      | assumption
      | (rw [aux_lem_15276 D w hu]; exact zero_le')
      | rwa [eq_of_valuation_lem_284 D w hu]
  unfold aux_sym_5167.aux_sym_6426.aux_sym_2
  exact Finset.sup_le fun c _ => key c.1 c.2

theorem aux_sym_216 {N P Q R S X Y Z : Γ} (hN : N ≠ 0) (hP : P ≤ N) (hQ : Q ≤ N) (hR : R ≤ N)
    (hS : S ≤ N) (h : N * X ≤ max (Q * Y) (R * Z)) :
    P * S * X ^ 7 / N ^ 2 ≤ max (P * Q * Y ^ 7 / N ^ 2) (R * S * Z ^ 7 / N ^ 2) := by
  have aux_sym_8366 : (0 : Γ) < N ^ 7 := pow_pos (zero_lt_iff.2 hN) 7
  have h_step_7688 : P * S * X ^ 7 ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) := by
    rw [← mul_le_mul_iff_right₀ aux_sym_8366]
    rcases le_total (R * Z) (Q * Y) with hc | hc
    · rw [max_eq_left hc] at h
      have aux_sym_2352 : S * Q ^ 6 ≤ N ^ 7 := by
        calc S * Q ^ 6 ≤ N * N ^ 6 := mul_le_mul' hS (pow_le_pow_left' hQ 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (Q * Y) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (P * Q * Y ^ 7) * (S * Q ^ 6) := by
          rw [mul_pow, show Q ^ 7 = Q * Q ^ 6 from pow_succ' Q 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (P * Q * Y ^ 7) * N ^ 7 := mul_le_mul' le_rfl aux_sym_2352
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_left _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
    · rw [max_eq_right hc] at h
      have hPR : P * R ^ 6 ≤ N ^ 7 := by
        calc P * R ^ 6 ≤ N * N ^ 6 := mul_le_mul' hP (pow_le_pow_left' hR 6)
          _ = N ^ 7 := (pow_succ' N 6).symm
      have hA : N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := by
        rw [mul_pow]; simp only [mul_assoc, mul_left_comm]
      calc N ^ 7 * (P * S * X ^ 7) = P * S * (N * X) ^ 7 := hA
        _ ≤ P * S * (R * Z) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
        _ = (R * S * Z ^ 7) * (P * R ^ 6) := by
          rw [mul_pow, show R ^ 7 = R * R ^ 6 from pow_succ' R 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        _ ≤ (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' le_rfl hPR
        _ ≤ max (P * Q * Y ^ 7) (R * S * Z ^ 7) * N ^ 7 := mul_le_mul' (le_max_right _ _) le_rfl
        _ = N ^ 7 * max (P * Q * Y ^ 7) (R * S * Z ^ 7) := mul_comm _ _
  rcases le_max_iff.1 h_step_7688 with hm | hm
  · exact le_max_of_le_left (div_le_div_of_nonneg_right hm zero_le')
  · exact le_max_of_le_right (div_le_div_of_nonneg_right hm zero_le')

end AuxNs3652

theorem AuxNs3652 : auxDef_4473 := by
  intro K F _ _ _ _ _ D u hu w hn
  have hx : ∀ i j, aux_sym_165 D (u i / u j) = aux_sym_165 D (u i) - aux_sym_165 D (u j) :=
    fun i j => AuxNs3652.aux_eq_lem_13914 D (hu.ne i) (hu.ne j)
  have e1 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have e2 := AuxNs3652.aux_lem_25351 D hu
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : aux_sym_4 w u ≠ 0 := fun h0 =>
    (Valuation.ne_zero_iff w).2 (hu.ne 0) (le_antisymm (h0 ▸ hle 0) zero_le')
  constructor
  · by_contra hlt
    have hs : w (u 0 + u 1) = aux_sym_4 w u :=
      le_antisymm ((Valuation.map_add w _ _).trans (max_le (hle 0) (hle 1))) (not_lt.1 hlt)
    have aux_sym_4440 : ∀ {x a b : F}, (u 0 + u 1) * x = a - b → aux_sym_4 w u * w x ≤ max (w a) (w b) := by
      intro x a b h
      rw [← hs, ← Valuation.map_mul, h]
      exact Valuation.map_sub w a b
    have h_step_41911 := aux_sym_4440 (x := aux_sym_165 D (u 0 / u 3)) (a := u 1 * aux_sym_165 D (u 0 / u 1))
      (b := u 2 * aux_sym_165 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - aux_sym_165 D (u 3) * e1)
    have aux_sym_6889 := aux_sym_4440 (x := aux_sym_165 D (u 1 / u 3)) (a := u 0 * -aux_sym_165 D (u 0 / u 1))
      (b := u 2 * aux_sym_165 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - aux_sym_165 D (u 3) * e1)
    have h_step_50245 := aux_sym_4440 (x := aux_sym_165 D (u 0 / u 2)) (a := u 1 * aux_sym_165 D (u 0 / u 1))
      (b := u 3 * -aux_sym_165 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - aux_sym_165 D (u 2) * e1)
    have aux_sym_10300 := aux_sym_4440 (x := aux_sym_165 D (u 1 / u 2)) (a := u 0 * -aux_sym_165 D (u 0 / u 1))
      (b := u 3 * -aux_sym_165 D (u 2 / u 3)) (by simp only [hx]; linear_combination e2 - aux_sym_165 D (u 2) * e1)
    simp only [Valuation.map_mul, Valuation.map_neg] at h_step_41911 aux_sym_6889 h_step_50245 aux_sym_10300
    have aux_sym_1061 : pp D w u 0 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have := AuxNs3652.aux_sym_216 hN (hle 0) (hle 1) (hle 2) (hle 3) h_step_41911
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_step_11777 : pp D w u 1 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have := AuxNs3652.aux_sym_216 hN (hle 1) (hle 0) (hle 2) (hle 3) aux_sym_6889
      rw [mul_comm (w (u 1)) (w (u 0))] at this
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have h_step_17267 : pp D w u 0 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have := AuxNs3652.aux_sym_216 hN (hle 0) (hle 1) (hle 3) (hle 2) h_step_50245
      rw [mul_comm (w (u 3)) (w (u 2))] at this
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    have aux_sym_10698 : pp D w u 1 2 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      have := AuxNs3652.aux_sym_216 hN (hle 1) (hle 0) (hle 3) (hle 2) aux_sym_10300
      rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
      unfold aux_sym_5167.aux_sym_6426.aux_sym_6
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      exact this
    exact absurd (AuxNs3652.le_of_valuation_lem_90 D w hu aux_sym_1061 h_step_11777 h_step_17267 aux_sym_10698) (not_le.2 hn)
  · intro aux_sym_3246
    by_contra hlt
    rw [not_lt] at hlt
    have mono : ∀ i j k l, w (u i) = w (u k) → w (u j) = w (u l) →
        w (aux_sym_165 D (u i / u j)) ≤ w (aux_sym_165 D (u k / u l)) → pp D w u i j ≤ pp D w u k l := by
      intro i j k l hik hjl h
      unfold pp
      simp only [Valuation.map_mul, Valuation.map_pow]
      rw [hik, hjl]
      exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) zero_le'
    have aux_sym_3145 : pp D w u 0 1 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_left _ _
    have h23 : pp D w u 2 3 ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := le_max_right _ _
    have hw : ∀ i j, w (u i) = w (u j) := fun i j => (aux_sym_3246 i).trans (aux_sym_3246 j).symm
    have aux_sym_6508 : w (aux_sym_165 D (u 1 / u 3)) ≤ w (aux_sym_165 D (u 0 / u 1)) := by
      have : aux_sym_165 D (u 1 / u 3) = aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 0 / u 1) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le hlt le_rfl)
    have h_step_29906 : w (aux_sym_165 D (u 0 / u 2)) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := by
      have : aux_sym_165 D (u 0 / u 2) = aux_sym_165 D (u 0 / u 3) - aux_sym_165 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max hlt le_rfl)
    have aux_sym_6117 : w (aux_sym_165 D (u 1 / u 2)) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) := by
      have : aux_sym_165 D (u 1 / u 2) = aux_sym_165 D (u 1 / u 3) - aux_sym_165 D (u 2 / u 3) := by simp only [hx]; ring
      rw [this]
      exact (Valuation.map_sub w _ _).trans (max_le_max aux_sym_6508 le_rfl)
    have pick : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 2 / u 3))) →
        pp D w u i j ≤ aux_sym_5167.aux_sym_6426.aux_sym_6 D w u := by
      intro i j h
      rcases le_max_iff.1 h with h | h
      · exact (mono i j 0 1 (hw i 0) (hw j 1) h).trans aux_sym_3145
      · exact (mono i j 2 3 (hw i 2) (hw j 3) h).trans h23
    exact absurd (AuxNs3652.le_of_valuation_lem_90 D w hu (pick 0 3 (le_max_of_le_left hlt))
      (pick 1 3 (le_max_of_le_left aux_sym_6508)) (pick 0 2 h_step_29906) (pick 1 2 aux_sym_6117)) (not_le.2 hn)

end aux_sym_5167.aux_sym_6426
