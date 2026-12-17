import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs731


theorem rep {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (aux_sym_6360 γ, -aux_sym_9748 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [aux_sym_6360, aux_sym_9748]

theorem aux_eq_lem_14351 (r : ℝ) (n : ℤ) :
    aux_sym_6360 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [aux_sym_6360]

theorem aux_lem_11150 (r : ℝ) (n : ℤ) :
    aux_sym_9748 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [aux_sym_9748]

theorem aux_lem_12245 (r s : ℝ) (m n : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ m < n := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem aux_lem_10854 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x * y) = aux_sym_6360 x + aux_sym_6360 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, aux_eq_lem_14351]

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  rw [rep hx, rep hy, ← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, aux_lem_11150]
  ring


section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem of_valuation_lem_9 (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym_4 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem aux_sym_1973 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_4 w (aux_sym_648 a) = aux_sym_4 w a := by
  rw [of_valuation_lem_9, of_valuation_lem_9]; simp [aux_sym_648, max_comm]

theorem eq_of_valuation_lem_323 (w : Valuation F Γ) (a : Fin 4 → F) :
    aux_sym w (aux_sym_648 a) = max (w (a 2)) (w (a 3)) / aux_sym_4 w a := by
  rw [aux_sym, aux_sym_1973]; simp [aux_sym_648]

theorem aux_eq_lem_1238 (a : Fin 4 → F) : aux_sym_648 (aux_sym_648 a) = a := by
  funext i; fin_cases i <;> rfl

theorem le_of_valuation_lem_229 (w : Valuation F Γ) : w 2 ≤ 1 := by
  have : (2 : F) = 1 + 1 := by norm_num
  rw [this]; exact (Valuation.map_add w 1 1).trans (by simp)

theorem eq_of_valuation_lem_148 (w : Valuation F Γ) : w 4 = w 2 ^ 2 := by
  rw [← map_pow]; norm_num

theorem le_of_valuation_lem_152 (w : Valuation F Γ) : w 4 ≤ 1 := by
  rw [eq_of_valuation_lem_148]; exact pow_le_one₀ zero_le (le_of_valuation_lem_229 w)

theorem ne_zero_of_valuation_lem_12 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) : aux_sym_4 w a ≠ 0 := by
  rw [of_valuation_lem_9]; intro h0
  have : w (a 0) ≤ 0 := h0 ▸ le_max_of_le_left (le_max_left _ _)
  exact h 0 ((Valuation.zero_iff w).mp (le_antisymm this zero_le))

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_484 (a : Fin 4 → F) : aux_sym_389 false a = a := rfl
theorem aux_eq_lem_11523 (a : Fin 4 → F) : aux_sym_389 true a = aux_sym_648 a := rfl

theorem eq_of_valuation_lem_79 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) : aux_sym_4 w (aux_sym_389 s a) = aux_sym_4 w a := by
  cases s
  · rfl
  · exact aux_sym_1973 w a

theorem eq_of_valuation_lem_302 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (s : Bool)
    (hR : aux_sym_644 D w δ (aux_sym_389 s a)) : aux_sym w (aux_sym_389 s a) = aux_sym_43 w a := by
  have hN : 0 < aux_sym_4 w a := zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)
  have hM : aux_sym_4 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := of_valuation_lem_9 w a
  have hem : aux_sym w a = max (w (a 0)) (w (a 1)) / aux_sym_4 w a := rfl
  have h_step_7172 := eq_of_valuation_lem_323 w a
  have aux_sym_9897 : aux_sym_43 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / aux_sym_4 w a := rfl
  set p := max (w (a 0)) (w (a 1))
  set q := max (w (a 2)) (w (a 3))
  have aux_sym_7039 : p ≤ aux_sym_4 w a := hM ▸ le_max_left _ _
  have h_step_18431 : q ≤ aux_sym_4 w a := hM ▸ le_max_right _ _
  cases s
  · rw [aux_eq_lem_484] at hR ⊢
    rw [hem, aux_sym_9897]; congr 1
    unfold aux_sym_644 at hR
    split_ifs at hR with h
    · rw [hem, div_lt_one₀ hN] at h
      have : p < q := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      exact (min_eq_left this.le).symm
    · rw [hem, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [h_step_7172, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm aux_sym_7039 h, h1, min_self]
  · rw [aux_eq_lem_11523] at hR ⊢
    rw [h_step_7172, aux_sym_9897]; congr 1
    unfold aux_sym_644 at hR
    split_ifs at hR with h
    · rw [h_step_7172, div_lt_one₀ hN] at h
      have : q < p := by
        rw [hM] at h; rcases lt_max_iff.mp h with h | h
        · exact h
        · exact absurd h (lt_irrefl _)
      exact (min_eq_right this.le).symm
    · rw [h_step_7172, div_lt_one₀ hN, not_lt] at h
      have h1 := hR.1
      rw [aux_eq_lem_1238, hem, div_eq_one_iff_eq hN.ne'] at h1
      rw [le_antisymm h_step_18431 h, h1, min_self]

theorem aux_eq_lem_12298 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    aux_sym_246 a = a 2 ^ 8 - a 3 ^ 8 := by
  rw [aux_sym_246]; linear_combination heq

theorem eq_of_valuation_lem_118 (w : Valuation F Γ) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (s : Bool) : aux_sym_5 w (aux_sym_389 s a) = aux_sym_5 w a := by
  cases s
  · rfl
  · rw [aux_eq_lem_11523, aux_sym_5, aux_sym_5, aux_sym_1973, aux_eq_lem_12298 a heq]; rfl

theorem aux_eq_lem_8569 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 w a) :
    w (a 0) = w (a 1) ∧ w (a 2) = w (a 3) := by
  have hN : 0 < aux_sym_4 w a := zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)
  have h_step_22137 : 0 < aux_sym_4 w a ^ 8 := pow_pos hN 8
  set m := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3)))
  have hb : w (aux_sym_246 a) < m ^ 8 := by
    have h1 : aux_sym_5 w a < (m / aux_sym_4 w a) ^ 8 :=
      lt_of_lt_of_le hn (mul_le_of_le_one_left zero_le (le_of_valuation_lem_152 w))
    rw [aux_sym_5, div_pow] at h1
    exact (div_lt_div_iff_of_pos_right h_step_22137).mp h1
  have key : ∀ x y : F, aux_sym_246 a = x ^ 8 - y ^ 8 → m ≤ max (w x) (w y) → w x = w y := by
    intro x y hxy hm
    by_contra aux_sym_8036
    have h_step_38544 : m ^ 8 ≤ max (w x) (w y) ^ 8 := pow_le_pow_left₀ zero_le hm 8
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · have h_step_21241 : w (x ^ 8) < w (y ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_right _ h_step_21241, map_pow] at hb
      rw [max_eq_right h.le] at h_step_38544; exact absurd (lt_of_lt_of_le hb h_step_38544) (lt_irrefl _)
    · have h_step_21241 : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [hxy, Valuation.map_sub_eq_of_lt_left _ h_step_21241, map_pow] at hb
      rw [max_eq_left h.le] at h_step_38544; exact absurd (lt_of_lt_of_le hb h_step_38544) (lt_irrefl _)
  exact ⟨key _ _ rfl (min_le_left _ _), key _ _ (aux_eq_lem_12298 a heq) (min_le_right _ _)⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_9602 (a : Fin 4 → F) (k : Fin 4) : aux_sym_648 a k = a (![2, 3, 0, 1] k) := by
  fin_cases k <;> rfl

theorem finset_le_of_valuation_lem (w : Valuation F Γ) (a : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 a) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ -
  have : aux_sym_68 D (aux_sym_648 a) i j = aux_sym_68 D a (![2, 3, 0, 1] i) (![2, 3, 0, 1] j) := by
    simp only [aux_sym_68, aux_eq_lem_9602]
  rw [this]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (_, _))

theorem eq_of_valuation_lem_9 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    aux_sym_2 D w (aux_sym_389 s a) = aux_sym_2 D w a := by
  cases s
  · rfl
  · rw [aux_eq_lem_11523, aux_sym_2, aux_sym_2, aux_sym_1973]
    congr 1
    apply le_antisymm (finset_le_of_valuation_lem w a)
    have := finset_le_of_valuation_lem (D := D) w (aux_sym_648 a)
    rwa [aux_eq_lem_1238] at this

theorem eq_of_valuation_lem_426 (w : Valuation F Γ) (a : Fin 4 → F) (s : Bool) :
    aux_sym_6 D w (aux_sym_389 s a) = aux_sym_6 D w a := by
  cases s
  · rfl
  · rw [aux_eq_lem_11523, aux_sym_6, aux_sym_6, aux_sym_1973, max_comm]; rfl

theorem aux_lem_31275 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w (aux_sym_68 D a i j) ≤ aux_sym_2 D w a * aux_sym_4 w a ^ 2 := by
  have hN : 0 < aux_sym_4 w a ^ 2 := pow_pos (zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)) 2
  rw [aux_sym_2, div_mul_cancel₀ _ hN.ne']
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem aux_lem_19752 (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x * y = a 1 * a 3) :
    aux_sym_1755 D a ^ 2 =
      (aux_sym_68 D a 3 1 / y ^ 2) ^ 4 * (aux_sym_246 a / y ^ 8) ^ 2 / ((x / y) ^ 4 * (4 * (x / y) ^ 8)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : aux_sym_1755 D a = aux_sym_68 D a 3 1 ^ 2 * aux_sym_246 a / (2 * (a 1 * a 3) ^ 6) := by
    simp only [aux_sym_1755, lam]; field_simp
  rw [e, ← hxy]; field_simp; ring

theorem le_of_valuation_lem_303 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_step_2799 : aux_sym_9970 D a)
    (hz : auxDef_71 D w δ a X) (hn : aux_sym_7087 w a) (h2 : (2 : F) ≠ 0) : w (aux_sym_1755 D a) ≤ X := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have ha := h_step_2799.ne
  have hN : 0 < aux_sym_4 w a := zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 w a ha h_step_2799.eq hn
  have hem := eq_of_valuation_lem_302 w δ a ha s hR
  have hpos : aux_sym_7 D w (aux_sym_389 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [aux_sym_7, hem, eq_of_valuation_lem_118 w a h_step_2799.eq, eq_of_valuation_lem_9] at hpos
  rw [max_eq_right hn.le] at hpos
  have hnA : aux_sym_4 w a = max (w (a 1)) (w (a 3)) := by rw [of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self]
  have aux_sym_9897 : aux_sym_43 w a = min (w (a 1)) (w (a 3)) / aux_sym_4 w a := by
    rw [aux_sym_43, aux_sym_3145, h23, max_self, max_self]
  have hep : w (aux_sym_68 D a 3 1) / aux_sym_4 w a ^ 2 ≤ aux_sym_2 D w a := by
    rw [div_le_iff₀ (pow_pos hN 2)]; exact aux_lem_31275 w a ha 3 1
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 1)
  have h_step_26305 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (ha 3)
  have h_step_48665 : 0 < aux_sym_43 w a := by
    rw [aux_sym_9897]; apply div_pos _ hN
    rcases min_choice (w (a 1)) (w (a 3)) with h | h <;> rw [h] <;> exact zero_lt_iff.mpr ‹_›
  have hden : 0 < aux_sym_43 w a ^ 4 * (w 4 * aux_sym_43 w a ^ 8) := by
    have : (0 : Γ) < w 4 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2))
    exact mul_pos (pow_pos h_step_48665 4) (mul_pos this (pow_pos h_step_48665 8))
  suffices h : w (aux_sym_1755 D a) ^ 2 ≤ X ^ 2 from
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine le_trans ?_ hpos
  calc w (aux_sym_1755 D a) ^ 2
      = (w (aux_sym_68 D a 3 1) / aux_sym_4 w a ^ 2) ^ 4 * aux_sym_5 w a ^ 2 / (aux_sym_43 w a ^ 4 * (w 4 * aux_sym_43 w a ^ 8)) := by
        rw [aux_sym_5, aux_sym_9897, hnA]
        rcases le_total (w (a 1)) (w (a 3)) with h | h
        · rw [min_eq_left h, max_eq_right h, ← map_pow,
            aux_lem_19752 a ha (a 1) (a 3) (ha 1) (ha 3) rfl]
          simp only [map_div₀, map_mul, map_pow]
        · rw [min_eq_right h, max_eq_left h, ← map_pow,
            aux_lem_19752 a ha (a 3) (a 1) (ha 3) (ha 1) (mul_comm _ _)]
          simp only [map_div₀, map_mul, map_pow]
    _ ≤ aux_sym_2 D w a ^ 4 * aux_sym_5 w a ^ 2 / (aux_sym_43 w a ^ 4 * (w 4 * aux_sym_43 w a ^ 8)) := by
        rw [div_le_div_iff_of_pos_right hden]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hep 4) le_rfl
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

def aux_sym_6470 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 0 ^ 7 * aux_sym_68 D a 1 0 / a 1) / (2 * a 1 ^ 4 * a 3 ^ 4)
def aux_sym_1948 (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (a 2 ^ 7 * aux_sym_68 D a 3 2 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)

theorem aux_sym_3261 (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (h_step_21241 : (8 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  apply mul_left_cancel₀ h_step_21241
  norm_num at h
  linear_combination h

theorem aux_eq_lem_12227 (a : Fin 4 → F) (h_step_2799 : aux_sym_9970 D a) (h_step_21241 : (8 : F) ≠ 0) : aux_sym_1755 D a = aux_sym_1948 D a - aux_sym_6470 D a := by
  have h1 := h_step_2799.ne 1
  have h3 := h_step_2799.ne 3
  have hd := aux_sym_3261 (D := D) a h_step_2799.eq h_step_21241
  have aux_sym_8159 : a 1 * a 2 ^ 7 * aux_sym_68 D a 3 2 - a 0 ^ 7 * a 3 * aux_sym_68 D a 1 0 = aux_sym_68 D a 3 1 * aux_sym_246 a := by
    simp only [aux_sym_68, aux_sym_246]
    linear_combination (-(a 1 * a 3)) * hd + (a 1 * D (a 3)) * h_step_2799.eq
  have h_step_2030 : a 2 ^ 7 * aux_sym_68 D a 3 2 / a 3 - a 0 ^ 7 * aux_sym_68 D a 1 0 / a 1 = lam D a * aux_sym_246 a := by
    rw [lam]; field_simp
    linear_combination aux_sym_8159
  simp only [aux_sym_1755, aux_sym_6470, aux_sym_1948]
  rw [← sub_div, ← mul_sub, h_step_2030]; ring
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem lt_of_valuation_lem_74 (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) : 0 < w 2 :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)

theorem aux_le_lem_9 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : aux_sym_6 D w a * aux_sym_2 D w a ≤ w 2 * X) (i j : Fin 4) (g : F)
    (hg : w g ≤ max (w (aux_sym_68 D a 0 1)) (w (aux_sym_68 D a 2 3))) :
    w (aux_sym_68 D a i j) * w g / (w 2 * aux_sym_4 w a ^ 4) ≤ X := by
  have hN : 0 < aux_sym_4 w a := zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)
  have hN2 : 0 < aux_sym_4 w a ^ 2 := pow_pos hN 2
  rw [div_le_iff₀ (mul_pos (lt_of_valuation_lem_74 w h2) (pow_pos hN 4))]
  have hg' : w g ≤ aux_sym_6 D w a * aux_sym_4 w a ^ 2 := by
    rw [aux_sym_6, div_mul_cancel₀ _ hN2.ne']; exact hg
  calc w (aux_sym_68 D a i j) * w g ≤ (aux_sym_2 D w a * aux_sym_4 w a ^ 2) * (aux_sym_6 D w a * aux_sym_4 w a ^ 2) :=
        mul_le_mul' (aux_lem_31275 w a ha i j) hg'
    _ = (aux_sym_6 D w a * aux_sym_2 D w a) * aux_sym_4 w a ^ 4 := by
        rw [show aux_sym_4 w a ^ 4 = aux_sym_4 w a ^ 2 * aux_sym_4 w a ^ 2 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]
    _ ≤ (w 2 * X) * aux_sym_4 w a ^ 4 := mul_le_mul' hnn le_rfl
    _ = X * (w 2 * aux_sym_4 w a ^ 4) := by simp only [mul_comm, mul_left_comm]

theorem le_of_valuation_lem_309 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : aux_sym_6 D w a * aux_sym_2 D w a ≤ w 2 * X) (aux_sym_3145 : w (a 0) = w (a 1)) (hnA : aux_sym_4 w a = w (a 3)) :
    w (aux_sym_6470 D a) ≤ X * (w (a 1) / w (a 3)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : aux_sym_6470 D a = aux_sym_68 D a 3 1 * aux_sym_68 D a 1 0 / (2 * a 3 ^ 4) * (a 1 / a 3) * (a 0 / a 1) ^ 7 := by
    simp only [aux_sym_6470, lam]; field_simp
  have hw1 : w (a 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr h1
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 0), aux_sym_3145, div_self hw1, one_pow, mul_one,
    map_div₀ w (a 1) (a 3)]
  apply mul_le_mul' _ le_rfl
  have := aux_le_lem_9 w a ha X h2 hnn 3 1 (aux_sym_68 D a 1 0) (by
    rw [show aux_sym_68 D a 1 0 = -aux_sym_68 D a 0 1 by simp only [aux_sym_68]; ring, Valuation.map_neg]
    exact le_max_left _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem le_of_valuation_lem_13 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (X : Γ) (h2 : (2 : F) ≠ 0)
    (hnn : aux_sym_6 D w a * aux_sym_2 D w a ≤ w 2 * X) (h23 : w (a 2) = w (a 3)) (hnA : aux_sym_4 w a = w (a 1)) :
    w (aux_sym_1948 D a) ≤ X * (w (a 3) / w (a 1)) := by
  have h1 := ha 1
  have h3 := ha 3
  have e : aux_sym_1948 D a = aux_sym_68 D a 3 1 * aux_sym_68 D a 3 2 / (2 * a 1 ^ 4) * (a 3 / a 1) * (a 2 / a 3) ^ 7 := by
    simp only [aux_sym_1948, lam]; field_simp
  have h_step_26305 : w (a 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  rw [e, map_mul, map_mul, map_pow, map_div₀ w (a 2), h23, div_self h_step_26305, one_pow, mul_one,
    map_div₀ w (a 3) (a 1)]
  apply mul_le_mul' _ le_rfl
  have := aux_le_lem_9 w a ha X h2 hnn 3 1 (aux_sym_68 D a 3 2) (by
    rw [show aux_sym_68 D a 3 2 = -aux_sym_68 D a 2 3 by simp only [aux_sym_68]; ring, Valuation.map_neg]
    exact le_max_right _ _)
  rw [hnA] at this
  simpa only [map_div₀, map_mul, map_pow] using this

theorem le_of_valuation_lem_291 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (h_step_2799 : aux_sym_9970 D a) (h2 : (2 : F) ≠ 0) (h_step_21241 : (8 : F) ≠ 0) (hz : auxDef_71 D w δ a X) (hn : aux_sym_7087 w a)
    (hnn : aux_sym_6 D w a * aux_sym_2 D w a ≤ w 2 * X) :
    w (aux_sym_6470 D a) ≤ X ∧ w (aux_sym_1948 D a) ≤ X ∧ (w (a 1) < w (a 3) → w (aux_sym_6470 D a) < X) ∧
      (w (a 3) < w (a 1) → w (aux_sym_1948 D a) < X) := by
  have ha := h_step_2799.ne
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 w a ha h_step_2799.eq hn
  have hE := le_of_valuation_lem_303 w δ a X h_step_2799 hz hn h2
  have he := aux_eq_lem_12227 a h_step_2799 h_step_21241
  have h_step_54353 : 0 < X := zero_lt_iff.mpr hX
  have hw1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  have h_step_26305 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  have hnA : aux_sym_4 w a = max (w (a 1)) (w (a 3)) := by rw [of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self]
  rcases le_total (w (a 1)) (w (a 3)) with h | h
  · have hA := le_of_valuation_lem_309 w a ha X h2 hnn aux_sym_3145 (by rw [hnA, max_eq_right h])
    have hA' : w (aux_sym_6470 D a) ≤ X :=
      hA.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ h_step_26305).mpr h))
    have hB : w (aux_sym_1948 D a) ≤ X := by
      rw [show aux_sym_1948 D a = aux_sym_1755 D a + aux_sym_6470 D a by rw [he]; ring]
      exact (Valuation.map_add w _ _).trans (max_le hE hA')
    refine ⟨hA', hB, fun hl => ?_, fun hl => absurd h (not_le.mpr hl)⟩
    exact lt_of_le_of_lt hA (mul_lt_of_lt_one_right h_step_54353 ((div_lt_one₀ h_step_26305).mpr hl))
  · have hB := le_of_valuation_lem_13 w a ha X h2 hnn h23 (by rw [hnA, max_eq_left h])
    have hB' : w (aux_sym_1948 D a) ≤ X :=
      hB.trans (mul_le_of_le_one_right zero_le ((div_le_one₀ hw1).mpr h))
    have hA : w (aux_sym_6470 D a) ≤ X := by
      rw [show aux_sym_6470 D a = aux_sym_1948 D a - aux_sym_1755 D a by rw [he]; ring]
      exact (Valuation.map_sub w _ _).trans (max_le hB' hE)
    refine ⟨hA, hB', fun hl => absurd h (not_le.mpr hl), fun hl => ?_⟩
    exact lt_of_le_of_lt hB (mul_lt_of_lt_one_right h_step_54353 ((div_lt_one₀ hw1).mpr hl))

theorem le_of_valuation_lem_268 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_step_2799 : aux_sym_9970 D a)
    (hz : auxDef_71 D w δ a X) (hX : X ≤ w 2 * (aux_sym_43 w a * aux_sym_2 D w a) ^ 2) :
    aux_sym_6 D w a * aux_sym_2 D w a ≤ w 2 * X := by
  obtain ⟨s, hR, hz2, hN⟩ := hz
  have hem := eq_of_valuation_lem_302 w δ a h_step_2799.ne s hR
  rw [auxDef_5415, if_pos, eq_of_valuation_lem_426, eq_of_valuation_lem_9] at hN
  · exact hN
  · rw [hz2, hem, eq_of_valuation_lem_9]; exact pow_le_pow_left₀ zero_le hX 2
end

theorem aux_lem_27474 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_6360 (x ^ n) = n * aux_sym_6360 x := by
  induction n with
  | zero => simp [aux_sym_6360]; rfl
  | succ n ih => rw [pow_succ, aux_lem_10854 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem aux_eq_lem_11043 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simp [aux_sym_9748]; rfl
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem aux_eq_lem_11268 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_6360 (x / y) = aux_sym_6360 x - aux_sym_6360 y := by
  have := aux_lem_10854 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at this; linarith

theorem aux_sym_1385 : aux_sym_6360 (1 : Γ) = 0 := by simp [aux_sym_6360]; rfl

theorem aux_lt_lem_1332 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  rw [rep hx, rep hy, aux_lem_12245]; exact Or.inl h

theorem aux_lt_lem_586 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) (aux_sym_1338 : aux_sym_9748 x = aux_sym_9748 y) :
    aux_sym_6360 x < aux_sym_6360 y := by
  rw [rep hx, rep hy, aux_lem_12245, aux_sym_1338] at h
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

theorem aux_le_lem_6009 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) (hl : aux_sym_6360 x = aux_sym_6360 y)
    (aux_sym_1338 : aux_sym_9748 y = 0) : 0 ≤ aux_sym_9748 x := by
  by_contra hc
  apply absurd h (not_le.mpr _)
  rw [rep hx, rep hy, aux_lem_12245, hl, aux_sym_1338]
  exact Or.inr ⟨rfl, by omega⟩

theorem aux_eq_lem_3879 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : aux_sym_6360 x = aux_sym_6360 y) (h2 : aux_sym_9748 x = aux_sym_9748 y) :
    x = y := by
  rw [rep hx, rep hy, h1, h2]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lt_lem_1303 (S : aux_sym_348 2 K F D) (d : S.Dir) {g h : F} (hgh : S.aux_sym_6643 g < S.aux_sym_6643 h) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    intro h0; rw [h0, map_zero] at hgh; exact absurd hgh (not_lt.mpr zero_le)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hh)
  have h_step_35444 := (Valuation.ne_zero_iff S.aux_sym_6643).mpr hg
  have h_step_30966 := (Valuation.ne_zero_iff S.aux_sym_6643).mpr hh
  have l := aux_lt_lem_586 h_step_35444 h_step_30966 hgh (by rw [S.aux_sym_4058, S.aux_sym_4058])
  rw [← S.size d, ← S.size d] at l
  exact aux_lt_lem_1332 ((Valuation.ne_zero_iff _).mpr hg) ((Valuation.ne_zero_iff _).mpr hh) l

theorem aux_eq_lem_16410 (S : aux_sym_348 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0)
    (h0 : S.aux_sym_6643 g = X) (hd : ∀ d, S.w d g ≤ X) : ∀ d, S.w d g = X := by
  have hg : g ≠ 0 := by intro h; rw [h, map_zero] at h0; exact hX h0.symm
  have nd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  have hl : ∀ d, aux_sym_6360 (S.w d g) = aux_sym_6360 X := fun d => by rw [S.size d, h0]
  have hnn : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) := fun d => aux_le_lem_6009 (nd d) hX (hd d) (hl d) aux_sym_1338
  intro d
  have hle := single_le_finsum d (S.fin g) hnn
  rw [S.sum g] at hle
  exact aux_eq_lem_3879 (nd d) hX (hl d) (by rw [aux_sym_1338]; exact le_antisymm hle (hnn d))

theorem aux_lt_lem_928 (S : aux_sym_348 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0)
    (h0 : S.aux_sym_6643 g ≤ X) (hd : ∀ d, S.w d g ≤ X) (d1 : S.Dir) (h1 : S.w d1 g < X) : S.aux_sym_6643 g < X := by
  by_contra hc
  have := aux_eq_lem_16410 S g X hX aux_sym_1338 (le_antisymm h0 (not_lt.mp hc)) hd d1
  exact absurd h1 (by rw [this]; exact lt_irrefl _)
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem lt_of_valuation_lem_165 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (hn : aux_sym_7087 w a) :
    w (aux_sym_246 a) < w 4 * min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ^ 8 := by
  have h_step_22137 : 0 < aux_sym_4 w a ^ 8 := pow_pos (zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)) 8
  have h := hn
  rw [aux_sym_7087, aux_sym_5, aux_sym_43, div_pow, ← mul_div_assoc] at h
  exact (div_lt_div_iff_of_pos_right h_step_22137).mp h

theorem lt_of_valuation_lem_134 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 w a) :
    w (aux_sym_246 a) < w (4 * a 1 ^ 8) ∧ w (aux_sym_246 a) < w (4 * a 3 ^ 8) := by
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 w a ha heq hn
  have h := lt_of_valuation_lem_165 w a ha hn
  rw [aux_sym_3145, h23, max_self, max_self] at h
  rw [map_mul, map_pow, map_mul, map_pow]
  exact ⟨h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_left _ _) 8)),
    h.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (min_le_right _ _) 8))⟩

theorem of_valuation_lem_42 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (h1 : w (aux_sym_246 a) < w (4 * a 1 ^ 8)) (h3 : w (aux_sym_246 a) < w (4 * a 3 ^ 8)) : aux_sym_7087 w a := by
  have h_step_22137 : 0 < aux_sym_4 w a ^ 8 := pow_pos (zero_lt_iff.mpr (ne_zero_of_valuation_lem_12 w a ha)) 8
  rw [aux_sym_7087, aux_sym_5, aux_sym_43, div_pow, ← mul_div_assoc, div_lt_div_iff_of_pos_right h_step_22137]
  rw [map_mul, map_pow] at h1 h3
  rcases min_choice (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;> rw [h]
  · exact h1.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))
  · exact h3.trans_le (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (le_max_right _ _) 8))

theorem aux_lem_3314 (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 S.aux_sym_6643 a) : aux_sym_7087 (S.w d) a := by
  obtain ⟨h1, h3⟩ := lt_of_valuation_lem_134 S.aux_sym_6643 a ha heq hn
  exact of_valuation_lem_42 (S.w d) a ha (aux_lt_lem_1303 S d h1) (aux_lt_lem_1303 S d h3)

theorem of_valuation_lem_13 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h_step_2799 : aux_sym_9970 D a)
    (hz : auxDef_71 D w δ a X) (aux_sym_9897 : aux_sym_43 w a = 1) (hX : X < w 2 * aux_sym_2 D w a ^ 2) : aux_sym_7087 w a := by
  obtain ⟨s, hR, hz2, -⟩ := hz
  have hem := eq_of_valuation_lem_302 w δ a h_step_2799.ne s hR
  have hpos : aux_sym_7 D w (aux_sym_389 s a) ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
  rw [aux_sym_7, hem, aux_sym_9897, eq_of_valuation_lem_118 w a h_step_2799.eq, eq_of_valuation_lem_9, one_pow, one_pow, mul_one, one_mul] at hpos
  by_contra hn
  rw [aux_sym_7087, aux_sym_9897, one_pow, mul_one, not_lt] at hn
  rw [max_eq_left hn] at hpos
  have hnb : aux_sym_5 w a ≠ 0 := by
    rw [aux_sym_5]; apply div_ne_zero
    · rw [Valuation.ne_zero_iff, aux_sym_246]; exact sub_ne_zero.mpr h_step_2799.off.1
    · exact pow_ne_zero _ (ne_zero_of_valuation_lem_12 w a h_step_2799.ne)
  rw [pow_two (aux_sym_5 w a), ← mul_assoc, mul_div_cancel_right₀ _ hnb] at hpos
  have h1 : (w 2 * aux_sym_2 D w a ^ 2) ^ 2 ≤ X ^ 2 := by
    rw [mul_pow, ← eq_of_valuation_lem_148, ← pow_mul, mul_comm]
    exact (mul_le_mul' le_rfl hn).trans hpos
  exact absurd h1 (not_le.mpr (pow_lt_pow_left₀ hX zero_le two_ne_zero))

theorem aux_eq_zero_lem_1128 (S : aux_sym_348 2 K F D) (a : Fin 4 → F) : aux_sym_9748 (aux_sym_2 D S.aux_sym_6643 a) = 0 := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.aux_sym_6643 (aux_sym_68 D a q.1 q.2))
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.aux_sym_6643 (a i))
  rw [aux_sym_2, hq, aux_sym_4, hi, ← map_pow, ← map_div₀]
  exact S.aux_sym_4058 _

theorem aux_ne_zero_lem_511 (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 S.aux_sym_6643 a) (aux_sym_9897 : aux_sym_43 S.aux_sym_6643 a = 1) :
    aux_sym_6360 (aux_sym_43 (S.w d) a) = 0 ∧ aux_sym_43 (S.w d) a ≠ 0 := by
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 S.aux_sym_6643 a ha heq hn
  obtain ⟨h_step_39727, h_step_23490⟩ := aux_eq_lem_8569 (S.w d) a ha heq (aux_lem_3314 S d a ha heq hn)
  have hN := ne_zero_of_valuation_lem_12 S.aux_sym_6643 a ha
  have h13 : S.aux_sym_6643 (a 1) = S.aux_sym_6643 (a 3) := by
    rw [aux_sym_43, div_eq_one_iff_eq hN, of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self] at aux_sym_9897
    exact le_antisymm ((le_max_left _ _).trans (aux_sym_9897 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (aux_sym_9897 ▸ min_le_left _ _))
  have n1 : S.w d (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have aux_sym_1186 : S.w d (a 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 3)
  have h_step_50066 : aux_sym_6360 (S.w d (a 1)) = aux_sym_6360 (S.w d (a 3)) := by rw [S.size, S.size, h13]
  have h_step_31198 : aux_sym_43 (S.w d) a = min (S.w d (a 1)) (S.w d (a 3)) / max (S.w d (a 1)) (S.w d (a 3)) := by
    rw [aux_sym_43, of_valuation_lem_9, h_step_39727, h_step_23490, max_self, max_self]
  have aux_sym_2099 : aux_sym_6360 (min (S.w d (a 1)) (S.w d (a 3))) = aux_sym_6360 (S.w d (a 1)) := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_step_50066.symm
  have hmax : aux_sym_6360 (max (S.w d (a 1)) (S.w d (a 3))) = aux_sym_6360 (S.w d (a 1)) := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h]; exact h_step_50066.symm
  have aux_sym_6281 : min (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases min_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  have aux_sym_4537 : max (S.w d (a 1)) (S.w d (a 3)) ≠ 0 := by
    rcases max_choice (S.w d (a 1)) (S.w d (a 3)) with h | h <;> rw [h] <;> assumption
  rw [h_step_31198]
  exact ⟨by rw [aux_eq_lem_11268 aux_sym_6281 aux_sym_4537, aux_sym_2099, hmax, sub_self], div_ne_zero aux_sym_6281 aux_sym_4537⟩

theorem aux_le_lem_1689 (S : aux_sym_348 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (X L : Γ) (h_step_54353 : X ≠ 0) (aux_sym_1338 : aux_sym_9748 X = 0)
    (hn : aux_sym_7087 S.aux_sym_6643 a) (aux_sym_9897 : aux_sym_43 S.aux_sym_6643 a = 1) (h_step_14704 : auxDef_189 D S.aux_sym_6643 a = L)
    (h_step_30822 : auxDef_189 D (S.w d) a = L) (h_step_24291 : X < S.aux_sym_6643 2 * L ^ 2) (h2 : (2 : F) ≠ 0) :
    X ≤ S.w d 2 * (aux_sym_43 (S.w d) a * aux_sym_2 D (S.w d) a) ^ 2 := by
  obtain ⟨hl, hs0⟩ := aux_ne_zero_lem_511 S d a ha heq hn aux_sym_9897
  have hep : aux_sym_2 D (S.w d) a = L * aux_sym_43 (S.w d) a := by
    rw [← h_step_30822, auxDef_189, div_mul_cancel₀ _ hs0]
  have hL : L ≠ 0 := by
    rintro rfl; rw [zero_pow two_ne_zero, mul_zero] at h_step_24291; exact absurd h_step_24291 (not_lt.mpr zero_le)
  have h_step_44981 : aux_sym_9748 L = 0 := by rw [← h_step_14704, auxDef_189, aux_sym_9897, div_one, aux_eq_zero_lem_1128]
  have h_step_9909 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_step_592 : S.aux_sym_6643 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero _ hL
  apply le_of_lt
  rw [hep]
  have hA : aux_sym_43 (S.w d) a * (L * aux_sym_43 (S.w d) a) ≠ 0 := mul_ne_zero hs0 (mul_ne_zero hL hs0)
  apply aux_lt_lem_1332 h_step_54353 (mul_ne_zero h_step_9909 (pow_ne_zero _ hA))
  have h1 := aux_lt_lem_586 h_step_54353 (mul_ne_zero h_step_592 hL2) h_step_24291
    (by rw [aux_sym_1338, aux_lem_10337 h_step_592 hL2, aux_eq_lem_11043 hL, h_step_44981, S.aux_sym_4058]; simp)
  rw [aux_lem_10854 h_step_592 hL2, aux_lem_27474 hL] at h1
  rw [aux_lem_10854 h_step_9909 (pow_ne_zero _ hA), aux_lem_27474 hA, aux_lem_10854 hs0 (mul_ne_zero hL hs0), aux_lem_10854 hL hs0, hl,
    S.size]
  linarith

theorem lt_of_valuation_lem_73 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (he : w e ≤ 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x * y - c * e) < 1 := by
  have : x * y - c * e = x * (y - e) + e * (x - c) := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hx, one_mul]; exact h2
  · rw [map_mul]
    calc w e * w (x - c) ≤ 1 * w (x - c) := mul_le_mul' he le_rfl
      _ < 1 := by rw [one_mul]; exact h1

theorem lt_of_valuation_lem_196 (w : Valuation F Γ) {x y c e : F} (hx : w x = 1) (hy : w y = 1)
    (h1 : w (x - c) < 1) (h2 : w (y - e) < 1) : w (x / y - c / e) < 1 := by
  have he : w e = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := y) (y := e)
      (by rw [Valuation.map_sub_swap, hy]; exact h2), hy]
  have hc : w c = 1 := by
    rw [Valuation.map_eq_of_sub_lt w (x := x) (y := c)
      (by rw [Valuation.map_sub_swap, hx]; exact h1), hx]
  have hy0 : y ≠ 0 := by intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
  have he0 : e ≠ 0 := by intro h; rw [h, map_zero] at he; exact zero_ne_one he
  have : x / y - c / e = (e * (x - c) - c * (y - e)) / (y * e) := by field_simp; ring
  rw [this, map_div₀, map_mul, hy, he, mul_one, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
    (max_lt (by rw [map_mul, he, one_mul]; exact h1) (by rw [map_mul, hc, one_mul]; exact h2))

theorem aux_lt_lem_588 (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (h_step_2799 : aux_sym_9970 D a) (hn : aux_sym_7087 S.aux_sym_6643 a)
    (aux_sym_9897 : aux_sym_43 S.aux_sym_6643 a = 1) (h_step_13865 : AuxNs3684 S a) :
    (∃ d, S.w d (a 1) < S.w d (a 3)) ∧ ∃ d, S.w d (a 3) < S.w d (a 1) := by
  have ha := h_step_2799.ne
  have heq := h_step_2799.eq
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 S.aux_sym_6643 a ha heq hn
  have hN := ne_zero_of_valuation_lem_12 S.aux_sym_6643 a ha
  have h13 : S.aux_sym_6643 (a 1) = S.aux_sym_6643 (a 3) := by
    rw [aux_sym_43, div_eq_one_iff_eq hN, of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self] at aux_sym_9897
    exact le_antisymm ((le_max_left _ _).trans (aux_sym_9897 ▸ min_le_right _ _))
      ((le_max_right _ _).trans (aux_sym_9897 ▸ min_le_left _ _))
  have aux_sym_3246 : ∀ k, S.aux_sym_6643 (a k) = S.aux_sym_6643 (a 1) := by
    intro k; fin_cases k
    · exact aux_sym_3145
    · rfl
    · exact h23.trans h13.symm
    · exact h13.symm
  have n1 : S.aux_sym_6643 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (ha 1)
  have one : ∀ i j, S.aux_sym_6643 (a i / a j) = 1 := by
    intro i j; rw [map_div₀, aux_sym_3246 i, aux_sym_3246 j, div_self n1]
  have pos : ∀ (d : S.Dir) k, 0 < S.w d (a k) :=
    fun d k => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (ha k))
  have reg : ∀ i j, (∀ d, S.w d (a i) = S.w d (a j)) →
      ∃ c : K, S.aux_sym_6643 (a i / a j - algebraMap K F c) < 1 := by
    intro i j h
    exact S.regular _ fun d => by rw [map_div₀, h d, div_self (pos d j).ne']
  obtain ⟨c0, aux_sym_6612⟩ := reg 0 1 fun d => (aux_eq_lem_8569 _ a ha heq (aux_lem_3314 S d a ha heq hn)).1
  obtain ⟨c2, r2⟩ := reg 2 3 fun d => (aux_eq_lem_8569 _ a ha heq (aux_lem_3314 S d a ha heq hn)).2
  have key : (∃ c : K, S.aux_sym_6643 (a 3 / a 1 - algebraMap K F c) < 1) → False := by
    rintro ⟨aux_sym_10146, aux_sym_1252⟩
    have aux_sym_9490 : S.aux_sym_6643 (algebraMap K F aux_sym_10146) ≤ 1 := by
      rw [Valuation.map_eq_of_sub_lt S.aux_sym_6643 (x := a 3 / a 1) (y := algebraMap K F aux_sym_10146)
        (by rw [Valuation.map_sub_swap, one]; exact aux_sym_1252), one]
    have happ : ∀ k, ∃ c : K, S.aux_sym_6643 (a k / a 1 - algebraMap K F c) < 1 := by
      intro k; fin_cases k
      · exact ⟨c0, aux_sym_6612⟩
      · refine ⟨1, ?_⟩
        simp only [Fin.mk_one, Fin.isValue, map_one]
        rw [div_self (ha 1), sub_self, map_zero]; exact zero_lt_one
      · refine ⟨c2 * aux_sym_10146, ?_⟩
        have : a 2 / a 1 = a 2 / a 3 * (a 3 / a 1) := by field_simp [ha 1, ha 3]
        simp only [Fin.reduceFinMk, Fin.isValue]
        rw [this, map_mul]
        exact lt_of_valuation_lem_73 S.aux_sym_6643 (one 2 3) aux_sym_9490 r2 aux_sym_1252
      · exact ⟨aux_sym_10146, aux_sym_1252⟩
    obtain ⟨i, j, -, hj⟩ := h_step_13865
    obtain ⟨ci, hci⟩ := happ i
    obtain ⟨aux_sym_4629, hcj⟩ := happ j
    apply hj (aux_sym_4629 / ci)
    have : a j / a i = a j / a 1 / (a i / a 1) := by field_simp [ha 1, ha i]
    rw [this, map_div₀]
    exact lt_of_valuation_lem_196 S.aux_sym_6643 (one j 1) (one i 1) hcj hci
  constructor
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    apply key
    exact S.regular _ fun d => by rw [map_div₀]; exact (div_le_one₀ (pos d 1)).mpr (hno d)
  · by_contra hno
    simp only [not_exists, not_lt] at hno
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀]; exact (div_le_one₀ (pos d 3)).mpr (hno d)
    apply key
    refine ⟨1 / c, ?_⟩
    rw [show a 3 / a 1 = 1 / (a 1 / a 3) by field_simp [ha 1, ha 3], map_div₀, map_one]
    exact lt_of_valuation_lem_196 S.aux_sym_6643 (map_one _) (one 1 3) (by rw [sub_self, map_zero]; exact zero_lt_one) hc
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem lt_of_valuation_lem_65 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 w a) (h : w (a 1) < w (a 3)) :
    aux_sym w a < 1 := by
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 w a ha heq hn
  have h3 : 0 < w (a 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 3))
  rw [aux_sym, of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self, max_eq_right h.le, div_lt_one₀ h3]
  exact h

theorem lt_of_valuation_lem_106 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : aux_sym_7087 w a) (h : w (a 3) < w (a 1)) :
    aux_sym w (aux_sym_648 a) < 1 := by
  obtain ⟨aux_sym_3145, h23⟩ := aux_eq_lem_8569 w a ha heq hn
  have h1 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (ha 1))
  rw [eq_of_valuation_lem_323, of_valuation_lem_9, aux_sym_3145, h23, max_self, max_self, max_eq_left h.le, div_lt_one₀ h1]
  exact h
end
end AuxNs731

theorem AuxNs731 : AuxStruct28 AuxNs29 := by
  unfold AuxStruct28 AuxNs29 AuxNs366
  intro _ _ _ K F _ _ _ _ _ D S a z X _ h_step_2799 L aux_sym_10493 hst
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  obtain ⟨h_step_54353, aux_sym_1338, hF0, h_step_55963⟩ := aux_sym_10493
  obtain ⟨h_step_14704, h_step_30822, -⟩ := hst
  have ha := h_step_2799.ne
  have heq := h_step_2799.eq
  refine ⟨fun hn => ?_, fun h_step_24291 aux_sym_9897 => ?_⟩
  · have hnd := fun d => AuxNs731.aux_lem_3314 S d a ha heq hn
    have aux_sym_989 := AuxNs731.le_of_valuation_lem_303 S.aux_sym_6643 S.δ0 a X h_step_2799 hF0.1 hn h2
    by_cases hlt : S.aux_sym_6643 (aux_sym_1755 D a) < X
    · exact Or.inl hlt
    · exact Or.inr (AuxNs731.aux_eq_lem_16410 S _ X h_step_54353 aux_sym_1338 (le_antisymm aux_sym_989 (not_lt.mp hlt))
        fun d => AuxNs731.le_of_valuation_lem_303 (S.w d) (S.δ d) a X h_step_2799 (h_step_55963 d).1 (hnd d) h2)
  · have h_step_20981 : auxDef_189 D S.aux_sym_6643 a = aux_sym_2 D S.aux_sym_6643 a := by rw [auxDef_189, aux_sym_9897, div_one]
    have hn : aux_sym_7087 S.aux_sym_6643 a := AuxNs731.of_valuation_lem_13                    S.aux_sym_6643 S.δ0 a X h_step_2799 hF0.1 aux_sym_9897
      (by rw [← h_step_20981, h_step_14704]; exact h_step_24291)
    refine ⟨hn, fun h_step_13865 => ?_⟩
    obtain ⟨⟨d1, aux_sym_1538⟩, ⟨d2, aux_sym_5488⟩⟩ := AuxNs731.aux_lt_lem_588            S a h_step_2799 hn aux_sym_9897 h_step_13865
    have hnd := fun d => AuxNs731.aux_lem_3314 S d a                          ha heq hn
    have aux_sym_3389 := AuxNs731.le_of_valuation_lem_291 S.aux_sym_6643 S.δ0 a X                  h_step_54353 h_step_2799 h2 h_step_21241 hF0.1 hn
      (AuxNs731.le_of_valuation_lem_268 S.aux_sym_6643 S.δ0 a X h_step_2799 hF0.1
        (by rw [aux_sym_9897, one_mul, ← h_step_20981, h_step_14704]; exact h_step_24291.le))
    have aux_sym_2926 := fun d => AuxNs731.le_of_valuation_lem_291 (S.w                       d) (S.δ d) a X h_step_54353 h_step_2799 h2 h_step_21241 (h_step_55963 d).1
      (hnd d) (AuxNs731.le_of_valuation_lem_268 (S.w d) (S.δ d) a                        X h_step_2799 (h_step_55963 d).1
        (AuxNs731.aux_le_lem_1689 S d a ha heq X L h_step_54353                       aux_sym_1338 hn aux_sym_9897 h_step_14704 (h_step_30822 d) h_step_24291 h2))
    have hA := AuxNs731.aux_lt_lem_928 S (AuxNs731.aux_sym_6470                       D a) X h_step_54353 aux_sym_1338 aux_sym_3389.1 (fun d => (aux_sym_2926 d).1) d1
      ((aux_sym_2926 d1).2.2.1 aux_sym_1538)
    have hB := AuxNs731.aux_lt_lem_928 S (AuxNs731.aux_sym_1948                       D a) X h_step_54353 aux_sym_1338 aux_sym_3389.2.1 (fun d => (aux_sym_2926 d).2.1) d2
      ((aux_sym_2926 d2).2.2.2 aux_sym_5488)
    refine ⟨?_, ⟨d1, AuxNs731.lt_of_valuation_lem_65 _ a ha heq (hnd                    d1) aux_sym_1538⟩,
      ⟨d2, AuxNs731.lt_of_valuation_lem_106 _ a ha heq (hnd                              d2) aux_sym_5488⟩⟩
    rw [AuxNs731.aux_eq_lem_12227 a h_step_2799 h_step_21241]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt              hB hA)

end aux_sym_5167.aux_sym_4461
