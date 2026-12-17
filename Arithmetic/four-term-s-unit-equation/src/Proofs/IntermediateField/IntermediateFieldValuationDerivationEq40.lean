import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs4611

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_sym_10709 {x : Γ} (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (-aux_sym_9748 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, aux_sym_6360, aux_sym_9748, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem aux_eq_lem_3309 {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, aux_sym_10709 hx⟩

theorem aux_eq_lem_14351 (r : ℝ) (n : ℤ) : aux_sym_6360 (mk r n) = r := by
  simp [aux_sym_6360, mk]

theorem aux_lem_11150 (r : ℝ) (n : ℤ) : aux_sym_9748 (mk r n) = -n := by
  simp [aux_sym_9748, mk]

theorem aux_iff_lem_9 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem aux_sym_291 : (1 : Γ) = mk 0 0 := rfl

theorem aux_lt_lem_1332 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ aux_sym_6360 x < aux_sym_6360 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
    obtain ⟨r', n', rfl⟩ := aux_eq_lem_3309 hy
    simp only [aux_eq_lem_14351] at h
    exact aux_iff_lem_9.mpr (Or.inl h)

theorem aux_lt_lem_1086 {x : Γ} (hx : x ≠ 0) (h0 : aux_sym_9748 x = 0) (h : x < 1) : aux_sym_6360 x < 0 := by
  obtain ⟨r, n, rfl⟩ := aux_eq_lem_3309 hx
  simp only [aux_lem_11150] at h0
  have : n = 0 := by omega
  subst this
  rw [aux_sym_291, aux_iff_lem_9] at h
  simp only [aux_eq_lem_14351]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lt_lem_984 (S : aux_sym_348 2 K F D) {g : F} (hg : S.aux_sym_6643 g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have aux_sym_8036 : S.aux_sym_6643 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := aux_lt_lem_1086 aux_sym_8036 (S.aux_sym_4058 g) hg
  refine aux_lt_lem_1332 one_ne_zero (Or.inr ?_)
  rw [S.size d g, aux_sym_291, aux_eq_lem_14351]
  exact hl

omit [Field F] in
theorem aux_eq_lem_1238 (a : Fin 4 → F) : aux_sym_648 (aux_sym_648 a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem aux_eq_lem_1757 (s : Bool) (a : Fin 4 → F) : aux_sym_389 s (aux_sym_648 a) = aux_sym_389 (!s) a := by
  cases s <;> simp [aux_sym_389, aux_eq_lem_1238]

theorem aux_sym_1973 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_4 w (aux_sym_648 a) = aux_sym_4 w a := by
  unfold aux_sym_4
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (aux_sym_648 a i)) (Finset.mem_univ 1)

def aux_sym_2220 (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem aux_eq_lem_7552 (a : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D (aux_sym_648 a) i j = aux_sym_68 D a (aux_sym_2220 i) (aux_sym_2220 j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem eq_of_valuation_lem_145 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_2 D w (aux_sym_648 a) = aux_sym_2 D w a := by
  unfold aux_sym_2
  rw [aux_sym_1973]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [aux_eq_lem_7552]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (aux_sym_2220 q.1, aux_sym_2220 q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : aux_sym_68 D a q.1 q.2 = aux_sym_68 D (aux_sym_648 a) (aux_sym_2220 q.1) (aux_sym_2220 q.2) := by
      rw [aux_eq_lem_7552]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (aux_sym_648 a) q.1 q.2))
      (Finset.mem_univ (aux_sym_2220 q.1, aux_sym_2220 q.2))

theorem eq_of_valuation_lem_399 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_43 w (aux_sym_648 a) = aux_sym_43 w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / aux_sym_4 w (aux_sym_648 a) = _
  rw [aux_sym_1973, min_comm]; rfl

theorem eq_of_valuation_lem_420 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_6 D w (aux_sym_648 a) = aux_sym_6 D w a := by
  show max (w (aux_sym_68 D a 2 3)) (w (aux_sym_68 D a 0 1)) / aux_sym_4 w (aux_sym_648 a) ^ 2 = _
  rw [aux_sym_1973, max_comm]; rfl

theorem aux_eq_lem_810 {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    aux_sym_246 (aux_sym_648 a) = aux_sym_246 a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem eq_of_valuation_lem_256 (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    aux_sym_5 w (aux_sym_648 a) = aux_sym_5 w a := by
  unfold aux_sym_5; rw [aux_eq_lem_810 h, aux_sym_1973]

theorem aux_eq_lem_6682 (a : Fin 4 → F) : lam D (aux_sym_648 a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem of_valuation_lem_28 {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : auxDef_71 D w δ a X) : auxDef_71 D w δ (aux_sym_648 a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [aux_eq_lem_1757, Bool.not_not]

theorem aux_lem_10208 {S : aux_sym_348 2 K F D} {a : Fin 4 → F} {L : Γ} (h : auxDef_11277 S a L) :
    auxDef_11277 S (aux_sym_648 a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [auxDef_189, eq_of_valuation_lem_145, eq_of_valuation_lem_399]
  · rw [← h2 d]; simp only [auxDef_189, eq_of_valuation_lem_145, eq_of_valuation_lem_399]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (aux_sym_648 a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [aux_eq_lem_6682, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem eq_of_valuation_lem_233 {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : aux_sym_5 w a ≠ aux_sym_43 w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra aux_sym_8036
  have h_step_21241 : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne aux_sym_8036 with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (aux_sym_246 a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ h_step_21241, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have h_step_41068 : w (aux_sym_246 a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : aux_sym_246 a = a 2 ^ 8 - a 3 ^ 8 := by unfold aux_sym_246; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ h_step_41068) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold aux_sym_5 aux_sym_43
  rw [hbe, min_eq_left hle, div_pow]

theorem aux_lem_27787 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem aux_lem_571 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem aux_lem_32772 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := aux_lem_571 hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (aux_lem_27787 hap) h1)

theorem aux_le_lem_6942 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := aux_lem_571 hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem le_of_valuation_lem_461 {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem le_of_valuation_lem_159 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := aux_le_lem_6942 hap (pow_ne_zero 4 hx)
  have B := aux_le_lem_6942 hap (pow_ne_zero 2 hx)
  have C := aux_le_lem_6942 hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((le_of_valuation_lem_461 hw).1.trans hw.le)).trans C

theorem le_of_valuation_lem_262 {w : Valuation F Γ} {δ : F → F} (hap : aux_sym_49 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := aux_lem_571 hap hg (pow_ne_zero 8 hu)
  have B := le_of_valuation_lem_159 hap hw hu
  have C := aux_lem_32772 hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((le_of_valuation_lem_461 hw).2.trans hw.le)).trans C

theorem aux_lem_11282 [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (aux_sym_8036 : ∀ i, a i ≠ 0) (hb : aux_sym_246 a ≠ 0) :
    aux_sym_2142 D δ (aux_sym_648 a) - aux_sym_2142 D δ a =
      aux_sym_246 a * lam D a ^ 2 * (δ (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (aux_sym_246 a / a 3 ^ 8) / (aux_sym_246 a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        aux_sym_68 D a 0 1 * aux_sym_68 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := aux_sym_8036 0; have h1 := aux_sym_8036 1; have h3 := aux_sym_8036 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : aux_sym_246 a / a 1 ^ 8 = aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : aux_sym_2142 D δ (aux_sym_648 a) = aux_sym_246 a * -lam D a *
      symbol D δ (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← aux_eq_lem_6682, ← e2, ← e1, ← aux_eq_lem_810 heq]; rfl
  rw [hx]
  unfold aux_sym_2142 symbol
  generalize δ (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = aux_sym_8753
  generalize δ (aux_sym_246 a / a 3 ^ 8) = aux_sym_10939
  generalize δ (a 1 / a 3) = u4
  have aux_sym_7858 : aux_sym_246 a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = aux_sym_246 a / a 1 ^ 8 := by field_simp
  rw [← e1, aux_sym_7858]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam aux_sym_68 aux_sym_246 at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lt_of_valuation_lem_56 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (aux_sym_8036 : ∀ i, a i ≠ 0) (hbe : aux_sym_246 a ≠ 0) (hp : aux_sym_68 D a 0 1 ≠ 0) (aux_sym_5944 : auxDef_71 D w δ a X)
    (aux_sym_3145 : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : aux_sym_5 w a ≠ aux_sym_43 w a ^ 8) : w (aux_sym_2142 D δ (aux_sym_648 a) - aux_sym_2142 D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (aux_sym_8036 i)
  have aux_sym_5848 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : aux_sym_4 w a = w (a 2) := by
    unfold aux_sym_4
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← aux_sym_3145]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have aux_sym_9897 : aux_sym_43 w a = w (a 0 / a 2) := by
    unfold aux_sym_43; rw [← aux_sym_3145, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : aux_sym w a = w (a 0 / a 2) := by unfold aux_sym; rw [← aux_sym_3145, max_self, hN, map_div₀]
  have h_step_48977 : aux_sym w (aux_sym_648 a) = 1 := by
    show max (w (a 2)) (w (a 3)) / aux_sym_4 w (aux_sym_648 a) = 1
    rw [aux_sym_1973, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : aux_sym_5 w a = w (aux_sym_246 a / a 2 ^ 8) := by unfold aux_sym_5; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have h_step_41992 : w (aux_sym_246 a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← aux_sym_3145, max_self]
  have hlt : w (aux_sym_246 a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne h_step_41992 (by rw [← hnb, ← aux_sym_9897]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (aux_sym_68 D a q.1 q.2))
  have hmax : ∀ i j, w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_step_38512 : w (aux_sym_68 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (aux_sym_68 D a q.1 q.2) ≠ 0 := fun h0 => h_step_38512 (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have aux_sym_2439 : aux_sym_68 D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : aux_sym_2 D w a = w (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) := by
    unfold aux_sym_2; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := aux_sym_5944
  have h_step_51285 : aux_sym_2 D w (aux_sym_389 s a) = aux_sym_2 D w a ∧ aux_sym_5 w (aux_sym_389 s a) = aux_sym_5 w a ∧
      aux_sym_6 D w (aux_sym_389 s a) = aux_sym_6 D w a ∧ aux_sym w (aux_sym_389 s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨eq_of_valuation_lem_145 _ _, eq_of_valuation_lem_256 _ heq, eq_of_valuation_lem_420 _ _, ?_⟩
      have hR' : aux_sym_644 D w δ (aux_sym_648 a) := hR
      unfold aux_sym_644 at hR'
      rw [if_neg (by rw [h_step_48977]; exact lt_irrefl _), aux_eq_lem_1238] at hR'
      show aux_sym w (aux_sym_648 a) = _
      rw [h_step_48977, ← hem, hR'.1]
  obtain ⟨hs1, aux_sym_4074, h_step_49251, h_step_6837⟩ := h_step_51285
  unfold aux_sym_2658 at hz
  have hpos : aux_sym_7 D w (aux_sym_389 s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have h_step_16054 : (aux_sym_6 D w a * aux_sym_2 D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← h_step_49251]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (le_of_valuation_lem_461 hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, h_step_52370⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (aux_sym_246 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (aux_sym_246 a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨aux_sym_246 a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (aux_sym_8036 2)), (max_eq_left h).symm, hlt⟩
  have h_step_3163 : aux_sym_7 D w (aux_sym_389 s a) = w ((aux_sym_68 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (aux_sym_246 a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold aux_sym_7; rw [hs1, aux_sym_4074, h_step_6837, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have hg : aux_sym_246 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (aux_sym_8036 3))
  have aux_sym_2947 := le_of_valuation_lem_262 hap hw hg hh
  have aux_sym_4735 := aux_lem_32772 hap hh
  rw [aux_lem_11282 δ heq aux_sym_8036 hbe]
  set E2 := δ (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (aux_sym_246 a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (aux_sym_246 a / a 3 ^ 8) / (aux_sym_246 a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with h_step_24255
  set aux_sym_10280 := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with h_step_46934
  have f1 : w (aux_sym_68 D a 3 1 / aux_sym_68 D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have aux_sym_2616 : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have aux_sym_9157 : w (a 0 / a 1) = 1 := by rw [map_div₀, aux_sym_3145, div_self (hwa 1)]
  have aux_sym_2362 : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := aux_sym_8036
  have h0 := aux_sym_8036 0; have h1 := aux_sym_8036 1; have h2 := aux_sym_8036 2; have h3 := aux_sym_8036 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (aux_sym_246 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (aux_sym_246 a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((aux_sym_68 D a 3 1 / aux_sym_68 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr aux_sym_5848)).mpr aux_sym_2947
    have aux_sym_3991 : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr h_step_52370
    have hr : w ((aux_sym_68 D a 3 1 / aux_sym_68 D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, aux_sym_2616, aux_sym_9157, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) aux_sym_3991
    have hP : 0 < w ((aux_sym_68 D a q.1 q.2 / a 2 ^ 2) ^ 4 * (aux_sym_246 a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero aux_sym_2439 (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (aux_sym_246 a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (h_step_3163 ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * aux_sym_10280 * a 0 ^ 7 * aux_sym_68 D a 0 1 * aux_sym_68 D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        aux_sym_68 D a 0 1 / a 2 ^ 2 * (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) *
        ((aux_sym_68 D a 3 1 / aux_sym_68 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * aux_sym_10280)) := by
      field_simp
    have g1 : w (-4 * aux_sym_10280) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (aux_sym_4735.trans_lt hw)
    have hr : w ((aux_sym_68 D a 3 1 / aux_sym_68 D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * aux_sym_10280)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, aux_sym_2616, aux_sym_9157, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le aux_sym_2362)) g1
    have hp0 : 0 < w (aux_sym_68 D a 0 1 / a 2 ^ 2) * w (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (aux_sym_68 D a 0 1 / a 2 ^ 2) ≤ aux_sym_6 D w a := by
      unfold aux_sym_6
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have h_step_41124 : aux_sym_6 D w a * aux_sym_2 D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h_step_16054
    rw [key, map_mul, map_mul]
    calc w (aux_sym_68 D a 0 1 / a 2 ^ 2) * w (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) * _
        < w (aux_sym_68 D a 0 1 / a 2 ^ 2) * w (aux_sym_68 D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ aux_sym_6 D w a * aux_sym_2 D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := h_step_41124

theorem of_valuation_lem_38 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (h_step_2799 : aux_sym_9970 D a) (aux_sym_5944 : auxDef_71 D w δ a X)
    (hb : aux_sym_5 w a ≠ aux_sym_43 w a ^ 8) : w (aux_sym_2142 D δ (aux_sym_648 a) - aux_sym_2142 D δ a) < X := by
  have aux_sym_3145 := eq_of_valuation_lem_233 (w := w) h_step_2799.eq hb
  have h_step_49371 : (aux_sym_648 a) 0 ^ 8 + (aux_sym_648 a) 3 ^ 8 = (aux_sym_648 a) 1 ^ 8 + (aux_sym_648 a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -h_step_2799.eq
  have h23 : w (a 2) = w (a 3) :=
    eq_of_valuation_lem_233 (w := w) (a := aux_sym_648 a) h_step_49371 (by rw [eq_of_valuation_lem_256 w h_step_2799.eq, eq_of_valuation_lem_399]; exact hb)
  have hbe : aux_sym_246 a ≠ 0 := sub_ne_zero.mpr h_step_2799.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact lt_of_valuation_lem_56 hw hap h_step_2799.eq h_step_2799.ne hbe (h_step_2799.aux_sym_8187 0 1 (by decide)) aux_sym_5944 aux_sym_3145 h23 hle hb
  · have := lt_of_valuation_lem_56 (a := aux_sym_648 a) hw hap h_step_49371 (fun i => by fin_cases i <;> exact h_step_2799.ne _)
      (by rw [aux_eq_lem_810 h_step_2799.eq]; exact hbe) (h_step_2799.aux_sym_8187 2 3 (by decide)) (of_valuation_lem_28 aux_sym_5944) h23 aux_sym_3145
      hle (by rw [eq_of_valuation_lem_256 w h_step_2799.eq, eq_of_valuation_lem_399]; exact hb)
    rwa [aux_eq_lem_1238, Valuation.map_sub_swap] at this

theorem of_valuation_lem_37 [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : aux_sym_49 2 w δ) (h_step_2799 : aux_sym_9970 D a)
    (h : aux_sym_142 D w δ a X) : aux_sym_142 D w δ (aux_sym_648 a) X := by
  obtain ⟨aux_sym_5944, aux_sym_6598⟩ := h
  refine ⟨of_valuation_lem_28 aux_sym_5944, ?_⟩
  rw [eq_of_valuation_lem_256 w h_step_2799.eq, eq_of_valuation_lem_399]
  by_cases hb : aux_sym_5 w a = aux_sym_43 w a ^ 8
  · exact Or.inl hb
  right
  rcases aux_sym_6598 with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact of_valuation_lem_38 hw hap h_step_2799 aux_sym_5944 hb

end AuxNs4611

theorem AuxNs4611 : auxDef_251 := by
  intro K F _ _ _ _ _ D S a z X _ h_step_2799 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.aux_sym_6643 2 < 1 := by simpa using S.small
  obtain ⟨hX, aux_sym_1338, h0, hd⟩ := hF
  exact ⟨⟨hX, aux_sym_1338, AuxNs4611.of_valuation_lem_37 h2 S.aux_sym_1668 h_step_2799 h0,
    fun d => AuxNs4611.of_valuation_lem_37 (AuxNs4611.aux_lt_lem_984 S h2 d) (S.ap d) h_step_2799 (hd d)⟩,
    AuxNs4611.aux_lem_10208 hS⟩

end aux_sym_5167.aux_sym_4461
