import Proofs.IntermediateField.IntermediateFieldValuationDerivation67

noncomputable section

namespace aux_sym_5167.aux_sym_4461

open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 IntermediateField

namespace AuxNs1951

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_sym_10709 {x : Γ} (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (-aux_sym_9748 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, aux_sym_6360, aux_sym_9748, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem aux_eq_lem_14351 (r : ℝ) (n : ℤ) : aux_sym_6360 (mk r n) = r := by
  simp [aux_sym_6360, mk]

theorem aux_lem_11150 (r : ℝ) (n : ℤ) : aux_sym_9748 (mk r n) = -n := by
  simp [aux_sym_9748, mk]

theorem aux_iff_lem_43 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem aux_iff_lem_9 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem aux_sym_9493 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem eq_zero_of_sum_lem {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_lt_lem_1220 (S : aux_sym_348 2 K F D) {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := aux_sym_10709 ((Valuation.ne_zero_iff S.aux_sym_6643).mpr hx)
  have e2 := aux_sym_10709 ((Valuation.ne_zero_iff S.aux_sym_6643).mpr hy)
  rw [S.aux_sym_4058] at e1 e2
  rw [e1, e2, aux_iff_lem_9] at h
  have aux_sym_7858 := aux_sym_10709 ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have aux_sym_755 := aux_sym_10709 ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at aux_sym_7858 aux_sym_755
  rw [aux_sym_7858, aux_sym_755, aux_iff_lem_9]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem aux_le_lem_4161 (S : aux_sym_348 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.aux_sym_6643 g) : 0 ≤ aux_sym_9748 (S.w d g) := by
  have e1 := aux_sym_10709 ((Valuation.ne_zero_iff S.aux_sym_6643).mpr hg)
  rw [S.aux_sym_4058] at e1
  have aux_sym_7858 := aux_sym_10709 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at aux_sym_7858
  rw [aux_sym_7858, e1, aux_iff_lem_43] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem aux_eq_lem_1735 (S : aux_sym_348 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : aux_sym_9748 (S.w d g) = 0) :
    S.w d g = S.aux_sym_6643 g := by
  have e1 := aux_sym_10709 ((Valuation.ne_zero_iff S.aux_sym_6643).mpr hg)
  rw [S.aux_sym_4058] at e1
  have aux_sym_7858 := aux_sym_10709 ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at aux_sym_7858
  rw [aux_sym_7858, h]
  exact e1.symm

def aux_sym_341 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def aux_sym_1112 (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def aux_sym_5862 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)

def aux_sym_8942 (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := aux_sym_68 D a i j / (a i * a j)

theorem of_valuation_lem_9 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_4 w a = max (aux_sym_341 w a) (aux_sym_1112 w a) := by
  unfold aux_sym_4 aux_sym_341 aux_sym_1112
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases aux_sym_9493 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem aux_eq_lem_2048 (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    auxDef_189 D w a = aux_sym_5862 D w a / (aux_sym_341 w a * aux_sym_1112 w a) := by
  have h1 : aux_sym_341 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : aux_sym_1112 w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (aux_sym_341 w a) (aux_sym_1112 w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (aux_sym_341 w a) (aux_sym_1112 w a) ≠ 0 := by
    rcases min_choice (aux_sym_341 w a) (aux_sym_1112 w a) with e | e <;> rw [e] <;> assumption
  show aux_sym_5862 D w a / aux_sym_4 w a ^ 2 / (min (aux_sym_341 w a) (aux_sym_1112 w a) / aux_sym_4 w a) = _
  rw [of_valuation_lem_9, ← max_mul_min (aux_sym_341 w a) (aux_sym_1112 w a)]
  field_simp

theorem lt_of_valuation_lem_61 (w : Valuation F Γ) {a : Fin 4 → F} (hs : aux_sym_9970 D a) : 0 < aux_sym_5862 D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.aux_sym_8187 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem le_of_valuation_lem_239 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (aux_sym_68 D a i j) ≤ aux_sym_5862 D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem aux_eq_zero_lem_934 (a : Fin 4 → F) (i : Fin 4) : aux_sym_68 D a i i = 0 := by
  simp only [aux_sym_68]; ring

theorem aux_eq_lem_7272 (a : Fin 4 → F) (i j : Fin 4) : aux_sym_68 D a j i = -aux_sym_68 D a i j := by
  simp only [aux_sym_68]; ring

theorem aux_decl_650 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * aux_sym_68 D a i j = a i * aux_sym_68 D a k j - a j * aux_sym_68 D a k i := by
  simp only [aux_sym_68]; ring

theorem aux_eq_lem_4985 (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    aux_sym_8942 D a k l - aux_sym_8942 D a i j = aux_sym_8942 D a j l - aux_sym_8942 D a i k := by
  unfold aux_sym_8942 aux_sym_68
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem aux_eq_lem_4254 [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have h_step_21241 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_step_21241
  linear_combination h

theorem aux_sym_4145 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * aux_sym_68 D b 2 3 - b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1 = aux_sym_246 b * aux_sym_68 D b 1 3 := by
  unfold aux_sym_246 aux_sym_68
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem aux_sym_8404 {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * aux_sym_68 D b 2 3 - b 1 ^ 7 * b 2 * aux_sym_68 D b 0 1 = aux_sym_246 b * aux_sym_68 D b 0 2 := by
  unfold aux_sym_246 aux_sym_68
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end AuxNs1951

namespace AuxNs1951

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_iff_lem_581 {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem eq_of_valuation_lem_259 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have h_step_14239 : w x = N := e ▸ hmax
    refine ⟨h_step_14239, ?_⟩
    by_contra aux_sym_8036
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, h_step_14239]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, h_step_14239] at h
    exact lt_irrefl _ h
  · have h_step_18367 : w y = N := e ▸ hmax
    refine ⟨?_, h_step_18367⟩
    by_contra aux_sym_8036
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_step_18367]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx aux_sym_8036) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, h_step_18367] at h
    exact lt_irrefl _ h

theorem aux_sym_1973 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_4 w (aux_sym_648 a) = aux_sym_4 w a := by
  rw [of_valuation_lem_9, of_valuation_lem_9, max_comm]
  rfl

theorem aux_eq_lem_10592 (a : Fin 4 → F) : aux_sym_648 a = fun i => a (i + 2) := by
  funext i
  rcases aux_sym_9493 i with rfl | rfl | rfl | rfl <;> rfl

theorem eq_of_valuation_lem_316 (w : Valuation F Γ) (a : Fin 4 → F) : aux_sym_5862 D w (aux_sym_648 a) = aux_sym_5862 D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold aux_sym_5862
  rw [aux_eq_lem_10592]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (aux_sym_68 D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : aux_sym_68 D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = aux_sym_68 D a q.1 q.2 := by
      simp only [aux_sym_68, e]
    rw [h2] at this
    exact this

theorem aux_sym_8482 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (aux_sym_8036 : ∀ i, b i ≠ 0) (hT : 0 < aux_sym_5862 D w b)
    (hR : aux_sym_644 D w δ b) :
    aux_sym_1112 w b * w (aux_sym_68 D b 0 1) < aux_sym_341 w b * aux_sym_5862 D w b ∧ aux_sym_341 w b * w (aux_sym_68 D b 2 3) < aux_sym_1112 w b * aux_sym_5862 D w b ∧
    w (aux_sym_68 D b 0 1) < aux_sym_5862 D w b ∧ w (aux_sym_68 D b 2 3) < aux_sym_5862 D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (aux_sym_8036 i)
  have hm1 : 0 < aux_sym_341 w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : aux_sym_4 w b = max (aux_sym_341 w b) (aux_sym_1112 w b) := of_valuation_lem_9 w b
  have hN : 0 < aux_sym_4 w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have h_step_16467 : aux_sym_341 w b ≤ aux_sym_4 w b := hNe ▸ le_max_left _ _
  have h_step_17851 : aux_sym_1112 w b ≤ aux_sym_4 w b := hNe ▸ le_max_right _ _
  unfold aux_sym_644 at hR
  split_ifs at hR with hem
  · have h_step_7172 : aux_sym_341 w b < aux_sym_4 w b := by
      have h := hem
      unfold aux_sym at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : aux_sym_4 w b * w (aux_sym_68 D b 0 1) < aux_sym_341 w b * aux_sym_5862 D w b := by
      have h := hR.1
      unfold aux_sym_2030 aux_sym aux_sym_2 at h
      exact (aux_iff_lem_581 hN).mp h
    have aux_sym_3668 : aux_sym_1112 w b = aux_sym_4 w b := by
      rcases lt_max_iff.mp (hNe ▸ h_step_7172) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have aux_sym_918 : w (aux_sym_68 D b 0 1) < aux_sym_5862 D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' h_step_16467 le_rfl))
    have hbe : w (aux_sym_246 b) ≤ aux_sym_341 w b ^ 8 := by
      unfold aux_sym_246
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have h_step_38544 : aux_sym_341 w b ^ 8 < aux_sym_4 w b ^ 8 := pow_lt_pow_left₀ h_step_7172 zero_le (by norm_num)
    have h_step_2177 := eq_of_valuation_lem_259 w (x := b 2) (y := b 3) (N := aux_sym_4 w b) aux_sym_3668 (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = aux_sym_246 b by unfold aux_sym_246; linear_combination -he]
      exact hbe.trans_lt h_step_38544)
    have hD := aux_eq_lem_4254 (D := D) he
    have hB : aux_sym_4 w b ^ 7 * (aux_sym_341 w b * w (aux_sym_68 D b 2 3)) ≤ aux_sym_341 w b ^ 8 * aux_sym_5862 D w b := by
      have aux_sym_4595 : aux_sym_341 w b ^ 7 * (aux_sym_4 w b * w (aux_sym_68 D b 0 1)) < aux_sym_341 w b ^ 8 * aux_sym_5862 D w b := by
        rw [show aux_sym_341 w b ^ 8 * aux_sym_5862 D w b = aux_sym_341 w b ^ 7 * (aux_sym_341 w b * aux_sym_5862 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = aux_sym_341 w b := (max_eq_right hk).symm
        have e := aux_sym_4145 he hD
        have aux_sym_6589 := w.map_add (b 0 ^ 7 * b 3 * aux_sym_68 D b 0 1) (aux_sym_246 b * aux_sym_68 D b 1 3)
        rw [← eq_add_of_sub_eq' e] at aux_sym_6589
        simp only [map_mul, map_pow, h_step_2177.1, h_step_2177.2, hx1] at aux_sym_6589
        rw [show aux_sym_4 w b ^ 7 * (aux_sym_341 w b * w (aux_sym_68 D b 2 3)) =
          aux_sym_4 w b ^ 7 * aux_sym_341 w b * w (aux_sym_68 D b 2 3) from (mul_assoc _ _ _).symm]
        refine aux_sym_6589.trans (max_le ?_ ?_)
        · refine le_trans ?_ aux_sym_4595.le
          rw [show aux_sym_341 w b ^ 7 * (aux_sym_4 w b * w (aux_sym_68 D b 0 1)) =
            aux_sym_341 w b ^ 7 * aux_sym_4 w b * w (aux_sym_68 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (le_of_valuation_lem_239 w b 1 3)
      · have hx0 : w (b 0) = aux_sym_341 w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := aux_sym_8404 he hD
        have aux_sym_6589 := w.map_add (b 1 ^ 7 * b 2 * aux_sym_68 D b 0 1) (aux_sym_246 b * aux_sym_68 D b 0 2)
        rw [← eq_add_of_sub_eq' e] at aux_sym_6589
        simp only [map_mul, map_pow, h_step_2177.1, h_step_2177.2, hx0] at aux_sym_6589
        rw [show aux_sym_4 w b ^ 7 * (aux_sym_341 w b * w (aux_sym_68 D b 2 3)) =
          aux_sym_4 w b ^ 7 * aux_sym_341 w b * w (aux_sym_68 D b 2 3) from (mul_assoc _ _ _).symm]
        refine aux_sym_6589.trans (max_le ?_ ?_)
        · refine le_trans ?_ aux_sym_4595.le
          rw [show aux_sym_341 w b ^ 7 * (aux_sym_4 w b * w (aux_sym_68 D b 0 1)) =
            aux_sym_341 w b ^ 7 * aux_sym_4 w b * w (aux_sym_68 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (le_of_valuation_lem_239 w b 0 2)
    have aux_sym_8366 : 0 < aux_sym_4 w b ^ 7 := pow_pos hN 7
    have h_step_18030 : aux_sym_341 w b ^ 7 < aux_sym_4 w b ^ 7 := pow_lt_pow_left₀ h_step_7172 zero_le (by norm_num)
    have aux_sym_3199 : w (aux_sym_68 D b 2 3) < aux_sym_5862 D w b := by
      have h2 : aux_sym_4 w b ^ 7 * (aux_sym_341 w b * w (aux_sym_68 D b 2 3)) < aux_sym_4 w b ^ 7 * (aux_sym_341 w b * aux_sym_5862 D w b) := by
        refine hB.trans_lt ?_
        rw [show aux_sym_341 w b ^ 8 * aux_sym_5862 D w b = aux_sym_341 w b ^ 7 * (aux_sym_341 w b * aux_sym_5862 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_step_18030 (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left aux_sym_8366).mp h2)
    have A2 : aux_sym_341 w b * w (aux_sym_68 D b 2 3) < aux_sym_1112 w b * aux_sym_5862 D w b := by
      rw [aux_sym_3668]
      have h2 : aux_sym_4 w b ^ 7 * (aux_sym_341 w b * w (aux_sym_68 D b 2 3)) < aux_sym_4 w b ^ 7 * (aux_sym_4 w b * aux_sym_5862 D w b) := by
        refine hB.trans_lt ?_
        rw [show aux_sym_4 w b ^ 7 * (aux_sym_4 w b * aux_sym_5862 D w b) = aux_sym_4 w b ^ 8 * aux_sym_5862 D w b by
          rw [pow_succ (aux_sym_4 w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_step_38544 hT
      exact (mul_lt_mul_iff_of_pos_left aux_sym_8366).mp h2
    exact ⟨by rw [aux_sym_3668]; exact h1, A2, aux_sym_918, aux_sym_3199⟩
  · have h_step_19222 : aux_sym_341 w b = aux_sym_4 w b := by
      refine le_antisymm h_step_16467 ?_
      have h := not_lt.mp hem
      unfold aux_sym at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have h_step_49309 : aux_sym_1112 w b = aux_sym_4 w b := by
      have h := hR.1
      unfold aux_sym at h
      rw [aux_sym_1973] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (aux_sym_68 D b 0 1)) (w (aux_sym_68 D b 2 3)) < aux_sym_5862 D w b := by
      have h := hR.2.2.1
      unfold aux_sym_6 aux_sym_2 at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have aux_sym_918 := lt_of_le_of_lt (le_max_left _ _) hnn
    have aux_sym_3199 := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [h_step_19222, h_step_49309]
    exact ⟨mul_lt_mul_of_pos_left aux_sym_918 hN, mul_lt_mul_of_pos_left aux_sym_3199 hN, aux_sym_918, aux_sym_3199⟩

theorem aux_sym_5278 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : aux_sym_9970 D a)
    (s : Bool) (hR : aux_sym_644 D w δ (aux_sym_389 s a)) :
    aux_sym_1112 w a * w (aux_sym_68 D a 0 1) < aux_sym_341 w a * aux_sym_5862 D w a ∧ aux_sym_341 w a * w (aux_sym_68 D a 2 3) < aux_sym_1112 w a * aux_sym_5862 D w a ∧
    w (aux_sym_68 D a 0 1) < aux_sym_5862 D w a ∧ w (aux_sym_68 D a 2 3) < aux_sym_5862 D w a := by
  cases s
  · exact aux_sym_8482 w δ hs.eq hs.ne (lt_of_valuation_lem_61 w hs) hR
  · have he : aux_sym_648 a 0 ^ 8 + aux_sym_648 a 3 ^ 8 = aux_sym_648 a 1 ^ 8 + aux_sym_648 a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have aux_sym_8036 : ∀ i, aux_sym_648 a i ≠ 0 := by
      intro i
      rcases aux_sym_9493 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < aux_sym_5862 D w (aux_sym_648 a) := by rw [eq_of_valuation_lem_316]; exact lt_of_valuation_lem_61 w hs
    have h := aux_sym_8482 w δ he aux_sym_8036 hT hR
    rw [eq_of_valuation_lem_316] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end AuxNs1951

namespace AuxNs1951

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem le_of_valuation_lem_168 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ aux_sym_341 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem le_of_valuation_lem_397 (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ aux_sym_1112 w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem eq_of_valuation_lem_253 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (aux_sym_68 D a j i) = w (aux_sym_68 D a i j) := by
  rw [aux_eq_lem_7272 a i j, Valuation.map_neg]

theorem eq_of_valuation_lem_23 (w : Valuation F Γ) {a : Fin 4 → F} (aux_sym_8036 : ∀ i, a i ≠ 0) (hT : 0 < aux_sym_5862 D w a)
    (A1 : aux_sym_1112 w a * w (aux_sym_68 D a 0 1) < aux_sym_341 w a * aux_sym_5862 D w a)
    (A2 : aux_sym_341 w a * w (aux_sym_68 D a 2 3) < aux_sym_1112 w a * aux_sym_5862 D w a)
    (aux_sym_918 : w (aux_sym_68 D a 0 1) < aux_sym_5862 D w a) (aux_sym_3199 : w (aux_sym_68 D a 2 3) < aux_sym_5862 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = aux_sym_341 w a)
    (hxl : w (a l) = aux_sym_1112 w a) : aux_sym_5862 D w a = w (aux_sym_68 D a k l) := by
  have hm1 : 0 < aux_sym_341 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (aux_sym_8036 0)) (le_max_left _ _)
  have aux_sym_3668 : 0 < aux_sym_1112 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (aux_sym_8036 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [aux_eq_zero_lem_934]
    · exact le_rfl
    · rw [eq_of_valuation_lem_253 w a 0 1]
    · simp [aux_eq_zero_lem_934]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [aux_eq_zero_lem_934]
    · exact le_rfl
    · rw [eq_of_valuation_lem_253 w a 2 3]
    · simp [aux_eq_zero_lem_934]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a k l) ∨ w (aux_sym_68 D a i j) < aux_sym_5862 D w a := by
    intro i j hi hj
    have s1 : aux_sym_341 w a * w (aux_sym_68 D a i j) ≤ aux_sym_341 w a * w (aux_sym_68 D a k j) ∨
        aux_sym_341 w a * w (aux_sym_68 D a i j) ≤ aux_sym_1112 w a * w (aux_sym_68 D a 0 1) := by
      have aux_sym_6589 := w.map_sub (a i * aux_sym_68 D a k j) (a j * aux_sym_68 D a k i)
      rw [← aux_decl_650 a i j k, map_mul, map_mul, map_mul, hxk] at aux_sym_6589
      rcases le_max_iff.mp aux_sym_6589 with h | h
      · exact Or.inl (h.trans (mul_le_mul' (le_of_valuation_lem_168 w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (le_of_valuation_lem_397 w a hj) (hp1 k i hk hi)))
    have s2 : aux_sym_1112 w a * w (aux_sym_68 D a k j) ≤ aux_sym_341 w a * w (aux_sym_68 D a 2 3) ∨
        aux_sym_1112 w a * w (aux_sym_68 D a k j) ≤ aux_sym_1112 w a * w (aux_sym_68 D a k l) := by
      have aux_sym_6589 := w.map_sub (a k * aux_sym_68 D a l j) (a j * aux_sym_68 D a l k)
      rw [← aux_decl_650 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at aux_sym_6589
      rcases le_max_iff.mp aux_sym_6589 with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (le_of_valuation_lem_397 w a hj) ?_))
        rw [eq_of_valuation_lem_253 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (aux_sym_68 D a k j) < aux_sym_5862 D w a :=
          (mul_lt_mul_iff_of_pos_left aux_sym_3668).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (aux_sym_68 D a k j) ≤ w (aux_sym_68 D a k l) := le_of_mul_le_mul_left s2 aux_sym_3668
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a k l) ∨ w (aux_sym_68 D a i j) < aux_sym_5862 D w a := by
    intro i j hj hi
    rw [eq_of_valuation_lem_253 w a j i]
    exact hc j i hj hi
  have aux_sym_3246 : ∀ i j : Fin 4, w (aux_sym_68 D a i j) ≤ w (aux_sym_68 D a k l) ∨ w (aux_sym_68 D a i j) < aux_sym_5862 D w a := by
    intro i j
    rcases aux_sym_9493 i with rfl | rfl | rfl | rfl <;> rcases aux_sym_9493 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [aux_eq_zero_lem_934, map_zero]; exact zero_le)
      | exact Or.inr aux_sym_918
      | exact Or.inr (by rw [eq_of_valuation_lem_253 w a 0 1]; exact aux_sym_918)
      | exact Or.inr aux_sym_3199
      | exact Or.inr (by rw [eq_of_valuation_lem_253 w a 2 3]; exact aux_sym_3199)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (aux_sym_68 D a q.1 q.2))
  have hq' : aux_sym_5862 D w a = w (aux_sym_68 D a q.1 q.2) := hq
  refine le_antisymm ?_ (le_of_valuation_lem_239 w a k l)
  rcases aux_sym_3246 q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem eq_of_valuation_lem_189 (w : Valuation F Γ) {a : Fin 4 → F} (hs : aux_sym_9970 D a)
    (A1 : aux_sym_1112 w a * w (aux_sym_68 D a 0 1) < aux_sym_341 w a * aux_sym_5862 D w a)
    (A2 : aux_sym_341 w a * w (aux_sym_68 D a 2 3) < aux_sym_1112 w a * aux_sym_5862 D w a)
    (aux_sym_918 : w (aux_sym_68 D a 0 1) < aux_sym_5862 D w a) (aux_sym_3199 : w (aux_sym_68 D a 2 3) < aux_sym_5862 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = aux_sym_341 w a)
    (hxl : w (a l) = aux_sym_1112 w a) : auxDef_189 D w a = w (aux_sym_8942 D a k l) := by
  rw [aux_eq_lem_2048 w a hs.ne, aux_sym_8942, Valuation.map_div, map_mul, hxk, hxl,
    eq_of_valuation_lem_23 w hs.ne (lt_of_valuation_lem_61 w hs) A1 A2 aux_sym_918 aux_sym_3199 k l hk hl hxk hxl]

def aux_sym_2730 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def aux_sym_5243 (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem eq_zero_of_valuation_lem_32 (w : Valuation F Γ) (a : Fin 4 → F) :
    (aux_sym_2730 w a = 0 ∨ aux_sym_2730 w a = 1) ∧ w (a (aux_sym_2730 w a)) = aux_sym_341 w a := by
  unfold aux_sym_2730 aux_sym_341
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem eq_of_valuation_lem_468 (w : Valuation F Γ) (a : Fin 4 → F) :
    (aux_sym_5243 w a = 2 ∨ aux_sym_5243 w a = 3) ∧ w (a (aux_sym_5243 w a)) = aux_sym_1112 w a := by
  unfold aux_sym_5243 aux_sym_1112
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem aux_ne_zero_lem_725 {a : Fin 4 → F} (hs : aux_sym_9970 D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : aux_sym_8942 D a k l ≠ 0 := by
  have aux_sym_8910 : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.aux_sym_8187 k l aux_sym_8910) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem lt_of_valuation_lem_89 (w : Valuation F Γ) {a : Fin 4 → F} (hs : aux_sym_9970 D a)
    (A1 : aux_sym_1112 w a * w (aux_sym_68 D a 0 1) < aux_sym_341 w a * aux_sym_5862 D w a)
    (A2 : aux_sym_341 w a * w (aux_sym_68 D a 2 3) < aux_sym_1112 w a * aux_sym_5862 D w a)
    (aux_sym_918 : w (aux_sym_68 D a 0 1) < aux_sym_5862 D w a) (aux_sym_3199 : w (aux_sym_68 D a 2 3) < aux_sym_5862 D w a)
    (aux_sym_5270 aux_sym_5336 aux_sym_7933 : Fin 4) (aux_sym_6142 : aux_sym_5270 = 0 ∨ aux_sym_5270 = 1) (aux_sym_6640 : aux_sym_5336 = 0 ∨ aux_sym_5336 = 1) (h_step_17229 : aux_sym_7933 = 2 ∨ aux_sym_7933 = 3)
    (hx0 : w (a aux_sym_5270) = aux_sym_341 w a) (hx1 : w (a aux_sym_5336) = aux_sym_341 w a) (hxl : w (a aux_sym_7933) = aux_sym_1112 w a) :
    w (aux_sym_8942 D a aux_sym_5270 aux_sym_5336) < w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) := by
  have hpos : 0 < w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) := (Valuation.pos_iff w).mpr (aux_ne_zero_lem_725 hs aux_sym_6142 h_step_17229)
  have hm1 : 0 < aux_sym_341 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have aux_sym_3668 : 0 < aux_sym_1112 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) = aux_sym_5862 D w a / (aux_sym_341 w a * aux_sym_1112 w a) := by
    rw [← eq_of_valuation_lem_189 w hs A1 A2 aux_sym_918 aux_sym_3199 aux_sym_5270 aux_sym_7933 aux_sym_6142 h_step_17229 hx0 hxl, aux_eq_lem_2048 w a hs.ne]
  have h_step_7688 : w (aux_sym_68 D a 0 1) / (aux_sym_341 w a * aux_sym_341 w a) < aux_sym_5862 D w a / (aux_sym_341 w a * aux_sym_1112 w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 aux_sym_3668)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (aux_sym_68 D a 0 1) * (aux_sym_341 w a * aux_sym_1112 w a) = aux_sym_341 w a * (aux_sym_1112 w a * w (aux_sym_68 D a 0 1)) := by ac_rfl
      _ < aux_sym_341 w a * (aux_sym_341 w a * aux_sym_5862 D w a) := h
      _ = aux_sym_5862 D w a * (aux_sym_341 w a * aux_sym_341 w a) := by ac_rfl
  rcases aux_sym_6142 with rfl | rfl <;> rcases aux_sym_6640 with rfl | rfl
  · simp only [aux_sym_8942, aux_eq_zero_lem_934, zero_div, map_zero]; exact hpos
  · rw [aux_sym_8942, Valuation.map_div, map_mul, hx0, hx1, hr]; exact h_step_7688
  · rw [aux_sym_8942, Valuation.map_div, map_mul, hx0, hx1, hr, eq_of_valuation_lem_253 w a 0 1]; exact h_step_7688
  · simp only [aux_sym_8942, aux_eq_zero_lem_934, zero_div, map_zero]; exact hpos

theorem aux_lem_24864 (w : Valuation F Γ) {a : Fin 4 → F} (hs : aux_sym_9970 D a)
    (A1 : aux_sym_1112 w a * w (aux_sym_68 D a 0 1) < aux_sym_341 w a * aux_sym_5862 D w a)
    (A2 : aux_sym_341 w a * w (aux_sym_68 D a 2 3) < aux_sym_1112 w a * aux_sym_5862 D w a)
    (aux_sym_918 : w (aux_sym_68 D a 0 1) < aux_sym_5862 D w a) (aux_sym_3199 : w (aux_sym_68 D a 2 3) < aux_sym_5862 D w a)
    (aux_sym_5270 aux_sym_7933 l1 : Fin 4) (aux_sym_6142 : aux_sym_5270 = 0 ∨ aux_sym_5270 = 1) (h_step_17229 : aux_sym_7933 = 2 ∨ aux_sym_7933 = 3) (aux_sym_2961 : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a aux_sym_5270) = aux_sym_341 w a) (hy0 : w (a aux_sym_7933) = aux_sym_1112 w a) (hy1 : w (a l1) = aux_sym_1112 w a) :
    w (aux_sym_8942 D a aux_sym_7933 l1) < w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) := by
  have hpos : 0 < w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) := (Valuation.pos_iff w).mpr (aux_ne_zero_lem_725 hs aux_sym_6142 h_step_17229)
  have hm1 : 0 < aux_sym_341 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have aux_sym_3668 : 0 < aux_sym_1112 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (aux_sym_8942 D a aux_sym_5270 aux_sym_7933) = aux_sym_5862 D w a / (aux_sym_341 w a * aux_sym_1112 w a) := by
    rw [← eq_of_valuation_lem_189 w hs A1 A2 aux_sym_918 aux_sym_3199 aux_sym_5270 aux_sym_7933 aux_sym_6142 h_step_17229 hx0 hy0, aux_eq_lem_2048 w a hs.ne]
  have h_step_7688 : w (aux_sym_68 D a 2 3) / (aux_sym_1112 w a * aux_sym_1112 w a) < aux_sym_5862 D w a / (aux_sym_341 w a * aux_sym_1112 w a) := by
    rw [div_lt_div_iff₀ (mul_pos aux_sym_3668 aux_sym_3668) (mul_pos hm1 aux_sym_3668)]
    have h := mul_lt_mul_of_pos_left A2 aux_sym_3668
    calc w (aux_sym_68 D a 2 3) * (aux_sym_341 w a * aux_sym_1112 w a) = aux_sym_1112 w a * (aux_sym_341 w a * w (aux_sym_68 D a 2 3)) := by ac_rfl
      _ < aux_sym_1112 w a * (aux_sym_1112 w a * aux_sym_5862 D w a) := h
      _ = aux_sym_5862 D w a * (aux_sym_1112 w a * aux_sym_1112 w a) := by ac_rfl
  rcases h_step_17229 with rfl | rfl <;> rcases aux_sym_2961 with rfl | rfl
  · simp only [aux_sym_8942, aux_eq_zero_lem_934, zero_div, map_zero]; exact hpos
  · rw [aux_sym_8942, Valuation.map_div, map_mul, hy0, hy1, hr]; exact h_step_7688
  · rw [aux_sym_8942, Valuation.map_div, map_mul, hy0, hy1, hr, eq_of_valuation_lem_253 w a 2 3]; exact h_step_7688
  · simp only [aux_sym_8942, aux_eq_zero_lem_934, zero_div, map_zero]; exact hpos

end AuxNs1951

namespace AuxNs1951

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_6412 (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.aux_sym_6643 (a (aux_sym_2730 (S.w d) a)) = aux_sym_341 S.aux_sym_6643 a := by
  obtain ⟨hk, hxk⟩ := eq_zero_of_valuation_lem_32 S.aux_sym_6643 a
  obtain ⟨hk', h_step_2877⟩ := eq_zero_of_valuation_lem_32 (S.w d) a
  refine le_antisymm (le_of_valuation_lem_168 S.aux_sym_6643 a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := aux_lt_lem_1220 S hlt d
  rw [h_step_2877] at h
  exact absurd (le_of_valuation_lem_168 (S.w d) a hk) (not_le.mpr h)

theorem aux_eq_lem_16601 (S : aux_sym_348 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.aux_sym_6643 (a (aux_sym_5243 (S.w d) a)) = aux_sym_1112 S.aux_sym_6643 a := by
  obtain ⟨hl, hxl⟩ := eq_of_valuation_lem_468 S.aux_sym_6643 a
  obtain ⟨hl', h_step_3662⟩ := eq_of_valuation_lem_468 (S.w d) a
  refine le_antisymm (le_of_valuation_lem_397 S.aux_sym_6643 a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := aux_lt_lem_1220 S hlt d
  rw [h_step_3662] at h
  exact absurd (le_of_valuation_lem_397 (S.w d) a hl) (not_le.mpr h)

end AuxNs1951

theorem AuxNs1951 : AuxStruct28 auxDef_14044 := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, aux_sym_918, aux_sym_3199⟩ := AuxNs1951.aux_sym_5278 S.aux_sym_6643 S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := AuxNs1951.eq_zero_of_valuation_lem_32 S.aux_sym_6643 a
  obtain ⟨hl, hxl⟩ := AuxNs1951.eq_of_valuation_lem_468 S.aux_sym_6643 a
  have hg0 := AuxNs1951.aux_ne_zero_lem_725 hs hk hl
  have hw0 : auxDef_189 D S.aux_sym_6643 a =
      S.aux_sym_6643 (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a) (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a)) :=
    AuxNs1951.eq_of_valuation_lem_189 S.aux_sym_6643 hs A1 A2 aux_sym_918 aux_sym_3199 _ _ hk hl hxk hxl
  have h_step_2030 : ∀ d, S.w d (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a) (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a)) ≤
      auxDef_189 D (S.w d) a := by
    intro d
    obtain ⟨hk', h_step_2877⟩ := AuxNs1951.eq_zero_of_valuation_lem_32 (S.w d) a
    obtain ⟨hl', h_step_3662⟩ := AuxNs1951.eq_of_valuation_lem_468 (S.w d) a
    have hm1 : 0 < AuxNs1951.aux_sym_341 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have aux_sym_3668 : 0 < AuxNs1951.aux_sym_1112 (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 (S.w d) a) (AuxNs1951.aux_sym_5243 (S.w d) a)) ≤
        auxDef_189 D (S.w d) a := by
      rw [AuxNs1951.aux_eq_lem_2048 _ _ hs.ne, AuxNs1951.aux_sym_8942, Valuation.map_div, map_mul, h_step_2877, h_step_3662]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 aux_sym_3668)).mpr (AuxNs1951.le_of_valuation_lem_239 _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [AuxNs1951.aux_eq_lem_4985 a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact AuxNs1951.aux_lt_lem_1220 S (AuxNs1951.aux_lem_24864 S.aux_sym_6643 hs A1 A2 aux_sym_918 aux_sym_3199 _ _ _ hk' hl' hl
        (AuxNs1951.aux_eq_lem_6412 S a d) (AuxNs1951.aux_eq_lem_16601 S a d) hxl) d
    · exact AuxNs1951.aux_lt_lem_1220 S (AuxNs1951.lt_of_valuation_lem_89 S.aux_sym_6643 hs A1 A2 aux_sym_918 aux_sym_3199 _ _ _ hk' hk hl'
        (AuxNs1951.aux_eq_lem_6412 S a d) hxk (AuxNs1951.aux_eq_lem_16601 S a d)) d
  have aux_sym_1338 : ∀ d, aux_sym_9748 (S.w d (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a)
      (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a))) = 0 := by
    have hnn : ∀ d, 0 ≤ aux_sym_9748 (S.w d (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a)
        (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a))) :=
      fun d => AuxNs1951.aux_le_lem_4161 S hg0 d ((h_step_2030 d).trans ((hmax d).trans hw0.le))
    intro d
    exact AuxNs1951.eq_zero_of_sum_lem _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a) (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a)) =
      S.aux_sym_6643 (AuxNs1951.aux_sym_8942 D a (AuxNs1951.aux_sym_2730 S.aux_sym_6643 a) (AuxNs1951.aux_sym_5243 S.aux_sym_6643 a)) :=
    fun d => AuxNs1951.aux_eq_lem_1735 S hg0 d (aux_sym_1338 d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact h_step_2030 d
  intro aux_sym_3145 h23
  have aux_sym_6527 : AuxNs1951.aux_sym_2730 S.aux_sym_6643 a = 1 := by
    unfold AuxNs1951.aux_sym_2730
    rw [if_pos aux_sym_3145.le]
  have el : AuxNs1951.aux_sym_5243 S.aux_sym_6643 a = 3 := by
    unfold AuxNs1951.aux_sym_5243
    rw [if_pos h23.le]
  rw [aux_sym_6527, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (AuxNs1951.aux_sym_8942 D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have h_step_7763 : S.aux_sym_6643 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.aux_sym_6643 (algebraMap K F c) :=
    fun d => AuxNs1951.aux_eq_lem_1735 S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (AuxNs1951.aux_sym_8942 D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self h_step_7763]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have h_step_23650 : S.aux_sym_6643 (AuxNs1951.aux_sym_8942 D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self h_step_7763]
  have h_step_14888 : S.aux_sym_6643 (algebraMap K F c') = 1 := by
    rw [← h_step_23650]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_step_23650]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (AuxNs1951.aux_sym_8942 D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam AuxNs1951.aux_sym_8942
    rw [AuxNs1951.aux_eq_lem_7272 a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, h_step_14888, mul_one]
  calc S.aux_sym_6643 (algebraMap K F c) * S.aux_sym_6643 (AuxNs1951.aux_sym_8942 D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.aux_sym_6643 (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr h_step_7763)
    _ = S.aux_sym_6643 (algebraMap K F c) := mul_one _

end aux_sym_5167.aux_sym_4461
