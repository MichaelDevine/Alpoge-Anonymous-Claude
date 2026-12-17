import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace aux_sym_6082

theorem eq_of_derivation_lem_772 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold aux_sym_165
  rw [h]
  field_simp
  ring

theorem aux_le_lem_10437 {B A N c a b a' o aux_sym_9003 : Γ} (h : B * o ≤ a' * aux_sym_9003)
    (h1 : a' * a * aux_sym_9003 ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * aux_sym_9003) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * aux_sym_9003 ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem aux_le_lem_5808 {B A N c a b a' b' o aux_sym_9003 aux_sym_6212 : Γ} (h : B * o ≤ max (a' * aux_sym_9003) (b' * aux_sym_6212))
    (h1 : a' * a * aux_sym_9003 ^ 7 * c ≤ N) (h2 : b' * b * aux_sym_6212 ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * aux_sym_9003) (b' * aux_sym_6212) with hm | hm <;> rw [hm] at h
  · exact aux_le_lem_10437 h h1 hb ha'
  · rw [mul_comm a b]
    exact aux_le_lem_10437 h h2 ha hb'

theorem le_of_valuation_derivation_lem_134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : aux_sym_9970 D u) :
    w (u 0 + u 1) ^ 7 * aux_sym_2 D w u ≤ aux_sym_4 w u ^ 7 * aux_sym_6 D w u := by
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, aux_sym_165 D (u i) = l i := ⟨fun i => aux_sym_165 D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, aux_sym_165, mul_div_cancel₀ _ (aux_sym_8036 i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = l i - l j := fun i j => by
    rw [eq_of_derivation_lem_772 D (aux_sym_8036 i) (aux_sym_8036 j), hl, hl]
  set A := aux_sym_4 w u with h_step_53407
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have aux_sym_3145 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
  have h_step_42554 : pp D w u 1 0 ≤ aux_sym_6 D w u := hsym 0 1 ▸ aux_sym_3145
  have h32 : pp D w u 3 2 ≤ aux_sym_6 D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ aux_sym_6 D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have h_step_41736 : ∀ i j, pp D w u i j ≤ aux_sym_6 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * aux_sym_6 D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have h_step_9400 : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ aux_sym_6 D w u → pp D w u j' j ≤ aux_sym_6 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * aux_sym_6 D w u := by
    intro i i' j j' hb h_step_44293 hs hi hj
    have aux_sym_8526 : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination h_step_44293 - l j * hs
    have aux_sym_6589 : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, aux_sym_8526, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact aux_le_lem_5808 aux_sym_6589 hi hj (hle i) (hle j) (hle i') (hle j')
  have h_step_12742 := h_step_9400 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    aux_sym_3145 h23
  have h_step_9971 := h_step_9400 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) h_step_42554 h23
  have h_step_50904 := h_step_9400 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    aux_sym_3145 h32
  have h_step_3269 := h_step_9400 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) h_step_42554 h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * aux_sym_6 D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact h_step_41736 _ _ (hdiag 0)
    · exact h_step_41736 _ _ aux_sym_3145
    · exact h_step_3269
    · exact h_step_9971
    · exact h_step_41736 _ _ h_step_42554
    · exact h_step_41736 _ _ (hdiag 1)
    · exact h_step_50904
    · exact h_step_12742
    · rw [hsym 2 0]; exact h_step_3269
    · rw [hsym 2 1]; exact h_step_50904
    · exact h_step_41736 _ _ (hdiag 2)
    · exact h_step_41736 _ _ h23
    · rw [hsym 3 0]; exact h_step_9971
    · rw [hsym 3 1]; exact h_step_12742
    · exact h_step_41736 _ _ h32
    · exact h_step_41736 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : aux_sym_2 D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem eq_of_derivation_lem_154 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * aux_sym_165 D x := by
  unfold aux_sym_165; field_simp

theorem eq_of_derivation_lem_143 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_137 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]

theorem aux_lt_lem_645 {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (h_step_42946 : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (h_step_23960 : n < E) (hpos : 0 < E * n) (aux_sym_799 : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans h_step_42946
  have hsne : s ≠ 0 := hs0.ne'
  have h_step_22808 : β ≠ 0 := hβ.ne'
  have h_step_2949 : E * n ≠ 0 := hpos.ne'
  have h_step_4308 : E ≠ 0 := left_ne_zero_of_mul h_step_2949
  have aux_sym_1930 : n ≠ 0 := right_ne_zero_of_mul h_step_2949
  have h_step_14704 : L ≠ 0 := by
    rintro rfl
    exact h_step_4308 (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 h_step_14704
  have h_step_10953 : β < 1 := h_step_42946.trans hs1
  have aux_sym_5336 : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at aux_sym_799
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at aux_sym_799
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 h_step_4308)).1 aux_sym_799
  have h_step_39230 : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := aux_sym_5336
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have aux_sym_6438 : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right h_step_39230 (pow_pos hLp 7)
      exact absurd a3 (not_le.2 aux_sym_6438)
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    exact aux_sym_1930 (by rw [hnn]; simp)
  have h_step_16365 : 0 < N := zero_lt_iff.2 aux_sym_6804
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) h_step_16365
  have aux_sym_5555 : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := aux_sym_5336
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have h_step_44770 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have h_step_34718 : β ^ 7 < s := (pow_le_of_le_one zero_le h_step_10953.le (by norm_num)).trans_lt h_step_42946
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' aux_sym_5555 le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left h_step_34718
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos h_step_16365 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have h_step_27164 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := h_step_23960
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 h_step_16365
  have aux_sym_4104 : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right h_step_27164 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := h_step_44770
  have aux_sym_5952 : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have h_step_52984 : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left h_step_52984 (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have h_step_18405 : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right h_step_10953 hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := h_step_44770
  exact ⟨hnn, hLp, h_step_16365, aux_sym_5952, aux_sym_4104, h_step_44770, h_step_18405⟩

theorem eq_of_valuation_lem_180 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ aux_sym_4 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem eq_of_valuation_derivation_lem_99 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [eq_of_valuation_lem_180]; rfl

theorem eq_of_valuation_derivation_lem_250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_99]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [eq_of_valuation_derivation_lem_99]; simp
      _ ≤ aux_sym_2 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem of_derivation_lem_245 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem le_of_valuation_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (aux_sym_989 : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hN : aux_sym_7087 D w u) (h13 : w (u 1) < w (u 3))
    (hz : aux_sym_5278 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) (hpos : 0 < aux_sym_2 D w u * aux_sym_6 D w u)
    (hep : aux_sym_2 D w u ≤ pp D w u 1 3) :
    (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 ≤ aux_sym_344 w u (aux_sym_1012 D δ q u / u 0) := by
  have h0 := aux_sym_8036 0
  have h1 := aux_sym_8036 1
  have h2' := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have h_step_26305 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : aux_sym_4 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (aux_sym_3145.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have aux_sym_2439 : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, aux_sym_3145]
  have aux_sym_5010 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_step_26305]
  have h_step_31063 : w (u 0 / u 1) = 1 := by
    rw [map_div₀, aux_sym_3145, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_step_26305)]; exact h13
  have h_step_45916 : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero aux_sym_989 h3))
  have h_step_42946 : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 h_step_26305)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, eq_of_derivation_lem_143 D (aux_sym_8036 i) (aux_sym_8036 j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : aux_sym_2 D w u = w (u 1 / u 3) * w (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : aux_sym_6 D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) ^ 7)
      (w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) ^ 7) := by
    unfold aux_sym_6; rw [hpp, hpp, aux_sym_2439, aux_sym_5010, div_self h3, map_one, one_mul, one_mul]
  have h_step_19207 : u 2 * aux_sym_165 D (u 2) = -(u 0 * aux_sym_165 D (u 0) + u 1 * aux_sym_165 D (u 1) + u 3 * aux_sym_165 D (u 3)) := by
    rw [← eq_of_derivation_lem_154 D h2', ← eq_of_derivation_lem_154 D h0, ← eq_of_derivation_lem_154 D h1,
      ← eq_of_derivation_lem_154 D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have h_step_55938 : aux_sym_165 D ((u 0 + u 1) / u 3) =
      (u 0 * aux_sym_165 D (u 0) + u 1 * aux_sym_165 D (u 1)) / (u 0 + u 1) - aux_sym_165 D (u 3) := by
    rw [eq_of_derivation_lem_143 D aux_sym_989 h3, ← eq_of_derivation_lem_154 D h0, ← eq_of_derivation_lem_154 D h1, ← map_add]
    rfl
  have h_step_28110 : u 2 / u 3 * (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) =
      -(u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))) - (u 0 + u 1) / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) := by
    field_simp
    linear_combination h_step_19207 - aux_sym_165 D (u 3) * hsum
  have h_step_46571 : (u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (aux_sym_165 D (u 2) - aux_sym_165 D (u 3))) := by
    rw [h_step_55938]
    field_simp
    linear_combination h_step_19207 - aux_sym_165 D (u 3) * hsum
  have hB : w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) ≤ max (w (u 1 / u 3) * w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (aux_sym_165 D (u 1) - aux_sym_165 D (u 3))) := by
    have := congrArg w h_step_28110
    rw [map_mul, aux_sym_5010, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, aux_sym_2439]
    · rw [map_mul]
  have aux_sym_9897 : aux_sym_43 w u = w (u 1 / u 3) := by
    unfold aux_sym_43; rw [hnA, aux_sym_3145, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold aux_sym_5278 at hz
  have aux_sym_799 := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, aux_sym_9897] at aux_sym_799
  rw [show aux_sym_6248 D w δ u ^ 14 = (aux_sym_6248 D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have h_step_26676 : aux_sym_6248 D w δ u = w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold aux_sym_6248
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * aux_sym_8883 D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold aux_sym_8883; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, h_step_31063, aux_sym_5010, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [h_step_26676] at hjs
  obtain ⟨hnn, hLp, h_step_16365, aux_sym_5952, aux_sym_4104, h_step_44770, h_step_18405⟩ :=
    aux_lt_lem_645 hs1 h_step_45916 h_step_42946 hB hE hn hN.1 hpos aux_sym_799 hjs
  have h_step_14704 : aux_sym_165 D (u 1) - aux_sym_165 D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have aux_sym_6804 : aux_sym_165 D (u 0) - aux_sym_165 D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 h_step_16365.ne'
  have hT : (u 0 + u 1) / u 3 * (aux_sym_165 D ((u 0 + u 1) / u 3) - (aux_sym_165 D (u 1) - aux_sym_165 D (u 3))) =
      u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) := by
    rw [h_step_55938]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have h_step_10684 : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1) - aux_sym_165 D (u 3) := by
    rw [hU, eq_of_derivation_lem_137, eq_of_derivation_lem_143 D h1 h3]
  have h_step_8747 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero aux_sym_989 h3
  have h_step_4310 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 h_step_4310
  have h_step_19562 : w ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3)) = w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) := by
    rw [h_step_46571, Valuation.map_neg, map_mul, aux_sym_5010, one_mul]
  have aux_sym_6035 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have h_step_53108 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, aux_sym_6035, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have h_step_45709 : (u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold aux_sym_4775 symbol; rw [map_neg]; field_simp; ring
  have aux_sym_5848 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have h_step_16957 : w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3))) := by
    rw [h_step_45709]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, eq_of_derivation_lem_154 D h_step_8747, h_step_19562,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero aux_sym_5848 ((Valuation.ne_zero_iff w).2 h_step_4310)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) := mul_le_mul' h_step_53108 le_rfl
      _ = w (aux_sym_165 D (u 2) - aux_sym_165 D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) * w (u 1 / u 3) * w (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) with hM
  have aux_sym_7333 : M ≠ 0 := (mul_pos (mul_pos hLp (h_step_45916.trans h_step_42946)) h_step_16365).ne'
  have e1 : w (((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 h_step_16957 with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt aux_sym_5952
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt aux_sym_4104
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3)), h_step_19562]
    refine lt_of_le_of_lt ?_ aux_sym_4104
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have aux_sym_7858 : w (q ((u 0 + u 1) / u 3) * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ h_step_44770
    exact mul_le_mul' (hq.bound _) le_rfl
  have aux_sym_755 : w ((u 0 + u 1) / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) *
      ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, h_step_19562]; exact h_step_18405
  have h_step_41654 : w ((u 0 + u 1) / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) *
      (aux_sym_165 D ((u 0 + u 1) / u 3) - (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      aux_sym_2439, hM, mul_assoc]
  have hnum : aux_sym_1012 D δ q u = ((u 0 + u 1) / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) *
      (aux_sym_165 D ((u 0 + u 1) / u 3) - (aux_sym_165 D (u 1) - aux_sym_165 D (u 3))) +
      ((((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) *
          ((u 0 + u 1) / u 3 * aux_sym_165 D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [aux_sym_1012, aux_sym_198, h_step_10684]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, aux_sym_5010]
  have h_step_16362 : w (aux_sym_1012 D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, h_step_41654]
    rw [h_step_41654]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) aux_sym_7858) aux_sym_755
  have h_step_23393 : w ((aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) * (u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)))) = M := by
    rw [map_mul, map_mul, aux_sym_2439, hM, mul_assoc]
  have h_step_9666 : (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) * (u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))) ≠ 0 :=
    mul_ne_zero h_step_14704 (mul_ne_zero (div_ne_zero h0 h3) aux_sym_6804)
  have hr : w (aux_sym_1012 D δ q u /
      ((aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) * (u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))))) = 1 := by
    rw [map_div₀, h_step_16362, h_step_23393, div_self aux_sym_7333]
  have aux_sym_8526 : (∏ i, u i) ^ 2 * (aux_sym_1012 D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (aux_sym_1012 D δ q u /
          ((aux_sym_165 D (u 1) - aux_sym_165 D (u 3)) * (u 0 / u 3 * (aux_sym_165 D (u 0) - aux_sym_165 D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold aux_sym_344
  rw [aux_sym_8526, map_mul, map_pow w (aux_sym_1012 D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, aux_sym_5010, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, aux_sym_2439]

theorem of_valuation_derivation_lem_10 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h13 : w (u 1) < w (u 3)) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_2653 := hS K F D u hu w δ q h2 hδ hq
  have aux_sym_5944 : aux_sym_5734 D w δ u = aux_sym_5278 D w δ u := h_step_2653.2.2 hnn
  have hpos : 0 < aux_sym_2 D w u * aux_sym_6 D w u := by
    refine zero_lt_iff.2 fun h0 => h_step_2653.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have h_step_26305 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : aux_sym_4 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (aux_sym_3145.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, eq_of_derivation_lem_143 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_step_26305), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ^ 7)
        (w (u j / u 3) * w (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (aux_sym_165 D (u i) - aux_sym_165 D (u j)) ≤
        max (w (aux_sym_165 D (u i) - aux_sym_165 D (u 3))) (w (aux_sym_165 D (u j) - aux_sym_165 D (u 3))) := by
      have := Valuation.map_sub w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) (aux_sym_165 D (u j) - aux_sym_165 D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (aux_sym_165 D (u i) - aux_sym_165 D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (aux_sym_165 D (u j) - aux_sym_165 D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (aux_sym_165 D (u k) - aux_sym_165 D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (aux_sym_165 D (u k) - aux_sym_165 D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (aux_sym_6 D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have h_step_55665 : aux_sym_2 D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : aux_sym_2 D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (aux_sym_6 D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : aux_sym_5278 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 := aux_sym_5944.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have h_step_6321 : aux_sym_2 D w u ≤ pp D w u 1 3 := h_step_55665.trans (max_le le_rfl hc)
    have key := le_of_valuation_derivation_lem_46 D w δ q u h_step_15702 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos h_step_6321
    have aux_sym_8976 := hL (Equiv.refl _) (aux_sym_1012 D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change aux_sym_344 w u (aux_sym_1012 D δ q u / u 0) < aux_sym_5734 D w δ u at aux_sym_8976
    rw [hR] at aux_sym_8976
    exact absurd key (not_le.2 aux_sym_8976)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have aux_sym_7858 : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have aux_sym_10642 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have h_step_38136 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, aux_sym_7858]
    have aux_sym_4750 := of_derivation_lem_245 hu (swap (0 : Fin 4) 1)
    have h_step_46342 : aux_sym_2 D w (u ∘ swap (0 : Fin 4) 1) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_250 D w u _
    have h_step_12194 : aux_sym_6 D w (u ∘ swap (0 : Fin 4) 1) = aux_sym_6 D w u := by
      unfold aux_sym_6
      rw [eq_of_valuation_derivation_lem_99, eq_of_valuation_derivation_lem_99, e0, e1, e2, aux_sym_7858, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (aux_sym_165 D (u 1))]
      congr 1
      ac_rfl
    have h_step_34140 : aux_sym_7087 D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [h_step_46342, h_step_12194]; exact hnn, ?_, ?_⟩
      · rw [aux_sym_10642, hv1, add_comm, aux_sym_3145]; exact hN.2.1
      · rw [aux_sym_10642, hv1, h_step_38136, add_comm]; exact hN.2.2
    have h_step_13628 : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, h_step_38136, aux_sym_3145]; exact h13
    have h_step_54617 := hS K F D (u ∘ swap (0 : Fin 4) 1) aux_sym_4750 w δ q h2 hδ hq
    have aux_sym_6080 : aux_sym_5278 D w δ (u ∘ swap (0 : Fin 4) 1) =
        (aux_sym_2 D w (u ∘ swap (0 : Fin 4) 1) * aux_sym_6 D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← h_step_54617.2.2 h_step_34140.1, h_step_2653.2.1 (swap (0 : Fin 4) 1), hR, h_step_46342, h_step_12194]
    have h_step_52339 : 0 < aux_sym_2 D w (u ∘ swap (0 : Fin 4) 1) * aux_sym_6 D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [h_step_46342, h_step_12194]; exact hpos
    have h_step_36447 : aux_sym_2 D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [h_step_46342, eq_of_valuation_derivation_lem_99, e1, aux_sym_7858]; exact h_step_55665.trans (max_le hc le_rfl)
    have h_step_28025 : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := aux_sym_4750.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := le_of_valuation_derivation_lem_46 D w δ q (u ∘ swap (0 : Fin 4) 1) h_step_15702 aux_sym_4750.ne
      (aux_sym_4750.off 0 1 (by decide)) h_step_28025 hδ hq h_step_34140 h_step_13628 aux_sym_6080 h_step_52339 h_step_36447
    have aux_sym_8976 := hL (swap (0 : Fin 4) 1)
      (aux_sym_1012 D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨h_step_34140, rfl⟩)
    rw [hR, ← h_step_46342, ← h_step_12194] at aux_sym_8976
    exact absurd key (not_le.2 aux_sym_8976)

theorem eq_of_valuation_lem_128 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ aux_sym_4 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem eq_of_valuation_derivation_lem_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [eq_of_valuation_lem_128]
  rfl

theorem eq_of_valuation_derivation_lem_164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ aux_sym_2 D w u
    rw [eq_of_valuation_derivation_lem_11]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ aux_sym_2 D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [eq_of_valuation_derivation_lem_11]; simp
      _ ≤ aux_sym_2 D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem of_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : aux_sym_9970 D u) : aux_sym_9970 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem of_valuation_derivation_lem_37 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (h_step_16608 : aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u) (hL : AuxNs1402 D w δ q u) :
    AuxNs1402 D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [h_step_16608]
  exact hL (σ * τ) E hE


theorem of_valuation_derivation_lem_52 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h31 : w (u 3) < w (u 1)) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 aux_sym_7098
    have hu' := of_derivation_lem_28 σ hu
    have hep := eq_of_valuation_derivation_lem_164 D w u σ
    have hnn' : aux_sym_6 D w (u ∘ σ) = aux_sym_6 D w u := by
      unfold aux_sym_6
      rw [eq_of_valuation_derivation_lem_11, eq_of_valuation_derivation_lem_11, s0, s1, s2, aux_sym_7098]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : aux_sym_7087 D w (u ∘ σ) := by
      unfold aux_sym_7087 at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, aux_sym_7098] using hN.2.1
    have h_step_14754 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, aux_sym_7098] using h31
    have hR' : aux_sym_5734 D w δ (u ∘ σ) = (aux_sym_2 D w (u ∘ σ) * aux_sym_6 D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact of_valuation_derivation_lem_10 hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (of_valuation_derivation_lem_37 σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' h_step_14754 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem eq_of_derivation_lem_646 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : aux_sym_165 D (g / h) = D g / g - D h / h := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_532 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]


theorem le_of_valuation_derivation_lem_350 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * aux_sym_4775 D δ (-x) b - b * aux_sym_4775 D δ x b) ≤ w (D b) := by
  have h_step_15702 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * aux_sym_4775 D δ (-x) b - b * aux_sym_4775 D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold aux_sym_4775 symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 h_step_15702) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem eq_of_derivation_lem_541 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) =
      -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) - u 0 / u 3 * aux_sym_165 D (u 0 / u 1) ∧
    aux_sym_1012 D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * aux_sym_165 D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      aux_sym_165 D (u 1 / u 3) * (u 0 / u 3 * aux_sym_165 D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have h_step_46571 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold aux_sym_165; field_simp
  have hrel : (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) =
      -(u 2 / u 3) * aux_sym_165 D (u 2 / u 3) - u 0 / u 3 * aux_sym_165 D (u 0 / u 1) := by
    rw [eq_of_derivation_lem_646 D h1 h3, eq_of_derivation_lem_646 D h2 h3, eq_of_derivation_lem_646 D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨h_step_46571, hrel, ?_⟩
  have aux_sym_989 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : aux_sym_165 D (-u 1 / u 3) = aux_sym_165 D (u 1 / u 3) := by
    rw [neg_div, eq_of_derivation_lem_532]
  have h_step_55938 : aux_sym_165 D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have h_step_2030 : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * aux_sym_165 D (u 1 / u 3) =
      u 0 / u 3 * aux_sym_165 D (u 0 / u 1) := by
    rw [h_step_46571, hrel]; ring
  unfold aux_sym_1012 aux_sym_198
  simp only []
  rw [hU, h_step_55938, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := aux_sym_165 D (u 1 / u 3)
  rw [← h_step_2030]
  field_simp

theorem eq_of_valuation_derivation_lem_213 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : aux_sym_9970 D u)
    (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q)
    (aux_sym_2965 : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (aux_sym_165 D (u 2 / u 3)) ≤ w (aux_sym_165 D (u 0 / u 1)))
    (hpe : w (aux_sym_165 D (u 0 / u 1)) < w (aux_sym_165 D (u 1 / u 3)))
    (hp0 : 0 < w (aux_sym_165 D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (aux_sym_165 D (u 1 / u 3)) * w (aux_sym_165 D (u 0 / u 1)) ^ 7) :
    w (aux_sym_1012 D δ q u) = w (aux_sym_165 D (u 1 / u 3)) * w (aux_sym_165 D (u 0 / u 1)) := by
  obtain ⟨h_step_46571, hrel, aux_sym_4200⟩ := eq_of_derivation_lem_541 D δ q u hu
  have h3 := hu.ne 3
  have h_step_18529 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, aux_sym_2965 i, div_self h_step_18529]
  set p := w (aux_sym_165 D (u 0 / u 1)) with hp
  set r := w (aux_sym_165 D (u 2 / u 3)) with hr
  set e := w (aux_sym_165 D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with h_step_48490
  have aux_sym_989 : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [h_step_48490, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have h_step_15767 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have h_step_19562 : w (D b) = r := by
    rw [h_step_46571, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have h_step_12771 : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * aux_sym_4775 D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_step_18426 : w (b * aux_sym_4775 D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := le_of_valuation_derivation_lem_350 D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) aux_sym_989
    rw [h_step_19562] at hd
    have hle : w (b * aux_sym_4775 D δ (-u 1 / u 3) b) ≤ max (w (b * aux_sym_4775 D δ (u 1 / u 3) b)) r := by
      have : b * aux_sym_4775 D δ (-u 1 / u 3) b =
          (b * aux_sym_4775 D δ (-(u 1 / u 3)) b - b * aux_sym_4775 D δ (u 1 / u 3) b) + b * aux_sym_4775 D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) h_step_12771
  have aux_sym_1386 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have aux_sym_10464 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, h_step_19562]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le aux_sym_1386) ?_
    rw [pow_two]; exact h_step_12771
  have aux_sym_9278 : w (q b * aux_sym_165 D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have aux_sym_2708 : w (b * aux_sym_165 D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, h_step_19562]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have aux_sym_9572 : w ((b * aux_sym_4775 D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact h_step_18426
  have hL : w (aux_sym_165 D (u 1 / u 3) * (u 0 / u 3 * aux_sym_165 D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * aux_sym_4775 D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * aux_sym_165 D (u 1 / u 3) ^ 2 + b * aux_sym_165 D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt aux_sym_9572 aux_sym_10464)) aux_sym_9278)) aux_sym_2708)
  have hsum := congrArg w aux_sym_4200
  rw [map_mul, map_pow, h_step_15767, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem eq_of_valuation_derivation_lem_249 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (hN : aux_sym_7087 D w u) (aux_sym_2965 : ∀ i, w (u i) = w (u 3)) (hnA : aux_sym_4 w u = w (u 3)) :
    aux_sym_6248 D w δ u = w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have h_step_37854 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  unfold aux_sym_6248
  simp only [hN, ↓reduceIte]
  have hj : aux_sym_8883 D δ u = (u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold aux_sym_8883; field_simp [aux_sym_8036 1, aux_sym_8036 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    aux_sym_2965 0, aux_sym_2965 1, aux_sym_2965 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem eq_of_valuation_lem_308 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (aux_sym_2965 : ∀ i, w (u i) = w (u 3)) :
    aux_sym_344 w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have h_step_37854 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  unfold aux_sym_344
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, aux_sym_2965 0, aux_sym_2965 1, aux_sym_2965 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem le_of_valuation_derivation_lem_259 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : aux_sym_9970 D u)
    (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hN : aux_sym_7087 D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (aux_sym_165 D (u 2 / u 3)) ≤ w (aux_sym_165 D (u 0 / u 1)))
    (aux_sym_5944 : aux_sym_5734 D w δ u = aux_sym_5278 D w δ u) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7)
    (h_step_12408 : aux_sym_5734 D w δ u ≠ 0) :
    aux_sym_5734 D w δ u ≤ aux_sym_344 w u (aux_sym_1012 D δ q u / u 0) := by
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  have h_step_46026 : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_step_46026, Valuation.map_neg]
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have aux_sym_2965 : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact aux_sym_3145.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with h_step_53407
  have h_step_37854 : A ≠ 0 := (Valuation.ne_zero_iff w).2 (aux_sym_8036 3)
  have hnA : aux_sym_4 w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (aux_sym_2965 i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (aux_sym_165 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, aux_sym_2965 i, aux_sym_2965 j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero h_step_37854 h_step_37854), mul_one]
  set p := w (aux_sym_165 D (u 0 / u 1)) with hp
  set r := w (aux_sym_165 D (u 2 / u 3)) with hr
  set e := w (aux_sym_165 D (u 1 / u 3)) with he
  have hl : ∀ i j, aux_sym_165 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => eq_of_derivation_lem_646 D (aux_sym_8036 i) (aux_sym_8036 j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have aux_sym_3246 : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : aux_sym_6 D w u = p ^ 7 := by
    unfold aux_sym_6; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have h_step_30724 : aux_sym_2 D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (aux_sym_3246 _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 h_step_30724
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : aux_sym_2 D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact h_step_30724
  have h_step_20194 : e ^ 7 ≤ aux_sym_2 D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => h_step_12408 ?_
    rw [hR, hnn, h]; simp
  have aux_sym_9897 : aux_sym_43 w u = 1 := by
    unfold aux_sym_43
    rw [hnA, aux_sym_2965 0, aux_sym_2965 1, aux_sym_2965 2, ← h_step_53407]
    simp only [max_self, min_self]
    exact div_self h_step_37854
  set X := w ((u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : aux_sym_6248 D w δ u = X ^ 7 := eq_of_valuation_derivation_lem_249 D w δ u aux_sym_8036 hN aux_sym_2965 hnA
  have h_step_6671 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_6248 D w δ u ^ 8 ≤ aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]; unfold aux_sym_5278; exact le_max_of_le_right (le_max_left _ _)
    rw [aux_sym_9897, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < aux_sym_2 D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) h_step_20194) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc aux_sym_2 D w u ^ 6 * (X ^ 8) ^ 7 = aux_sym_2 D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (aux_sym_2 D w u * p ^ 7) ^ 7 := hz
        _ = aux_sym_2 D w u ^ 6 * (aux_sym_2 D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ aux_sym_2 D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = aux_sym_2 D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have h_step_39608 : ∀ i, w (u i) = w (u 3) := aux_sym_2965
  have h_step_20283 := eq_of_valuation_derivation_lem_213 D w δ q u hu hδ hq h_step_39608 hN.2.2 hrp hpe hp0 h_step_6671
  have h_step_13830 : aux_sym_344 w u (aux_sym_1012 D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [eq_of_valuation_lem_308 w u _ aux_sym_8036 aux_sym_2965, h_step_20283]
  rw [h_step_13830, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem of_derivation_lem_79 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_46 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem eq_of_valuation_derivation_lem_184 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [eq_of_valuation_lem_46]; rfl

theorem eq_of_valuation_derivation_lem_354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  unfold aux_sym_2
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [eq_of_valuation_derivation_lem_184]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_184] using this

theorem of_valuation_derivation_lem_56 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h13 : w (u 1) = w (u 3)) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) :
    False := by
  have h_step_2653 := hS K F D u hu w δ q h2 hδ hq
  have h_step_12408 : aux_sym_5734 D w δ u ≠ 0 := h_step_2653.1
  have aux_sym_5944 : aux_sym_5734 D w δ u = aux_sym_5278 D w δ u := h_step_2653.2.2 hnn
  by_cases hrp : w (aux_sym_165 D (u 2 / u 3)) ≤ w (aux_sym_165 D (u 0 / u 1))
  · have aux_sym_8919 := le_of_valuation_derivation_lem_259 D w δ q u hu hδ hq hN h13 hrp aux_sym_5944 hR h_step_12408
    have aux_sym_8976 := hL (Equiv.refl _) (aux_sym_1012 D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at aux_sym_8976
    exact absurd aux_sym_8919 (not_le.2 aux_sym_8976)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have h_step_41279 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have h_step_36236 : σ 3 = 1 := by decide
    have aux_sym_10642 : (u ∘ σ) 0 = u 2 := by simp [h_step_41279]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have aux_sym_3543 : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have h_step_38136 : (u ∘ σ) 3 = u 1 := by simp [h_step_36236]
    have hvs : aux_sym_9970 D (u ∘ σ) := of_derivation_lem_79 hu σ
    have h_step_54617 := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have h_step_37551 : aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u := h_step_2653.2.1 σ
    have h_step_46342 : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_354 D w u σ
    have h_step_12194 : aux_sym_6 D w (u ∘ σ) = aux_sym_6 D w u := by
      unfold aux_sym_6; rw [eq_of_valuation_derivation_lem_184, eq_of_valuation_derivation_lem_184, h_step_41279, hσ1, hσ2, h_step_36236]
      exact max_comm _ _
    have h_step_46026 : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_46026, Valuation.map_neg]
    have h_step_34140 : aux_sym_7087 D w (u ∘ σ) := by
      refine ⟨by rw [h_step_46342, h_step_12194]; exact hnn, ?_, ?_⟩
      · rw [aux_sym_10642, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [aux_sym_10642, hv1, h_step_38136, hbw]; exact hN.2.1
    have h_step_13628 : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, h_step_38136]; exact h13.symm
    have h_step_39034 : w (aux_sym_165 D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (aux_sym_165 D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [aux_sym_10642, hv1, aux_sym_3543, h_step_38136]; exact (not_le.1 hrp).le
    have aux_sym_8919 := le_of_valuation_derivation_lem_259 D w δ q (u ∘ σ) hvs hδ hq h_step_34140 h_step_13628 h_step_39034
      (h_step_54617.2.2 (by rw [h_step_46342, h_step_12194]; exact hnn)) (by rw [h_step_37551, hR, h_step_46342, h_step_12194]) (h_step_37551 ▸ h_step_12408)
    have aux_sym_8976 := hL σ (aux_sym_1012 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_step_34140, rfl⟩)
    rw [h_step_37551] at aux_sym_8919
    exact absurd aux_sym_8919 (not_le.2 aux_sym_8976)

theorem eq_of_derivation_lem_519 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_518 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [map_neg, neg_div_neg_eq]

theorem eq_of_derivation_lem_707 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    aux_sym_4775 D δ g h = (δ g / g * aux_sym_165 D h - δ h / h * aux_sym_165 D g) / 2 := by
  unfold aux_sym_4775 symbol aux_sym_165
  field_simp

theorem eq_zero_of_valuation_lem_28 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem le_of_valuation_lem_468 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem le_of_valuation_lem_375 {F : Type} [Field F] {w : Valuation F Γ} (h_step_15702 : (2 : F) ≠ 0)
    {e1 e2 aux_sym_9003 aux_sym_6212 : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * aux_sym_9003 + e2 * aux_sym_6212) / 2) ≤ max (w aux_sym_9003) (w aux_sym_6212) := by
  have aux_sym_5848 : 0 < w 2 := (Valuation.pos_iff w).2 h_step_15702
  rw [map_div₀, div_le_iff₀ aux_sym_5848]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem le_of_valuation_derivation_lem_283 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h_step_15702 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y) ≤ max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)) := by
  have e : aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y =
      ((δ (-y) + δ y) / y * aux_sym_165 D x + (-(δ (-x) + δ x) / x) * aux_sym_165 D y) / 2 := by
    rw [eq_of_derivation_lem_707 D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), eq_of_derivation_lem_707 D δ hx hy,
      eq_of_derivation_lem_518, eq_of_derivation_lem_518]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, eq_zero_of_valuation_lem_28 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine le_of_valuation_lem_375 h_step_15702 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem le_of_valuation_derivation_lem_17 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h_step_15702 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (aux_sym_4775 D δ (1 / A) (B / A) + aux_sym_4775 D δ A B) ≤ max (w (aux_sym_165 D (B / A))) (w (aux_sym_165 D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : aux_sym_4775 D δ (1 / A) (B / A) + aux_sym_4775 D δ A B =
      ((A * δ (1 / A) + δ A / A) * aux_sym_165 D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * aux_sym_165 D A) / 2 := by
    rw [eq_of_derivation_lem_707 D δ (one_div_ne_zero hA) hBA, eq_of_derivation_lem_707 D δ hA hB,
      eq_of_derivation_lem_519 D one_ne_zero hA, eq_of_derivation_lem_519 D hB hA]
    have h1 : aux_sym_165 D (1 : F) = 0 := by unfold aux_sym_165; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have h_step_3140 : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine le_of_valuation_lem_375 h_step_15702 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel h_step_3140.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (le_of_valuation_lem_468 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ h_step_3140.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem le_of_valuation_derivation_lem_173 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : AuxStruct248 w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (aux_sym_198 D δ q g h) ≤ max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h))) ^ 2 := by
  set m := max (w (aux_sym_4775 D δ g h)) (max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)))
  have hj : w (aux_sym_4775 D δ g h) ≤ m := le_max_left _ _
  have hg' : w (aux_sym_165 D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (aux_sym_165 D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have aux_sym_1386 : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold aux_sym_198
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (aux_sym_1386 g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (aux_sym_1386 h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem le_of_valuation_derivation_lem_277 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (aux_sym_8036 : ∀ i, v i ≠ 0) (h_step_15702 : (2 : F) ≠ 0)
    (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (a s X : Γ) (ha : 0 < a) (h_step_30231 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (h_step_18496 : (s * (w (v 0) * a * w (aux_sym_165 D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (h_step_35559 : (s * (w (v 1) * a * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (aux_sym_165 D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (aux_sym_165 D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (aux_sym_165 D (v 2 / v 3)) < w (aux_sym_165 D (v 0 / v 1))) :
    X ^ 7 ≤ aux_sym_344 w v (v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (aux_sym_8036 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (aux_sym_8036 1)
  have h_step_38136 : v 3 ≠ 0 := aux_sym_8036 3
  set x0 := w (v 0) with h_step_6835
  set x1 := w (v 1) with h_step_24964
  set aux_sym_10586 := w (aux_sym_165 D (v 1 / v 3)) with h_step_22371
  set h_step_10718 := w (aux_sym_165 D (v 0 / v 1)) with h_step_49985
  set h_step_29062 := w (aux_sym_165 D (v 0 / v 3)) with h_step_28156
  set aux_sym_8124 := w (aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) with h_step_23608
  set aux_sym_763 := x1 * a * aux_sym_10586 ^ 7 / a ^ 2 with h_step_38243
  set h_step_11978 := x0 * x1 * h_step_10718 ^ 7 / a ^ 2 with h_step_26583
  have h_step_5230 : 0 < aux_sym_763 * h_step_11978 := lt_of_lt_of_le hX hP
  have h_step_29840 : 0 < aux_sym_10586 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul h_step_5230.ne') ?_
    rw [h_step_38243, h]; simp
  have h_step_44863 : 0 < h_step_10718 := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul h_step_5230.ne') ?_
    rw [h_step_26583, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (aux_sym_10586 * h_step_10718 / a) ^ 7 = aux_sym_763 * h_step_11978 := by
    rw [hcd, h_step_38243, h_step_26583]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < aux_sym_10586 * h_step_10718 / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have h_step_38481 : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have h_step_52984 : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set aux_sym_6281 := aux_sym_165 D (v 1 / v 3) * aux_sym_165 D (v 0 / v 1) / v 2 with h_step_42781
  have hmn : w aux_sym_6281 = aux_sym_10586 * h_step_10718 / a := by
    rw [h_step_42781, map_div₀, map_mul, h_step_30231]
  have hE : v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2 =
      aux_sym_6281 + (aux_sym_165 D (v 1 / v 3) * aux_sym_165 D (v 2 / v 3) / v 2 +
        v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [h_step_42781]; unfold aux_sym_9676; ring
  have hr1 : w (aux_sym_165 D (v 1 / v 3) * aux_sym_165 D (v 2 / v 3) / v 2) < w aux_sym_6281 := by
    rw [hmn, map_div₀, map_mul, h_step_30231]
    set h_step_23632 := w (aux_sym_165 D (v 2 / v 3))
    show aux_sym_10586 * h_step_23632 / a < aux_sym_10586 * h_step_10718 / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 h_step_29840) (inv_pos.2 ha)
  have h_step_28323 : aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) = aux_sym_198 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold aux_sym_260
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (aux_sym_4775 D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max aux_sym_8124 (max aux_sym_10586 h_step_29062) := by
    have e := le_of_valuation_derivation_lem_283 D hδ h_step_15702 (div_ne_zero (aux_sym_8036 1) h_step_38136) (div_ne_zero (aux_sym_8036 0) h_step_38136)
    rw [show aux_sym_4775 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (aux_sym_4775 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3)) + aux_sym_4775 D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have h_step_28942 : w (aux_sym_260 D δ q (v ∘ Equiv.swap 0 2)) ≤ max aux_sym_8124 (max aux_sym_10586 h_step_29062) ^ 2 := by
    rw [h_step_28323]
    refine le_trans (le_of_valuation_derivation_lem_173 D hq (neg_ne_zero.2 (div_ne_zero (aux_sym_8036 1) h_step_38136))
      (neg_ne_zero.2 (div_ne_zero (aux_sym_8036 0) h_step_38136))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [eq_of_derivation_lem_518, eq_of_derivation_lem_518]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have h_step_12338 : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w aux_sym_6281 := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max aux_sym_8124 (max aux_sym_10586 h_step_29062) ^ 2 / a ^ 2 < w aux_sym_6281 := by
    rcases max_choice aux_sym_8124 (max aux_sym_10586 h_step_29062) with hm | hm <;> rw [hm]
    · refine h_step_12338 _ (lt_of_le_of_lt ?_ h_step_52984)
      have e : c * (x0 * aux_sym_8124 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * aux_sym_8124 ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice aux_sym_10586 h_step_29062 with hm' | hm' <;> rw [hm'] <;>
        refine h_step_12338 _ (lt_of_le_of_lt ?_ h_step_52984)
      · have e : c * (x0 * aux_sym_10586 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * aux_sym_763) ^ 2 := by
          rw [hcd, h_step_38243]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_step_35559)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * h_step_29062 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * h_step_29062 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_step_18496)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' h_step_38481 le_rfl) 2
  have aux_sym_4352 : w (v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w aux_sym_6281 := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, h_step_30231, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl h_step_28942
  have hw : w (v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) =
      w aux_sym_6281 := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 aux_sym_4352)
  unfold aux_sym_344
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    h_step_30231, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem aux_le_lem_6436 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem eq_of_valuation_lem_195 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : aux_sym_4 w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem eq_of_derivation_lem_807 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  rw [mul_comm h g]
  ring

theorem eq_zero_of_valuation_derivation_lem_16 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp aux_sym_165
  rw [div_self hi]
  simp

theorem eq_of_valuation_derivation_lem_152 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : aux_sym_165 D (u j / u i) = -aux_sym_165 D (u i / u j) := by
    rw [eq_of_derivation_lem_519 D hj hi, eq_of_derivation_lem_519 D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem le_of_valuation_derivation_lem_98 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (a : Γ) (hA : aux_sym_4 w u = a)
    (h_step_30231 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : aux_sym_165 D (u k / u 2) = aux_sym_165 D (u k / u 3) - aux_sym_165 D (u 2 / u 3) := by
    rw [eq_of_derivation_lem_519 D (aux_sym_8036 k) (aux_sym_8036 2), eq_of_derivation_lem_519 D (aux_sym_8036 k) (aux_sym_8036 3),
      eq_of_derivation_lem_519 D (aux_sym_8036 2) (aux_sym_8036 3)]; ring
  have hb : w (aux_sym_165 D (u k / u 2)) ≤ max (w (aux_sym_165 D (u k / u 3))) (w (aux_sym_165 D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, h_step_30231, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem eq_of_derivation_lem_692 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (aux_sym_8036 : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * aux_sym_165 D (u 2 / u 3) = -((u 0 + u 1) * aux_sym_165 D (u 1 / u 3)) - u 0 * aux_sym_165 D (u 0 / u 1) ∧
    u 2 * aux_sym_165 D (u 2 / u 3) = -((u 0 + u 1) * aux_sym_165 D (u 0 / u 3)) + u 1 * aux_sym_165 D (u 0 / u 1) := by
  have hl : ∀ i, u i * aux_sym_165 D (u i) = D (u i) := fun i => by unfold aux_sym_165; field_simp [aux_sym_8036 i]
  have hD : u 0 * aux_sym_165 D (u 0) + u 1 * aux_sym_165 D (u 1) + u 2 * aux_sym_165 D (u 2) + u 3 * aux_sym_165 D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [eq_of_derivation_lem_519 D (aux_sym_8036 2) (aux_sym_8036 3), eq_of_derivation_lem_519 D (aux_sym_8036 1) (aux_sym_8036 3),
    eq_of_derivation_lem_519 D (aux_sym_8036 0) (aux_sym_8036 1), eq_of_derivation_lem_519 D (aux_sym_8036 0) (aux_sym_8036 3)]
  constructor <;> linear_combination hD - aux_sym_165 D (u 3) * hsum

theorem aux_le_lem_2496 {a s E N aux_sym_3078 h_step_53994 aux_sym_6817 xj h_step_6828 h_step_10718 h_step_23632 : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : aux_sym_6817 = s * a) (hxj : xj ≤ aux_sym_6817)
    (h : a * h_step_23632 ≤ max (aux_sym_6817 * h_step_6828) (xj * h_step_10718)) (hpi : aux_sym_6817 * a * h_step_6828 ^ 7 / a ^ 2 ≤ E)
    (h_step_16741 : aux_sym_3078 = aux_sym_6817 * xj * h_step_10718 ^ 7 / a ^ 2) (h_step_13305 : h_step_53994 = h_step_23632 ^ 7) (hN : N = max aux_sym_3078 h_step_53994)
    (hsN : s ^ 2 * E ≤ N) : h_step_53994 ≤ aux_sym_3078 := by
  have h_step_35420 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have h_step_16365 : N = h_step_53994 := by rw [hN]; exact max_eq_right hc.le
    have e : (aux_sym_6817 * h_step_6828) ^ 7 = a ^ 7 * (s ^ 6 * (aux_sym_6817 * a * h_step_6828 ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * h_step_53994 ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [h_step_13305, ← mul_pow]
      calc (a * h_step_23632) ^ 7 ≤ (aux_sym_6817 * h_step_6828) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (aux_sym_6817 * a * h_step_6828 ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have h_step_21241 := (mul_le_mul_iff_of_pos_left h_step_35420).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq h_step_16365)).trans h_step_21241) (not_le.2 hlt)
  · have hia : aux_sym_6817 ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * h_step_53994 ≤ a ^ 7 * aux_sym_3078 := by
      rw [h_step_13305, ← mul_pow]
      calc (a * h_step_23632) ^ 7 ≤ (xj * h_step_10718) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * h_step_10718 ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (aux_sym_6817 * (xj * h_step_10718 ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * aux_sym_3078 := by rw [h_step_16741]; field_simp
    exact (mul_le_mul_iff_of_pos_left h_step_35420).1 h7

theorem lt_of_valuation_lem_59 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (h_step_29088 : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (aux_sym_3145 : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have h_step_42554 : w (u 1 + u 0) = M := by rw [add_comm]; exact aux_sym_3145
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨h_step_32407, h_step_41701⟩ := m 0 2 (lt_of_le_of_lt h0 h_step_29088) h2
  obtain ⟨h_step_12017, h_step_38790⟩ := m 0 3 (lt_of_le_of_lt h0 h_step_29088) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 h_step_29088) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 h_step_29088) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem of_valuation_derivation_lem_31 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) (hV : max (w (u 0)) (w (u 1)) < aux_sym_4 w u)
    (hbe : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u) (aux_sym_9897 : aux_sym_43 w u < 1) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have aux_sym_8036 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (aux_sym_8036 i)
  obtain ⟨a, aux_sym_5150⟩ : ∃ a, aux_sym_4 w u = a := ⟨_, rfl⟩
  rw [aux_sym_5150] at hV hbe
  have h_step_47634 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have h_step_31543 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    aux_sym_5150 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have h_step_48799 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_step_13929 : w (u 2 + u 3) < a := h_step_48799 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans aux_sym_5150
  have h_step_8279 : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases h_step_8279 k with rfl | rfl | rfl | rfl
    · exact absurd hk' h_step_47634.ne
    · exact absurd hk' h_step_31543.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨h_step_30231, h3a⟩ := h23
  have ha : 0 < a := h_step_30231 ▸ hpos 2
  have hsa : aux_sym_43 w u * a = max (w (u 0)) (w (u 1)) := by
    unfold aux_sym_43
    rw [aux_sym_5150, div_mul_cancel₀ _ ha.ne', h_step_30231, h3a, max_self]
    exact min_eq_left hV.le
  set s := aux_sym_43 w u with aux_sym_4289
  have h_step_27699 : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have h_step_33374 : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have h_step_29088 : s * a < a := mul_lt_of_lt_one_left ha aux_sym_9897
  have h_step_2653 := hS K F D u hu w δ q h2 hδ hq
  have aux_sym_5944 : aux_sym_5734 D w δ u = aux_sym_5278 D w δ u := h_step_2653.2.2 hnn
  set E := aux_sym_2 D w u with h_step_24047
  set N := aux_sym_6 D w u with h_step_3918
  set X := E * N with h_step_37235
  have h_step_24650 : 0 < X := zero_lt_iff.2 fun h => h_step_2653.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have aux_sym_799 : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]; unfold aux_sym_5278; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, aux_sym_5150]
      field_simp
    rw [e, hR] at h1
    exact aux_le_lem_6436 h1
  have hjs : aux_sym_6248 D w δ u ^ 2 ≤ X := by
    have h1 : aux_sym_6248 D w δ u ^ 14 ≤ aux_sym_5734 D w δ u := by
      rw [aux_sym_5944]; unfold aux_sym_5278; exact le_max_of_le_right (le_max_right _ _)
    rw [show aux_sym_6248 D w δ u ^ 14 = (aux_sym_6248 D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact aux_le_lem_6436 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (aux_sym_165 D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, aux_sym_5150]
  have h_step_7788 : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_step_16201 : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set aux_sym_9861 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have aux_sym_5877 : pp D w u 0 1 ≤ aux_sym_9861 := le_max_of_le_left (le_max_left _ _)
    have h_step_49662 : pp D w u 2 3 ≤ aux_sym_9861 := le_max_of_le_left (le_max_right _ _)
    have h_step_38937 : pp D w u 0 3 ≤ aux_sym_9861 := le_max_of_le_right (le_max_left _ _)
    have h_step_41408 : pp D w u 1 3 ≤ aux_sym_9861 := le_max_of_le_right (le_max_right _ _)
    have h_step_29969 : pp D w u 0 2 ≤ aux_sym_9861 :=
      (le_of_valuation_derivation_lem_98 D w u aux_sym_8036 a aux_sym_5150 h_step_30231 h3a 0 (hle 0)).trans (max_le h_step_38937 h_step_49662)
    have h_step_49911 : pp D w u 1 2 ≤ aux_sym_9861 :=
      (le_of_valuation_derivation_lem_98 D w u aux_sym_8036 a aux_sym_5150 h_step_30231 h3a 1 (hle 1)).trans (max_le h_step_41408 h_step_49662)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      eq_of_valuation_derivation_lem_152 D w u i j (aux_sym_8036 i) (aux_sym_8036 j)
    have aux_sym_6294 : ∀ i, pp D w u i i ≤ aux_sym_9861 := fun i =>
      (eq_zero_of_valuation_derivation_lem_16 D w u i (aux_sym_8036 i)).le.trans zero_le
    have h_step_6700 : E ≤ aux_sym_9861 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ aux_sym_9861
      rcases h_step_8279 i with rfl | rfl | rfl | rfl <;> rcases h_step_8279 j with rfl | rfl | rfl | rfl <;>
        first
          | exact aux_sym_6294 _
          | exact aux_sym_5877
          | exact h_step_49662
          | exact h_step_38937
          | exact h_step_41408
          | exact h_step_29969
          | exact h_step_49911
          | exact (hsy _ _).trans_le aux_sym_5877
          | exact (hsy _ _).trans_le h_step_49662
          | exact (hsy _ _).trans_le h_step_38937
          | exact (hsy _ _).trans_le h_step_41408
          | exact (hsy _ _).trans_le h_step_29969
          | exact (hsy _ _).trans_le h_step_49911
    exact (le_max_iff.1 h_step_6700).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact aux_sym_799
  have aux_sym_8526 := eq_of_derivation_lem_692 D u aux_sym_8036 hsum
  have h_step_48798 : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have h_step_13305 : pp D w u 2 3 = w (aux_sym_165 D (u 2 / u 3)) ^ 7 := by
      rw [hpp, h_step_30231, h3a]; field_simp
    have h_step_45294 : w (u 2 * aux_sym_165 D (u 2 / u 3)) = a * w (aux_sym_165 D (u 2 / u 3)) := by rw [map_mul, h_step_30231]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine aux_le_lem_2496 ha hs0 aux_sym_9897 hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (h_step_7788 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) h_step_13305 rfl hsN
      rw [← h_step_45294, aux_sym_8526.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine aux_le_lem_2496 ha hs0 aux_sym_9897 hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (h_step_7788 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) h_step_13305 rfl hsN
      rw [← h_step_45294, aux_sym_8526.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have h_step_42200 : N = pp D w u 0 1 := max_eq_left h_step_48798
  have h_step_37663 : 0 < pp D w u 0 1 := by
    rw [← h_step_42200]; exact zero_lt_iff.2 fun h => h_step_24650.ne' (by rw [h_step_37235, h, mul_zero])
  have h_step_41823 : w (aux_sym_165 D (u 2 / u 3)) < w (aux_sym_165 D (u 0 / u 1)) := by
    have h_step_13305 : pp D w u 2 3 = w (aux_sym_165 D (u 2 / u 3)) ^ 7 := by rw [hpp, h_step_30231, h3a]; field_simp
    have h_step_44863 : 0 < w (aux_sym_165 D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => h_step_37663.ne' (by rw [hpp, h]; simp)
    have h_step_42671 : pp D w u 0 1 ≤ s ^ 2 * w (aux_sym_165 D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (aux_sym_165 D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 h_step_27699) ((div_le_iff₀ ha).2 h_step_33374)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← h_step_13305]
    exact lt_of_le_of_lt (h_step_48798.trans h_step_42671)
      (mul_lt_of_lt_one_left (pow_pos h_step_44863 7) (pow_lt_one₀ zero_le aux_sym_9897 (by norm_num)))
  have aux_sym_5952 := le_of_valuation_derivation_lem_17 D hδ h_step_15702 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)) (div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3))
  rw [one_div_div, div_div_div_cancel_right₀ (aux_sym_8036 3)] at aux_sym_5952
  have h_step_14430 : w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 1 / u 3)))) := by
    rw [show aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3) = (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1) +
      aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) - aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right aux_sym_5952) (le_max_left _ _))
  have h_step_26676 : aux_sym_6248 D w δ u = w (u 0) * w (u 1) * w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold aux_sym_6248
    rw [if_neg hN, if_neg (by rw [aux_sym_5150]; exact h_step_47634.ne)]
    unfold aux_sym_7353 aux_sym_648
    have hnA : aux_sym_4 w ![u 2, u 3, u 0, u 1] = a := eq_of_valuation_lem_195 w _ a
      (fun i => by rcases h_step_8279 i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [h_step_30231])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, h_step_30231, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (aux_sym_4775 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (aux_sym_4775 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 1 / u 3)))) with hm | hm <;> rw [hm] at h_step_14430
    · exact (pow_le_pow_left₀ zero_le ((mono _ h_step_14430).trans_eq h_step_26676.symm) 2).trans hjs
    · rcases max_choice (w (aux_sym_165 D (u 0 / u 1))) (w (aux_sym_165 D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at h_step_14430
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_step_14430).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← h_step_42200, pow_two, h_step_37235]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_step_14430).trans ?_) 2).trans aux_sym_799
        have e : w (u 0) * w (u 1) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 h_step_27699) (h_step_7788 1 3)
  have h_step_46834 : pp D w u 0 3 = w (u 0) * a * w (aux_sym_165 D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_step_51960 : pp D w u 1 3 = w (u 1) * a * w (aux_sym_165 D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_step_18496 : (s * (w (u 0) * a * w (aux_sym_165 D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_step_46834]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_step_7788 0 3)) 2).trans aux_sym_799
  have h_step_35559 : (s * (w (u 1) * a * w (aux_sym_165 D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_step_51960]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_step_7788 1 3)) 2).trans aux_sym_799
  have h_step_10895 : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ σ)) := by
    intro σ i aux_sym_3331
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact lt_of_valuation_lem_59 w u (s * a) a h_step_27699 h_step_33374 h_step_29088 h_step_30231 h3a hbe (h_step_48799.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨aux_sym_3331.2.1, aux_sym_3331.2.2⟩
  rcases le_max_iff.1 h_step_16201 with aux_sym_3652 | aux_sym_3652
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with h_step_35170
    have aux_sym_10642 : v 0 = u 1 := by simp [h_step_35170]
    have hv1 : v 1 = u 0 := by simp [h_step_35170]
    have aux_sym_3543 : v 2 = u 2 := by simp [h_step_35170, Equiv.swap_apply_of_ne_of_ne]
    have h_step_38136 : v 3 = u 3 := by simp [h_step_35170, Equiv.swap_apply_of_ne_of_ne]
    have h_step_19641 : w (aux_sym_165 D (u 1 / u 0)) = w (aux_sym_165 D (u 0 / u 1)) := by
      rw [eq_of_derivation_lem_519 D (aux_sym_8036 1) (aux_sym_8036 0), eq_of_derivation_lem_519 D (aux_sym_8036 0) (aux_sym_8036 1),
        ← Valuation.map_neg, neg_sub]
    have h_step_22719 : X ≤ (w (u 0) * a * w (aux_sym_165 D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (aux_sym_165 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_step_46834, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← h_step_42200, h_step_37235]
      exact mul_le_mul' aux_sym_3652 le_rfl
    have h_step_13830 := le_of_valuation_derivation_lem_277 D w δ q v (fun i => aux_sym_8036 _) h_step_15702 hδ hq a s X ha
      (by rw [aux_sym_3543]; exact h_step_30231) (by rw [h_step_38136]; exact h3a) (by rw [aux_sym_10642]; exact h_step_33374)
      (by rw [hv1]; exact h_step_27699) aux_sym_9897 h_step_24650
      (by rw [aux_sym_10642, hv1, h_step_38136, eq_of_derivation_lem_807 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [aux_sym_10642, h_step_38136]; exact h_step_35559) (by rw [hv1, h_step_38136]; exact h_step_18496)
      (by rw [aux_sym_10642, hv1, h_step_38136, h_step_19641]; exact h_step_22719) (by rw [aux_sym_10642, hv1, aux_sym_3543, h_step_38136, h_step_19641]; exact h_step_41823)
    have hnA : aux_sym_4 w v = a := eq_of_valuation_lem_195 w v a (fun i => hle _) 2 (by rw [aux_sym_3543]; exact h_step_30231)
    have hIs : auxDef_4460 D w δ q v (v 0 * aux_sym_260 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        aux_sym_165 D (v 1 / v 3) * aux_sym_9676 D v / v 2) :=
      Or.inr ⟨fun i => h_step_10895 _ i, Or.inr ⟨by rw [hnA, aux_sym_10642]; exact h_step_31543, by rw [hnA, aux_sym_3543]; exact h_step_30231,
        by rw [hnA, h_step_38136]; exact h3a, rfl⟩⟩
    have aux_sym_8976 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at aux_sym_8976
    exact absurd (lt_of_le_of_lt h_step_13830 aux_sym_8976) (lt_irrefl _)
  ·
    have h_step_32599 : X ≤ (w (u 1) * a * w (aux_sym_165 D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (aux_sym_165 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_step_51960, ← hpp 0 1, ← h_step_42200, h_step_37235]
      exact mul_le_mul' aux_sym_3652 le_rfl
    have h_step_13830 := le_of_valuation_derivation_lem_277 D w δ q u aux_sym_8036 h_step_15702 hδ hq a s X ha h_step_30231 h3a h_step_27699 h_step_33374 aux_sym_9897 h_step_24650 hK h_step_18496
      h_step_35559 h_step_32599 h_step_41823
    have hIs : auxDef_4460 D w δ q u (u 0 * aux_sym_260 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        aux_sym_165 D (u 1 / u 3) * aux_sym_9676 D u / u 2) :=
      Or.inr ⟨fun i => h_step_10895 1 i, Or.inr ⟨by rw [aux_sym_5150]; exact h_step_47634, by rw [aux_sym_5150]; exact h_step_30231,
        by rw [aux_sym_5150]; exact h3a, rfl⟩⟩
    have aux_sym_8976 : aux_sym_344 w u _ < aux_sym_5734 D w δ u := hL 1 _ hIs
    rw [hR] at aux_sym_8976
    exact absurd (lt_of_le_of_lt h_step_13830 aux_sym_8976) (lt_irrefl _)

theorem le_of_valuation_lem_129 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : aux_sym_4 w (u ∘ τ) ≤ aux_sym_4 w u := by
  unfold aux_sym_4
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem eq_of_valuation_lem_406 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : aux_sym_4 w (u ∘ τ) = aux_sym_4 w u := by
  refine le_antisymm (le_of_valuation_lem_129 w u τ) ?_
  have h := le_of_valuation_lem_129 w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem eq_of_valuation_derivation_lem_57 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [eq_of_valuation_lem_406 w u τ]
  rfl

theorem le_of_valuation_derivation_lem_49 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ τ) ≤ aux_sym_2 D w u := by
  unfold aux_sym_2
  refine Finset.sup_le fun c _ => ?_
  rw [eq_of_valuation_derivation_lem_57 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem eq_of_valuation_derivation_lem_208 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : aux_sym_2 D w (u ∘ τ) = aux_sym_2 D w u := by
  refine le_antisymm (le_of_valuation_derivation_lem_49 D w u τ) ?_
  have h := le_of_valuation_derivation_lem_49 D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem of_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : aux_sym_9970 D u) : aux_sym_9970 D (u ∘ τ) := by
  obtain ⟨heq, aux_sym_8036, hoff, h_step_27897⟩ := hu
  refine ⟨?_, fun i => aux_sym_8036 _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := h_step_27897
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem of_valuation_derivation_lem_39 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : aux_sym_5734 D w δ (u ∘ τ) = aux_sym_5734 D w δ u) (hL : AuxNs1402 D w δ q u) : AuxNs1402 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem of_valuation_derivation_lem_62 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) (hV : max (w (u 2)) (w (u 3)) < aux_sym_4 w u)
    (hbe : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u) (aux_sym_9897 : aux_sym_43 w u < 1) (hR : aux_sym_5734 D w δ u = (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, aux_sym_7858⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have aux_sym_10146 : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, aux_sym_7858]
  have hu' := of_derivation_lem_77 D u τ hu
  have h_step_10213 : aux_sym_5734 D w δ (u ∘ τ) = aux_sym_5734 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := eq_of_valuation_lem_406 w u τ
  have hep := eq_of_valuation_derivation_lem_208 D w u τ
  have hnn' : aux_sym_6 D w (u ∘ τ) = aux_sym_6 D w u := by
    unfold aux_sym_6
    rw [eq_of_valuation_derivation_lem_57, eq_of_valuation_derivation_lem_57, e0, e1, e2, aux_sym_7858, max_comm]
  have h_step_31198 : aux_sym_43 w (u ∘ τ) = aux_sym_43 w u := by
    unfold aux_sym_43
    rw [hnA, c0, c1, c2, aux_sym_10146, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine of_valuation_derivation_lem_31 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (of_valuation_derivation_lem_39 D w δ q u τ h_step_10213 hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, h_step_31198, hnA, ← hb]; exact hbe) (by rw [h_step_31198]; exact aux_sym_9897)
    (by rw [h_step_10213, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold aux_sym_7087 at hN' ⊢
  rw [c0, c1, aux_sym_10146, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem eq_of_derivation_lem_335 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = D x / x - D y / y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem le_of_valuation_derivation_lem_165 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (aux_sym_4775 D δ (-1 / V) (c * (-1 / V)) + aux_sym_4775 D δ V c) ≤ max (w (aux_sym_165 D V)) (w (aux_sym_165 D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have h_step_36136 : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have aux_sym_6653 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have aux_sym_1538 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have h_step_18728 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, aux_sym_6653, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) aux_sym_1538
  have key : 2 * (aux_sym_4775 D δ (-1 / V) (c * (-1 / V)) + aux_sym_4775 D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [aux_sym_4775, symbol, Derivation.leibniz, smul_eq_mul, h_step_36136]
    field_simp
    ring
  have h_step_34755 : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, h_step_34755, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le h_step_18728 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have h_step_54317 : w (D (-1 / V) / (-1 / V)) = w (aux_sym_165 D V) := by
    rw [h_step_36136, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have h_step_7688 : w 2 * w (aux_sym_4775 D δ (-1 / V) (c * (-1 / V)) + aux_sym_4775 D δ V c) ≤
      w 2 * max (w (aux_sym_165 D V)) (w (aux_sym_165 D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, h_step_54317]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd h_step_7688 (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem of_derivation_lem_52 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (aux_sym_8036 : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * aux_sym_198 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * aux_sym_165 D (-u 3 / u 1) * (aux_sym_165 D ((u 2 + u 3) / u 1) - aux_sym_165 D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * aux_sym_4775 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            aux_sym_165 D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * aux_sym_165 D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * aux_sym_165 D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * aux_sym_165 D (u 1 / u 3) * aux_sym_165 D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have aux_sym_1930 := aux_sym_8036 0
  have hn1 := aux_sym_8036 1
  have hn2 := aux_sym_8036 2
  have hn3 := aux_sym_8036 3
  have h_step_32624 : u 1 + u 2 + u 3 ≠ 0 := fun h => aux_sym_1930 (by rw [h0, h, neg_zero])
  unfold aux_sym_198
  simp only [aux_sym_165, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem aux_lt_lem_36 (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem aux_lem_12451 (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (h_step_16401 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have aux_sym_7004 : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_step_16401.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' aux_sym_7004 le_rfl
  exact lt_irrefl _ this

theorem aux_lem_30063 (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (h_step_16401 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have aux_sym_7004 : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_step_16401.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' aux_sym_7004 le_rfl
  exact lt_irrefl _ this

theorem aux_lt_lem_840 (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem aux_lt_lem_167 (a c G X aux_sym_9461 e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (h_step_16401 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * aux_sym_9461 / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * aux_sym_9461 ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * aux_sym_9461 / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * aux_sym_9461 ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * aux_sym_9461 ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra aux_sym_5952
  push Not at aux_sym_5952
  have aux_sym_7858 : (G * aux_sym_9461 ^ 2) ^ 4 = G ^ 3 * (G * aux_sym_9461 ^ 8) := by field_simp
  have aux_sym_755 : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := aux_sym_755.symm
      _ ≤ (G * aux_sym_9461 ^ 2) ^ 4 := pow_le_pow_left₀ zero_le aux_sym_5952 4
      _ = G ^ 3 * (G * aux_sym_9461 ^ 8) := aux_sym_7858
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_step_16401 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem aux_lt_lem_417 (a G X Y aux_sym_6704 : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (h_step_16401 : G < a)
    (h_step_46113 : Y * a < G * X) (aux_sym_5952 : G * aux_sym_6704 ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * aux_sym_6704 ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have aux_sym_8077 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * aux_sym_6704 ^ 2 = G / a ^ 2 * (G * aux_sym_6704 ^ 2) := by field_simp
    rw [e1, aux_sym_8077]
    exact mul_lt_mul_of_pos_left aux_sym_5952 hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le h_step_46113 (by rw [mul_comm X]; exact mul_le_mul' h_step_16401.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left h_step_46113 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, aux_sym_8077]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_step_16401 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h_step_46113 (div_pos hX ha)

theorem aux_lem_14365 (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem of_valuation_derivation_lem_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : AuxNs1402 D w δ q u)
    (hR : aux_sym_5734 D w δ u = ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7)
    (hnA : aux_sym_4 w u = w (u 3)) (aux_sym_9897 : aux_sym_43 w u = w (u 1) / w (u 3))
    (h_step_25101 : aux_sym_2 D w u = w (u 1) / w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7)
    (h_step_34683 : pp D w u 1 3 = w (u 1) / w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u) (h_step_38850 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (aux_sym_5848 : w (u 2) = w (u 3)) (h_step_48799 : w (u 2 + u 3) = w (u 0 + u 1))
    (h_step_16401 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * aux_sym_198 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * aux_sym_165 D (-u 3 / u 1) * (aux_sym_165 D ((u 2 + u 3) / u 1) - aux_sym_165 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (aux_sym_165 D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (aux_sym_165 D (u 1 / u 3)) with h_step_47152
  have h_step_33421 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ aux_sym_2 D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have aux_sym_4074 : σ 2 = 0 := by decide
  have h_step_49251 : σ 3 = 1 := by decide
  have h_step_41279 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, aux_sym_4074]
  have h_step_36236 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_step_49251]
  have hH : aux_sym_1012 D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * aux_sym_198 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * aux_sym_165 D (-u 3 / u 1) * (aux_sym_165 D ((u 2 + u 3) / u 1) - aux_sym_165 D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [aux_sym_1012, h_step_41279, hσ1, h_step_36236]
  have h_step_19450 : w (aux_sym_1012 D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have h_step_33297 : aux_sym_4 w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_step_38850 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have h_step_40064 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [h_step_33297, hnA]; rfl
  have h_step_34140 : aux_sym_7087 D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h_step_12194 : aux_sym_6 D w (u ∘ σ) = aux_sym_6 D w u := by
        unfold aux_sym_5167.aux_sym_6426.aux_sym_6; rw [h_step_40064, h_step_40064, hs0, hs1, aux_sym_4074, h_step_49251, max_comm]
      have h_step_46342 : pp D w u 1 3 ≤ aux_sym_2 D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [h_step_40064, h_step_49251, hs1]]
        exact h_step_33421 (u ∘ σ)
      rw [h_step_12194]
      calc aux_sym_6 D w u < aux_sym_2 D w u := hnn
        _ = pp D w u 1 3 := by rw [h_step_25101, h_step_34683]
        _ ≤ _ := h_step_46342
    · rw [h_step_41279, hσ1, h_step_48799]; exact h_step_16401.trans h13
    · rw [h_step_41279, hσ1, h_step_36236, h_step_48799]; exact h_step_16401
  have aux_sym_8976 := hL σ (aux_sym_1012 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_step_34140, rfl⟩)
  unfold aux_sym_344 at aux_sym_8976
  rw [hR, hnA, aux_sym_9897, h_step_25101, Fin.prod_univ_four, h_step_41279, hσ1, hσ2, h_step_36236, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, h_step_19450, hw0, aux_sym_5848,
    ← aux_lem_14365 (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at aux_sym_8976
  exact lt_irrefl _ aux_sym_8976

theorem of_valuation_derivation_lem_77 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h13 : w (u 1) < w (u 3)) (h_step_46763 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u)
    (hR : aux_sym_5734 D w δ u = ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have aux_sym_8036 := hu.ne
  have aux_sym_1930 := aux_sym_8036 0
  have hn1 := aux_sym_8036 1
  have hn2 := aux_sym_8036 2
  have hn3 := aux_sym_8036 3
  have aux_sym_4641 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_step_16647 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_14817 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_step_46026 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_48799 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_46026, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have aux_sym_5848 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [h_step_48799]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 h_step_16647
  have h_step_16401 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have h_step_38850 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact aux_sym_5848.le
    | 3 => exact le_rfl
  have hnA : aux_sym_4 w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_step_38850 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have aux_sym_9897 : aux_sym_43 w u = w (u 1) / w (u 3) := by
    unfold aux_sym_43; rw [hnA, hw0, aux_sym_5848, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, aux_sym_165 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => eq_of_derivation_lem_335 D (aux_sym_8036 i) (aux_sym_8036 j)
  set X := w (aux_sym_165 D (u 1 / u 3)) with h_step_47152
  set Y := w (aux_sym_165 D (u 0 / u 1)) with h_step_47949
  set Z := w (aux_sym_165 D (u 2 / u 3)) with h_step_28647
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = aux_sym_165 D (u 0 / u 1) + aux_sym_165 D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have aux_sym_10676 : ∀ i j, w (aux_sym_165 D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (aux_sym_8036 i)]; simp [aux_sym_165]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have h_step_55808 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (aux_sym_165 D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have h_step_36447 : aux_sym_2 D w u ≤ max (aux_sym_6 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have h_step_9400 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (aux_sym_6 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [h_step_55808 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (aux_sym_10676 i j) 7))
    have h_step_14220 : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
    have h_step_15836 : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
    unfold aux_sym_5167.aux_sym_6426.aux_sym_2
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left h_step_14220
    | 1, 0 => rw [hsym]; exact le_max_of_le_left h_step_14220
    | 2, 3 => exact le_max_of_le_left h_step_15836
    | 3, 2 => rw [hsym]; exact le_max_of_le_left h_step_15836
    | 0, 2 => exact h_step_9400 0 2 (by rw [hw0, aux_sym_5848])
    | 0, 3 => exact h_step_9400 0 3 (by rw [hw0])
    | 1, 2 => exact h_step_9400 1 2 (by rw [aux_sym_5848])
    | 1, 3 => exact h_step_9400 1 3 rfl
    | 2, 0 => exact h_step_9400 2 0 (by rw [aux_sym_5848, hw0, mul_comm])
    | 2, 1 => exact h_step_9400 2 1 (by rw [aux_sym_5848, mul_comm])
    | 3, 0 => exact h_step_9400 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact h_step_9400 3 1 (mul_comm _ _)
  have h_step_20981 : 0 < aux_sym_2 D w u := lt_of_le_of_lt zero_le hnn
  have h_step_30724 : aux_sym_2 D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 h_step_36447 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have h_step_29467 : w (u 1) / w (u 3) * X ^ 7 ≤ aux_sym_2 D w u := by
    rw [← h_step_55808 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : aux_sym_6 D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * aux_sym_2 D w u := by
    have h := h_step_46763
    rw [hR, hnA, aux_sym_9897] at h
    exact aux_lt_lem_36 _ _ _ _ _ ha hc h_step_20981 h
  have h_step_869 : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ aux_sym_6 D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have h_step_46931 : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ aux_sym_6 D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, aux_sym_5848, hnA]
    rw [← this]; exact le_max_right _ _
  have h_step_25101 : aux_sym_2 D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at h_step_30724; exact le_antisymm h_step_30724 h_step_29467
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at h_step_30724
        exact (aux_lem_12451 _ _ _ _ _ _ ha hc h_step_16401 h13.le h_step_869 hK h_step_30724).elim
      · rw [hM, hM'] at h_step_30724
        exact (aux_lem_30063 _ _ _ _ _ _ ha hc h_step_16401 h13.le h_step_46931 hK h_step_30724).elim
  have h_step_46113 : Y * w (u 1) < w (u 0 + u 1) * X :=
    aux_lt_lem_840 _ _ _ _ _ _ _ ha hc h13.le h_step_869 hK h_step_25101
  have h_step_54353 : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_step_25101; simp at h_step_25101; exact absurd h_step_25101 h_step_20981.ne'
  have h_step_18078 : aux_sym_5734 D w δ u = aux_sym_5167.aux_sym_6426.aux_sym_5278 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have aux_sym_4050 : (aux_sym_43 w u * aux_sym_2 D w u) ^ 6 * aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u ^ 8 ≤ aux_sym_5734 D w δ u := by
    rw [h_step_18078]; unfold aux_sym_5167.aux_sym_6426.aux_sym_5278; exact le_max_of_le_right (le_max_left _ _)
  have hjs : aux_sym_5167.aux_sym_6426.aux_sym_6248 D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold aux_sym_5167.aux_sym_6426.aux_sym_6248; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, aux_sym_8883, map_mul, map_div₀, map_pow, hw0, aux_sym_5848]
  have h_step_35628 : w (u 0 + u 1) * w (aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact aux_lt_lem_167 _ _ _ _ _ _ _ _ ha hc hG h_step_54353 h_step_16401 aux_sym_9897 h_step_25101 hjs (by rw [← hR']; exact aux_sym_4050)
  have hcc : w (aux_sym_165 D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : aux_sym_165 D ((u 0 + u 1) / u 3) =
        u 0 * aux_sym_165 D (u 0 / u 1) / (u 0 + u 1) + aux_sym_165 D (u 1 / u 3) := by
      rw [eq_of_derivation_lem_335 D h_step_16647 hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact h_step_46113.le
  have hJ1 : w (aux_sym_4775 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have aux_sym_1384 : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have aux_sym_8738 : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [h_step_46026]; field_simp
    have hj := le_of_valuation_derivation_lem_165 D w δ hδ aux_sym_4641 (div_ne_zero hn1 hn3) (div_ne_zero h_step_16647 hn3)
    rw [← aux_sym_8738, ← aux_sym_1384] at hj
    calc _ = w ((aux_sym_4775 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (aux_sym_4775 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have h_step_40566 :
      w (u 0 + u 1) * w (aux_sym_4775 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) h_step_35628
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right h_step_16401 (pow_pos h_step_54353 2))
  obtain ⟨r1, r2, aux_sym_1252, aux_sym_1726⟩ := aux_lt_lem_417 _ _ _ _ _ ha hG h_step_54353 h_step_16401 h_step_46113 h_step_40566
  have h_step_15637 : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, h_step_48799]
  have h_step_12239 : aux_sym_165 D (-u 3 / u 1) = -aux_sym_165 D (u 1 / u 3) := by
    rw [eq_of_derivation_lem_335 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have h_step_28890 : aux_sym_165 D ((u 2 + u 3) / u 1) = u 0 * aux_sym_165 D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [h_step_46026, map_neg]
    rw [eq_of_derivation_lem_335 D h_step_14817 hn1, hD, map_add, hom, h_step_46026]
    field_simp
    ring
  have h_step_38799 : w (aux_sym_165 D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [h_step_28890, map_div₀, map_mul, hw0]
  have h_step_27764 : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have aux_sym_1386 : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos h_step_27764 2)]; exact hq.bound _
  have h_step_37676 : w (-(u 0 * (u 0 + u 1) * aux_sym_165 D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * aux_sym_198 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * aux_sym_165 D (-u 3 / u 1) * (aux_sym_165 D ((u 2 + u 3) / u 1) - aux_sym_165 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [of_derivation_lem_52 D δ q u hsum aux_sym_8036 h_step_14817]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans h_step_37676
    rw [h_step_37676]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, h_step_15637]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, h_step_15637, h_step_38799]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl aux_sym_1386) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ aux_sym_1252
      rw [map_mul, map_pow, h_step_12239, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [h_step_15637]
    · rw [map_mul, map_pow, map_pow, h_step_15637]; exact aux_sym_1252
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact aux_sym_1726
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [h_step_46026]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact of_valuation_derivation_lem_46 D δ q u w hL hR hnA aux_sym_9897 h_step_25101 (h_step_55808 1 3 rfl) hnn h_step_38850 hw0 aux_sym_5848 h_step_48799 h_step_16401 h13
    ha hc hwH h1b

theorem of_derivation_lem_287 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Equiv.Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_213 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem eq_of_valuation_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [eq_of_valuation_lem_213]
  rfl

theorem eq_of_valuation_derivation_lem_159 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := by
  unfold aux_sym_2
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [eq_of_valuation_derivation_lem_70]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [eq_of_valuation_derivation_lem_70] using h

theorem of_valuation_derivation_lem_86 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h31 : w (u 3) < w (u 1)) (h_step_46763 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u)
    (hR : aux_sym_5734 D w δ u = ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, aux_sym_7858⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have aux_sym_6589 : aux_sym_9970 D (u ∘ σ) := of_derivation_lem_287 hu σ
  have h_step_37551 : aux_sym_5734 D w δ (u ∘ σ) = aux_sym_5734 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := eq_of_valuation_lem_213 w u σ
  have h_step_42058 : aux_sym_2 D w (u ∘ σ) = aux_sym_2 D w u := eq_of_valuation_derivation_lem_159 D w u σ
  have hN' : aux_sym_6 D w (u ∘ σ) = aux_sym_6 D w u := by
    unfold aux_sym_6
    rw [eq_of_valuation_derivation_lem_70, eq_of_valuation_derivation_lem_70, e0, e1, e2, aux_sym_7858, max_comm]
  have h_step_31198 : aux_sym_43 w (u ∘ σ) = aux_sym_43 w u := by
    unfold aux_sym_43
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, aux_sym_7858]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have h_step_34140 : aux_sym_7087 D w (u ∘ σ) := by
    refine ⟨hN' ▸ h_step_42058 ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, aux_sym_7858] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, aux_sym_7858] using h31
  have h_step_55136 : AuxNs1402 D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [h_step_37551]
    exact hL (σ * τ) E hE
  have h_step_12194 : aux_sym_6 D w (u ∘ σ) < aux_sym_2 D w (u ∘ σ) := by rw [hN', h_step_42058]; exact hnn
  have h_step_8902 : (aux_sym_2 D w (u ∘ σ) * aux_sym_6 D w (u ∘ σ)) ^ 7 < aux_sym_5734 D w δ (u ∘ σ) := by
    rw [hN', h_step_42058, h_step_37551]; exact h_step_46763
  have h_step_21695 : aux_sym_5734 D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / aux_sym_4 w (u ∘ σ)) ^ 7 *
      aux_sym_2 D w (u ∘ σ) ^ 2 / aux_sym_43 w (u ∘ σ) ^ 5) ^ 7 := by
    rw [h_step_37551, hb', hA', h_step_42058, h_step_31198]; exact hR
  exact of_valuation_derivation_lem_77 hA hS K F D (u ∘ σ) aux_sym_6589 w δ q h2 hδ hq h_step_55136 h_step_12194 h_step_34140 h13 h_step_8902 h_step_21695

theorem eq_of_derivation_lem_203 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x / y) = aux_sym_165 D x - aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem eq_of_derivation_lem_88 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : aux_sym_165 D (-x) = aux_sym_165 D x := by
  unfold aux_sym_165
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem eq_zero_of_valuation_lem_3 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem le_of_valuation_lem_171 {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem le_of_valuation_derivation_lem_168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ (-g) h - aux_sym_4775 D δ g h = -((δ (-g) + δ g) / g / 2) * aux_sym_165 D h := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, eq_zero_of_valuation_lem_3 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (le_of_valuation_lem_171 h2 hg he)

theorem le_of_valuation_derivation_lem_228 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (x * y) h - aux_sym_4775 D δ x h - aux_sym_4775 D δ y h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ (x * y) h - aux_sym_4775 D δ x h - aux_sym_4775 D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * aux_sym_165 D h := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (le_of_valuation_lem_171 h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem le_of_valuation_derivation_lem_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (aux_sym_4775 D δ 1 h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ 1 h = -(-δ 1 / 1 / 2) * aux_sym_165 D h := by
    unfold aux_sym_4775 symbol aux_sym_165
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (le_of_valuation_lem_171 h2 one_ne_zero he)

theorem eq_of_derivation_lem_304 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ g h = -aux_sym_4775 D δ h g := by
  unfold aux_sym_4775 symbol
  rw [mul_comm h g]
  ring

theorem eq_zero_of_derivation_lem_123 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol
  simp

theorem le_of_valuation_lem_447 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem le_of_valuation_derivation_lem_28 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * aux_sym_4775 D δ (-x) b - b * aux_sym_4775 D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (aux_sym_4775 D δ (-x) b - aux_sym_4775 D δ x b) ≤ w b * w (aux_sym_165 D b) :=
        mul_le_mul_right (le_of_valuation_derivation_lem_168 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold aux_sym_165; rw [mul_div_cancel₀ _ hb]

theorem le_of_valuation_derivation_lem_354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * aux_sym_4775 D δ (-x⁻¹) h + h * aux_sym_4775 D δ x (-(h * x))) ≤ max (w (D h)) (w (h * aux_sym_165 D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (aux_sym_165 D h)) (w (aux_sym_165 D x)) with hM
  have e1 := (le_of_valuation_derivation_lem_168 D hδ h2 hxi hh).trans (le_max_left _ (w (aux_sym_165 D x)))
  have e2 := (le_of_valuation_derivation_lem_228 D hδ h2 hx hxi hh).trans (le_max_left _ (w (aux_sym_165 D x)))
  have aux_sym_7858 : w (aux_sym_4775 D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (le_of_valuation_derivation_lem_15 D hδ h2 hh).trans (le_max_left _ _)
  have aux_sym_755 := (le_of_valuation_derivation_lem_168 D hδ h2 hhx hx).trans (le_max_right (w (aux_sym_165 D h)) _)
  have aux_sym_6595 := (le_of_valuation_derivation_lem_228 D hδ h2 hh hx hx).trans (le_max_right (w (aux_sym_165 D h)) _)
  have key : aux_sym_4775 D δ (-x⁻¹) h + aux_sym_4775 D δ x (-(h * x)) =
      (aux_sym_4775 D δ (-x⁻¹) h - aux_sym_4775 D δ x⁻¹ h) + aux_sym_4775 D δ (x * x⁻¹) h
        + -(aux_sym_4775 D δ (x * x⁻¹) h - aux_sym_4775 D δ x h - aux_sym_4775 D δ x⁻¹ h)
        + -(aux_sym_4775 D δ (-(h * x)) x - aux_sym_4775 D δ (h * x) x)
        + -(aux_sym_4775 D δ (h * x) x - aux_sym_4775 D δ h x - aux_sym_4775 D δ x x) := by
    rw [eq_of_derivation_lem_304 D δ x (-(h * x)), eq_of_derivation_lem_304 D δ h x, eq_zero_of_derivation_lem_123]
    ring
  have hs : w (aux_sym_4775 D δ (-x⁻¹) h + aux_sym_4775 D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine le_of_valuation_lem_447
      (le_of_valuation_lem_447 (le_of_valuation_lem_447 (le_of_valuation_lem_447 e1 aux_sym_7858) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact aux_sym_755
    · rw [Valuation.map_neg]; exact aux_sym_6595
  rw [← mul_add, map_mul]
  have h_step_39816 : w (D h) = w h * w (aux_sym_165 D h) := by
    rw [← map_mul]; unfold aux_sym_165; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (h_step_39816 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem of_derivation_lem_262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (aux_sym_3145 : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    aux_sym_1012 D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * aux_sym_4775 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * aux_sym_165 D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * aux_sym_165 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        aux_sym_165 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * aux_sym_165 D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero aux_sym_3145 h3
  unfold aux_sym_1012
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold aux_sym_198
  rw [show aux_sym_165 D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem aux_lt_lem_1226 {A c β E N Y l n : Γ} (hβ : 0 < β) (h_step_54648 : β < c) (h_step_54585 : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (h_step_55487 : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans h_step_54648
  have hA : 0 < A := hc.trans_le h_step_54585
  have aux_sym_7560 : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left h_step_55487 N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right aux_sym_7560 _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_step_54648.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right aux_sym_7560 _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left h_step_54585 _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem lt_of_valuation_derivation_lem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : AuxStruct248 w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (aux_sym_8036 : ∀ i, v i ≠ 0) (aux_sym_3145 : v 0 + v 1 ≠ 0)
    (h_step_52102 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * aux_sym_165 D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * aux_sym_165 D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (h_step_55487 : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * aux_sym_165 D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * aux_sym_4775 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (aux_sym_1012 D δ q v) = Y ^ 2) := by
  have h1 := aux_sym_8036 1
  have h2 := aux_sym_8036 2
  have h3 := aux_sym_8036 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 aux_sym_3145
  have aux_sym_5848 : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w h_step_52102]
  have hla : aux_sym_165 D (-v 1 / v 3) = aux_sym_165 D (v 1 / v 3) := by rw [neg_div, eq_of_derivation_lem_88]
  set la := aux_sym_165 D (v 1 / v 3) with h_step_34849
  set aux_sym_6050 := aux_sym_165 D (v 2 / v 3) with h_step_51301
  set b := (v 0 + v 1) / v 3 with h_step_48490
  have h_step_8747 : b ≠ 0 := div_ne_zero aux_sym_3145 h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have h_step_46571 : D b = -(v 2 / v 3) * aux_sym_6050 := by
    rw [h_step_48490, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, h_step_51301]
    unfold aux_sym_165
    field_simp
    ring
  have h_step_19562 : w (D b) = w aux_sym_6050 := by
    rw [h_step_46571, map_mul, Valuation.map_neg, map_div₀, aux_sym_5848, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w aux_sym_6050 ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w aux_sym_6050 ^ 7 = w (v 2 * v 3 * aux_sym_6050 ^ 7) := by
          rw [map_mul, map_mul, map_pow, aux_sym_5848, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ := aux_lt_lem_1226 hβ h_step_52102 h31 hl' hn' h_step_55487 K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le aux_sym_7635
  have h_step_13906 : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact aux_sym_4725
  refine ⟨h_step_19562 ▸ aux_sym_7635, h_step_13906, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact h_step_52102
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have h_step_47836 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := of_derivation_lem_262 D δ q v h3 h1 aux_sym_3145 h_step_47836
  rw [← h_step_48490, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_step_33477 : w ((b * aux_sym_4775 D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have h_step_16517 : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have h_step_51167 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le h_step_51167
      _ < Y ^ 2 := pow_lt_pow_left₀ (h_step_19562 ▸ aux_sym_7635) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ h_step_13906 zero_le (by norm_num)
  have aux_sym_9222 : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact h_step_16517 _ _ h_step_13906 (h_step_19562 ▸ aux_sym_7635).le
  have aux_sym_8421 : w (la * D b) < Y ^ 2 := by
    rw [map_mul, h_step_19562]; exact aux_sym_6145
  have aux_sym_9739 : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact aux_sym_5959
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) aux_sym_9222) aux_sym_8421) aux_sym_9739
  have h_step_10244 := Valuation.map_add_eq_of_lt_left w (h_step_33477.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, h_step_33477] at h_step_10244
  exact h_step_10244

theorem eq_of_valuation_lem_337 {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem prod_eq_of_valuation_lem_9 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (aux_sym_8036 : ∀ i, u i ≠ 0) (aux_sym_3145 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, aux_sym_3145, h23,
      div_self ((Valuation.ne_zero_iff w).2 (aux_sym_8036 1)),
      div_self ((Valuation.ne_zero_iff w).2 (aux_sym_8036 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine eq_of_valuation_lem_337 w ?_ hr
  rw [Fin.prod_univ_four]
  have := aux_sym_8036 0
  have := aux_sym_8036 1
  have := aux_sym_8036 2
  have := aux_sym_8036 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem aux_lt_lem_241 {E N aux_sym_6248 S T : Γ} (hjs : aux_sym_6248 ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < aux_sym_6248 ^ 14) : E * N * S < T := by
  have h' : E * N < aux_sym_6248 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem aux_lt_lem_575 {E aux_sym_6248 x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : aux_sym_6248 ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < aux_sym_6248 ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < aux_sym_6248 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < aux_sym_6248 ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (aux_sym_6248 ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem eq_of_valuation_lem_101 {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem of_valuation_derivation_lem_71 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : aux_sym_7087 D w u) (h_step_46763 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u)
    (aux_sym_9572 : ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 < aux_sym_5734 D w δ u) (aux_sym_5952 : aux_sym_43 w u * aux_sym_2 D w u ≤ aux_sym_6248 D w δ u)
    (hR : aux_sym_5734 D w δ u = aux_sym_6248 D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_step_15702 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have aux_sym_8036 := hu.ne
  have h_step_45025 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_step_14817 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_step_46026 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_48799 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_46026, Valuation.map_neg]
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (h_step_48799 ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ aux_sym_2 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : aux_sym_6248 D w δ u = w ((∏ i, u i) * aux_sym_8883 D δ u ^ 7) * aux_sym_4 w u ^ 3 := by
    unfold aux_sym_6248; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at h_step_46763 aux_sym_9572
  have h_step_55487 : aux_sym_6 D w u ≤ aux_sym_2 D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (aux_sym_8036 i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change aux_sym_4 w u = w (u i) at hi
  have h_step_49023 : aux_sym_4 w u = w (u 1) ∨ aux_sym_4 w u = w (u 3) := by
    fin_cases i
    · left; simpa [aux_sym_3145] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases h_step_49023 with hA1 | aux_sym_5044
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * aux_sym_165 D (u 1 / u 3) ^ 7) ≤ aux_sym_2 D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * aux_sym_165 D (u 2 / u 3) ^ 7) ≤ aux_sym_6 D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ aux_sym_6 D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := prod_eq_of_valuation_lem_9 w u aux_sym_8036 aux_sym_3145 h23 (u 1) (u 3) (aux_sym_8883 D δ u) (Or.inl ⟨rfl, rfl⟩)
    have aux_sym_9897 : aux_sym_43 w u = w (u 3) / w (u 1) := by
      unfold aux_sym_43
      rw [aux_sym_3145, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [aux_sym_9897, hA1, ← map_div₀, ← map_div₀] at aux_sym_9572
    rw [hA1] at h_step_46763
    have K1 := aux_lt_lem_241 hsq (pow_pos (hpos 1) 4) h_step_46763
    have K2 := aux_lt_lem_575 (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (aux_sym_8036 3) (aux_sym_8036 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 1)])
      hsq aux_sym_9572
    obtain ⟨h_step_46571, -, hfin⟩ := lt_of_valuation_derivation_lem D w δ q hq u hsum aux_sym_8036 h_step_45025 hN.2.2 h31 _ _ _ hl hn h_step_55487
      K1 K2
    have aux_sym_7699 : u 1 * aux_sym_8883 D δ u = (u 0 + u 1) / u 3 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := aux_sym_8036 1
      have h3 := aux_sym_8036 3
      unfold aux_sym_8883
      field_simp
    have hmn := le_of_valuation_derivation_lem_28 D hδ h_step_15702 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3))
      (div_ne_zero h_step_45025 (aux_sym_8036 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← aux_sym_7699]; exact h_step_46571))
    rw [← aux_sym_7699] at hM
    have hH := hfin hM
    have hIs : auxDef_4460 D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (aux_sym_1012 D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have aux_sym_8976 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at aux_sym_8976
    unfold aux_sym_344 at aux_sym_8976
    rw [eq_of_valuation_lem_101 w _ _ _ _ _ (aux_sym_8036 1) aux_sym_3145 (by rw [hH, map_pow]), hR, hjs, hA1] at aux_sym_8976
    exact lt_irrefl _ aux_sym_8976
  ·
    have h13 : w (u 1) ≤ w (u 3) := aux_sym_5044 ▸ hle 1
    obtain ⟨σ, h_step_41279, hσ1, hσ2, h_step_36236⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have aux_sym_10642 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, h_step_41279]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have aux_sym_3543 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have h_step_38136 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_step_36236]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * aux_sym_165 D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        aux_sym_2 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, h_step_38136, aux_sym_5044.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq aux_sym_5044.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * aux_sym_165 D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        aux_sym_6 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ aux_sym_6 D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, aux_sym_3543, h_step_38136, aux_sym_5044.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq aux_sym_5044.symm) 2)]
    have hsq := prod_eq_of_valuation_lem_9 w u aux_sym_8036 aux_sym_3145 h23 (u 3) (u 1) (aux_sym_8883 D δ u) (Or.inr ⟨rfl, rfl⟩)
    have aux_sym_9897 : aux_sym_43 w u = w (u 1) / w (u 3) := by
      unfold aux_sym_43
      rw [aux_sym_3145, h23, max_self, max_self, min_eq_left h13, aux_sym_5044]
    rw [aux_sym_9897, aux_sym_5044, ← map_div₀, ← map_div₀] at aux_sym_9572
    rw [aux_sym_5044] at h_step_46763
    have K1 := aux_lt_lem_241 hsq (pow_pos (hpos 3) 4) h_step_46763
    have K2 := aux_lt_lem_575 (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (aux_sym_8036 3)])
      hsq aux_sym_9572
    obtain ⟨h_step_46571, h_step_13906, hfin⟩ := lt_of_valuation_derivation_lem D w δ q hq (u ∘ σ)
      (by rw [aux_sym_10642, hv1, aux_sym_3543, h_step_38136]; linear_combination hsum) (fun i => aux_sym_8036 (σ i))
      (by rw [aux_sym_10642, hv1]; exact h_step_14817) (by rw [aux_sym_10642, hv1, h_step_38136, h_step_48799]; exact hN.2.1)
      (by rw [hv1, h_step_38136]; exact h13) _ _ _ hl hn h_step_55487 (by rw [hv1, h_step_38136]; exact K1)
      (by rw [aux_sym_10642, hv1, h_step_38136, h_step_48799]; exact K2)
    rw [aux_sym_10642, hv1, h_step_38136, h_step_46026] at h_step_46571 h_step_13906 hfin
    have h1 := aux_sym_8036 1
    have h3 := aux_sym_8036 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_step_45025) h1
    have hmi := le_of_valuation_derivation_lem_354 D hδ h_step_15702 hx hh
    have aux_sym_8738 : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have aux_sym_1384 : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have h_step_51732 : w (-(u 0 + u 1) / u 1 * aux_sym_165 D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * aux_sym_165 D (u 3 / u 1)) := by
      rw [eq_of_derivation_lem_203 D h1 h3, eq_of_derivation_lem_203 D h3 h1,
        show aux_sym_165 D (u 1) - aux_sym_165 D (u 3) = -(aux_sym_165 D (u 3) - aux_sym_165 D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [aux_sym_8738, aux_sym_1384, h_step_51732] at hmi
    have aux_sym_7699 : u 3 * aux_sym_8883 D δ u = -(-(u 0 + u 1) / u 1 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold aux_sym_8883
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        aux_sym_4775 D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * aux_sym_4775 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← aux_sym_7699]; exact lt_of_le_of_lt hmi (max_lt h_step_46571 h_step_13906))
    rw [← aux_sym_7699] at hM
    have hH := hfin hM
    have h_step_33297 : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [aux_sym_5044, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have h_step_44078 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [h_step_33297]
      rfl
    have hep : aux_sym_2 D w u ≤ aux_sym_2 D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [h_step_44078, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ aux_sym_2 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have h_step_12194 : aux_sym_6 D w (u ∘ σ) = aux_sym_6 D w u := by
      unfold aux_sym_6
      rw [h_step_44078, h_step_44078, h_step_41279, hσ1, hσ2, h_step_36236, max_comm]
    have h_step_34140 : aux_sym_7087 D w (u ∘ σ) := by
      refine ⟨h_step_12194 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [aux_sym_10642, hv1, h_step_48799]; exact h_step_48799 ▸ hN.2.2
      · rw [aux_sym_10642, hv1, h_step_38136, h_step_48799]; exact hN.2.1
    have aux_sym_8976 := hL σ _ (Or.inl ⟨h_step_34140, rfl⟩)
    unfold aux_sym_344 at aux_sym_8976
    have aux_sym_8200 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [aux_sym_8200, aux_sym_10642, eq_of_valuation_lem_101 w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, aux_sym_5044] at aux_sym_8976
    exact lt_irrefl _ aux_sym_8976

theorem le_of_valuation_lem_91 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem eq_of_derivation_lem_59 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : aux_sym_4775 D δ h g = - aux_sym_4775 D δ g h := by
  unfold aux_sym_4775 symbol; ring

theorem eq_zero_of_derivation_lem_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : aux_sym_4775 D δ g g = 0 := by
  unfold aux_sym_4775 symbol; ring

theorem le_of_valuation_derivation_lem_292 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h) ≤ w (aux_sym_165 D h) := by
  have e : aux_sym_4775 D δ (g * g') h - aux_sym_4775 D δ g h - aux_sym_4775 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * aux_sym_165 D h / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have aux_sym_5848 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ aux_sym_5848]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (aux_sym_165 D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem le_of_valuation_derivation_lem_54 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (h_step_53108 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (aux_sym_4775 D δ c h) ≤ w (aux_sym_165 D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : aux_sym_4775 D δ c h = δ c / c * aux_sym_165 D h / 2 := by
    unfold aux_sym_4775 symbol aux_sym_165; rw [hc]; field_simp; ring
  have aux_sym_5848 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ aux_sym_5848]
  calc _ ≤ w 2 * w (aux_sym_165 D h) := mul_le_mul_left h_step_53108 _
    _ = _ := mul_comm _ _

theorem le_of_valuation_lem_131 {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem eq_of_derivation_lem_684 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : aux_sym_165 D (-g) = aux_sym_165 D g := by
  unfold aux_sym_165; rw [map_neg, neg_div_neg_eq]

theorem eq_of_valuation_derivation_lem_143 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (aux_sym_165 D g⁻¹) = w (aux_sym_165 D g) := by
  have : aux_sym_165 D g⁻¹ = - aux_sym_165 D g := by
    unfold aux_sym_165; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem le_of_valuation_derivation_lem_430 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ a b) ≤ max (w (aux_sym_165 D a)) (w (aux_sym_165 D b)) := by
  have hd := le_of_valuation_lem_91 hδ
  have e1 := le_of_valuation_derivation_lem_292 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := le_of_valuation_derivation_lem_292 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := le_of_valuation_derivation_lem_54 D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := le_of_valuation_derivation_lem_54 D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [eq_of_derivation_lem_684] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := eq_of_derivation_lem_59 D δ (-b) a
  have s2 := eq_of_derivation_lem_59 D δ a b
  have e : aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ a b =
      (aux_sym_4775 D δ (-a) (-b) - aux_sym_4775 D δ (-1) (-b) - aux_sym_4775 D δ a (-b)) + aux_sym_4775 D δ (-1) (-b) -
        ((aux_sym_4775 D δ (-b) a - aux_sym_4775 D δ (-1) a - aux_sym_4775 D δ b a) + aux_sym_4775 D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact le_of_valuation_lem_131 w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem le_of_valuation_derivation_lem_78 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (aux_sym_4775 D δ b⁻¹ (a * b⁻¹) - aux_sym_4775 D δ a b) ≤ max (w (aux_sym_165 D a)) (w (aux_sym_165 D b)) := by
  have hd := le_of_valuation_lem_91 hδ
  have aux_sym_6026 : b⁻¹ ≠ 0 := inv_ne_zero hb
  have aux_sym_7858 := le_of_valuation_derivation_lem_292 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha aux_sym_6026 aux_sym_6026
  have aux_sym_755 := le_of_valuation_derivation_lem_292 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb aux_sym_6026 ha
  have c := le_of_valuation_derivation_lem_54 D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [eq_of_valuation_derivation_lem_143 D w hb] at aux_sym_7858
  rw [mul_inv_cancel₀ hb] at aux_sym_755
  have aux_sym_7098 := eq_of_derivation_lem_59 D δ (a * b⁻¹) b⁻¹
  have aux_sym_9858 := eq_of_derivation_lem_59 D δ b⁻¹ a
  have aux_sym_4813 := eq_of_derivation_lem_59 D δ a b
  have z := eq_zero_of_derivation_lem_103 D δ b⁻¹
  have e : aux_sym_4775 D δ b⁻¹ (a * b⁻¹) - aux_sym_4775 D δ a b = aux_sym_4775 D δ 1 a + 0 -
      ((aux_sym_4775 D δ (a * b⁻¹) b⁻¹ - aux_sym_4775 D δ a b⁻¹ - aux_sym_4775 D δ b⁻¹ b⁻¹) +
        (aux_sym_4775 D δ 1 a - aux_sym_4775 D δ b a - aux_sym_4775 D δ b⁻¹ a)) := by
    linear_combination aux_sym_7098 - aux_sym_9858 - z - aux_sym_4813
  rw [e]
  exact le_of_valuation_lem_131 w (c.trans (le_max_left _ _)) (by simp)
    (aux_sym_7858.trans (le_max_right _ _)) (aux_sym_755.trans (le_max_left _ _))

theorem eq_of_valuation_derivation_lem_292 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : AuxStruct248 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (aux_sym_165 D g)) (w (aux_sym_165 D h)) < w (aux_sym_4775 D δ g h)) :
    w (aux_sym_198 D δ q g h) = w (aux_sym_4775 D δ g h) ^ 2 := by
  have h_step_21268 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have h_step_19629 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * aux_sym_165 D h ^ 2 + q h / h ^ 2 * aux_sym_165 D g ^ 2 + aux_sym_165 D g * aux_sym_165 D h) <
      w (aux_sym_4775 D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (aux_sym_165 D h) ^ 2 := mul_le_mul_left h_step_21268 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (aux_sym_165 D g) ^ 2 := mul_le_mul_left h_step_19629 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have aux_sym_2110 : aux_sym_198 D δ q g h = aux_sym_4775 D δ g h ^ 2 +
      (q g / g ^ 2 * aux_sym_165 D h ^ 2 + q h / h ^ 2 * aux_sym_165 D g ^ 2 + aux_sym_165 D g * aux_sym_165 D h) := by
    unfold aux_sym_198; ring
  rw [aux_sym_2110, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem of_derivation_lem_196 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) (σ : Perm (Fin 4)) : aux_sym_9970 D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  aux_sym_8187 := by
    obtain ⟨i, j, h⟩ := hu.aux_sym_8187
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_valuation_lem_393 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := by
  unfold aux_sym_4
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem aux_lt_lem_690 {A P Q s e p J X Y : Γ} (hA : 0 < A) (aux_sym_5952 : s * e < J)
    (aux_sym_10873 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := aux_sym_10873
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right aux_sym_5952 (pow_pos hA 4)) (not_lt.2 h1)

theorem eq_of_valuation_derivation_lem_185 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u)
    (hV : max (w (u 0)) (w (u 1)) < aux_sym_4 w u) : w (u 2) = aux_sym_4 w u ∧ w (u 3) = aux_sym_4 w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < aux_sym_4 w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change aux_sym_4 w u = w (u i) at hi
  have h_step_28542 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases h_step_28542 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem of_valuation_derivation_lem_76 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) (hV : max (w (u 0)) (w (u 1)) < aux_sym_4 w u)
    (hbe : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u) (aux_sym_9897 : aux_sym_43 w u < 1) (h_step_46763 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u)
    (aux_sym_5952 : aux_sym_43 w u * aux_sym_2 D w u < aux_sym_6248 D w δ u) (hR : aux_sym_5734 D w δ u = aux_sym_6248 D w δ u ^ 14) :
    False := by
  have h_step_15702 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have h_step_51935 : 0 < aux_sym_4 w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := eq_of_valuation_derivation_lem_185 w hu hV
  have aux_sym_8036 : ∀ i, u i ≠ 0 := hu.ne
  have h_step_46651 : aux_sym_43 w u * aux_sym_4 w u = max (w (u 0)) (w (u 1)) := by
    unfold aux_sym_43; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ h_step_51935.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with h_step_6211
  set b := u 1 / u 3 with h_step_42297
  have ha : a ≠ 0 := div_ne_zero (aux_sym_8036 0) (aux_sym_8036 3)
  have hb : b ≠ 0 := div_ne_zero (aux_sym_8036 1) (aux_sym_8036 3)
  have h_step_32287 : u 3 / u 1 = b⁻¹ := by rw [h_step_42297, inv_div]
  have h_step_39727 : u 0 / u 1 = a * b⁻¹ := by
    rw [h_step_6211, h_step_42297, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (aux_sym_8036 3)]
  set Y := w (aux_sym_4775 D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : aux_sym_6248 D w δ u * aux_sym_4 w u ^ 4 = aux_sym_4 w u * aux_sym_4 w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : aux_sym_4 w (aux_sym_648 u) = aux_sym_4 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [aux_sym_648] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc aux_sym_4 w u = w (aux_sym_648 u 0) := by simp [aux_sym_648, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (aux_sym_648 u i)) (Finset.mem_univ 0)
    unfold aux_sym_6248
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold aux_sym_7353
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 h_step_51935.ne')]
    have c0 : aux_sym_648 u 0 = u 2 := rfl
    have c1 : aux_sym_648 u 1 = u 3 := rfl
    have c2 : aux_sym_648 u 2 = u 0 := rfl
    have aux_sym_10146 : aux_sym_648 u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, aux_sym_10146, h_step_32287, h_step_39727, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have h_step_5195 : w (aux_sym_165 D a) < Y := by
    refine aux_lt_lem_690 h_step_51935 aux_sym_5952 hjs (by rw [h_step_46651]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_step_51935.ne'), map_mul, map_mul, map_pow, hu3]
  have h_step_42629 : w (aux_sym_165 D b) < Y := by
    have h_step_36960 : aux_sym_6248 D w δ u * aux_sym_4 w u ^ 4 = aux_sym_4 w u * aux_sym_4 w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine aux_lt_lem_690 h_step_51935 aux_sym_5952 h_step_36960 (by rw [h_step_46651]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_step_51935.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (aux_sym_165 D a)) (w (aux_sym_165 D b)) < Y := max_lt h_step_5195 h_step_42629
  have hab : w (aux_sym_4775 D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (le_of_valuation_derivation_lem_78 D hδ h_step_15702 ha hb) hM
  have hnab : w (aux_sym_4775 D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (le_of_valuation_derivation_lem_430 D hδ h_step_15702 ha hb) hM
  have aux_sym_4336 : w (aux_sym_198 D δ q (-a) (-b)) = Y ^ 2 := by
    rw [eq_of_valuation_derivation_lem_292 D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [eq_of_derivation_lem_684, eq_of_derivation_lem_684, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have aux_sym_4074 : σ 2 = 1 := by decide
  have h_step_49251 : σ 3 = 3 := by decide
  have aux_sym_10642 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have aux_sym_3543 : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, aux_sym_4074]
  have h_step_38136 : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, h_step_49251]
  have aux_sym_4750 := of_derivation_lem_196 hu σ
  have h_step_33297 : aux_sym_4 w (u ∘ σ) = aux_sym_4 w u := eq_of_valuation_lem_393 w u σ
  have hnot : ∀ v' : Fin 4 → F, aux_sym_9970 D v' → w (v' 0 + v' 1) = aux_sym_4 w v' → ¬ aux_sym_7087 D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < aux_sym_4 w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := le_of_valuation_derivation_lem_134 D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have h_step_42453 : ∀ i, ¬ aux_sym_7087 D w (aux_sym_7863 i (u ∘ σ)) := by
    intro i
    have h_step_2799 : aux_sym_9970 D (aux_sym_7863 i (u ∘ σ)) := of_derivation_lem_196 aux_sym_4750 _
    have hnt : aux_sym_4 w (aux_sym_7863 i (u ∘ σ)) = aux_sym_4 w u := by unfold aux_sym_7863; rw [eq_of_valuation_lem_393, h_step_33297]
    fin_cases i
    · refine hnot _ h_step_2799 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = aux_sym_4 w u
      rw [aux_sym_10642, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ h_step_2799 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = aux_sym_4 w u
      rw [aux_sym_10642, aux_sym_3543]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [aux_sym_10642, h_step_38136, hv1, hs, Valuation.map_neg, hbe, h_step_46651] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : auxDef_4460 D w δ q (u ∘ σ) (aux_sym_260 D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨h_step_42453, Or.inl ⟨by rw [h_step_33297, aux_sym_10642, hu2], rfl⟩⟩
  have aux_sym_8976 := hL σ _ hIs
  have h_step_28323 : aux_sym_260 D δ q (u ∘ σ) = aux_sym_198 D δ q (-a) (-b) := by
    unfold aux_sym_260; rw [hv1, aux_sym_3543, h_step_38136, neg_div, neg_div]
  refine absurd aux_sym_8976 (not_lt.2 ?_)
  rw [hR]
  unfold aux_sym_344
  rw [h_step_28323, Fin.prod_univ_four, aux_sym_10642, hv1, aux_sym_3543, h_step_38136]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, aux_sym_4336, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (aux_sym_4 w u * w (u 0) * w (u 1) * aux_sym_4 w u) ^ 2 * (Y ^ 2 / aux_sym_4 w u) ^ 7 / aux_sym_4 w u =
      aux_sym_6248 D w δ u ^ 2 := by
    have h_step_21241 : aux_sym_4 w u ^ 8 ≠ 0 := pow_ne_zero 8 h_step_51935.ne'
    apply mul_right_cancel₀ h_step_21241
    rw [div_pow, ← mul_div_assoc, div_div, show aux_sym_4 w u ^ 7 * aux_sym_4 w u = aux_sym_4 w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ h_step_21241, show aux_sym_6248 D w δ u ^ 2 * aux_sym_4 w u ^ 8 =
      (aux_sym_6248 D w δ u * aux_sym_4 w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem le_of_valuation_lem_232 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : aux_sym_49 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem le_of_valuation_derivation_lem_248 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : aux_sym_49 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y) ≤ max (w (aux_sym_165 D x)) (w (aux_sym_165 D y)) := by
  have key : aux_sym_4775 D δ (-x) (-y) - aux_sym_4775 D δ x y =
      (δ (-y) + δ y) / (2 * y) * aux_sym_165 D x - (δ (-x) + δ x) / (2 * x) * aux_sym_165 D y := by
    unfold aux_sym_4775 symbol aux_sym_165
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact le_of_valuation_lem_232 hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem eq_of_derivation_lem_580 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_165 D (x * y) = aux_sym_165 D x + aux_sym_165 D y := by
  unfold aux_sym_165
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem of_valuation_derivation_lem_68 (hA : aux_sym_9507) (hS : auxDef_180) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : aux_sym_9970 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : aux_sym_49 2 w δ) (hq : AuxStruct248 w δ q) (hL : AuxNs1402 D w δ q u)
    (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) (hV : max (w (u 2)) (w (u 3)) < aux_sym_4 w u)
    (hbe : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u) (aux_sym_9897 : aux_sym_43 w u < 1) (h_step_46763 : (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 < aux_sym_5734 D w δ u)
    (aux_sym_5952 : aux_sym_43 w u * aux_sym_2 D w u < aux_sym_6248 D w δ u) (hR : aux_sym_5734 D w δ u = aux_sym_6248 D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ aux_sym_4 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_22664 : w (u 2) < aux_sym_4 w u := lt_of_le_of_lt (le_max_left _ _) hV
  have h_step_30268 : w (u 3) < aux_sym_4 w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have h_step_2835 : aux_sym_4 w u = w (u i) := hi
  have h0 : w (u 0) = aux_sym_4 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < aux_sym_4 w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_step_22664) h_step_30268
    have : w (u i) < aux_sym_4 w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact h_step_22664
      · exact h_step_30268
    exact (ne_of_lt this) h_step_2835.symm
  have h1 : w (u 1) = aux_sym_4 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have h_step_51736 : w (u 0) < aux_sym_4 w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_step_22664) h_step_30268
    exact absurd h0 (ne_of_lt h_step_51736)
  have h_step_41961 : ∀ j, ¬ aux_sym_7087 D w (aux_sym_7863 j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [aux_sym_7863] using hj)
    · simp [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_step_22664)] at h2'
      exact absurd (lt_trans h2' h_step_22664) (by rw [h0]; exact lt_irrefl _)
    · simp [aux_sym_7863, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_step_30268)] at h2'
      exact absurd (lt_trans h2' h_step_30268) (by rw [h0]; exact lt_irrefl _)
  have hjs : aux_sym_6248 D w δ u = aux_sym_7353 D w δ u := by
    simp only [aux_sym_6248, hN, h0, ↓reduceIte]
  have hA : 0 < aux_sym_4 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have h_step_37854 : aux_sym_4 w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have aux_sym_2416 : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have aux_sym_9490 : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le aux_sym_2416 (le_max_left _ _)
  have h_step_31198 : aux_sym_43 w u = m / aux_sym_4 w u := by
    unfold aux_sym_43; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : aux_sym_7353 D w δ u =
      w (u 2) * w (u 3) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / aux_sym_4 w u ^ 2 := by
    unfold aux_sym_7353
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ aux_sym_2 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : aux_sym_43 w u * aux_sym_2 D w u < aux_sym_7353 D w δ u := hjs ▸ aux_sym_5952
  have step : ∀ i j x, w (u i) * w (u j) = aux_sym_4 w u * x →
      m * x * w (aux_sym_165 D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (aux_sym_43 w u)) (hpp i j)) hJ'
    have e1 : aux_sym_43 w u * pp D w u i j = m * x * w (aux_sym_165 D (u i / u j)) ^ 7 / aux_sym_4 w u ^ 2 := by
      unfold pp
      rw [h_step_31198, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < aux_sym_4 w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have h_step_25904 : w (aux_sym_165 D (u 1 / u 3)) < w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (aux_sym_165 D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_step_55938 : w (aux_sym_165 D (u 2 / u 1)) < w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (aux_sym_165 D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_step_46450 : w (aux_sym_165 D (u 2 / u 3)) < w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (aux_sym_165 D (u 2 / u 3)) = w (aux_sym_165 D (u 2 / u 1) + aux_sym_165 D (u 1 / u 3)) := by
          rw [e, eq_of_derivation_lem_580 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w h_step_55938 h_step_25904
  have h_step_15702 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, aux_sym_165 D (-x / y) = aux_sym_165 D (x / y) := by
    intro x y; unfold aux_sym_165; rw [neg_div, map_neg, neg_div_neg_eq]
  have h_step_53642 : w (aux_sym_4775 D δ (-u 1 / u 3) (-u 2 / u 3)) = w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := le_of_valuation_derivation_lem_248 D hδ h_step_15702 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt h_step_25904 h_step_46450)
    rw [neg_div, neg_div]
    calc _ = w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3) +
          (aux_sym_4775 D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have aux_sym_4336 : w (aux_sym_260 D δ q u) = w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set aux_sym_3336 := w (aux_sym_4775 D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (aux_sym_165 D (-u 1 / u 3)) < aux_sym_3336 := (hon _ _).symm ▸ h_step_25904
    have hb' : w (aux_sym_165 D (-u 2 / u 3)) < aux_sym_3336 := (hon _ _).symm ▸ h_step_46450
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have h_step_31327 : 0 < aux_sym_3336 := lt_of_le_of_lt zero_le h_step_25904
    have sq : ∀ a b : Γ, a < aux_sym_3336 → b < aux_sym_3336 → a * b < aux_sym_3336 ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * aux_sym_3336 := mul_le_mul' le_rfl hb.le
        _ < aux_sym_3336 * aux_sym_3336 := mul_lt_mul_of_pos_right ha h_step_31327
    unfold aux_sym_260 aux_sym_198
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, h_step_53642]
    rw [Valuation.map_pow, h_step_53642]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : auxDef_4460 D w δ q u (aux_sym_260 D δ q u / u 0) := Or.inr ⟨h_step_41961, Or.inl ⟨h0, rfl⟩⟩
  have aux_sym_8976 := hL (Equiv.refl _) _ hIs
  have h_step_13830 : aux_sym_344 w u (aux_sym_260 D δ q u / u 0) = aux_sym_5734 D w δ u := by
    rw [hR, hjs]
    unfold aux_sym_344 aux_sym_7353
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, aux_sym_4336, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (h_step_13830 ▸ aux_sym_8976)


theorem aux_lem_29532 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : aux_sym_9970 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem aux_sym_896 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ aux_sym_4 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem lt_of_valuation_lem_125 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) : 0 < aux_sym_4 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (aux_sym_896 w u 0)

theorem aux_eq_lem_2142 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < aux_sym_4 w u) :
    aux_sym_43 w u * aux_sym_4 w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold aux_sym_43; exact div_mul_cancel₀ _ hA.ne'

theorem le_of_valuation_lem_68 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < aux_sym_4 w u) :
    aux_sym_43 w u ≤ 1 := by
  unfold aux_sym_43
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (aux_sym_896 w u 0) (aux_sym_896 w u 1))

theorem lt_of_valuation_derivation_lem_36 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) : 0 < aux_sym_43 w u := by
  have hA := lt_of_valuation_lem_125 w hu
  unfold aux_sym_43
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem eq_of_valuation_derivation_lem_124 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) : w (u 0 + u 1) = aux_sym_43 w u * aux_sym_4 w u := by
  rw [aux_eq_lem_2142 w u (lt_of_valuation_lem_125 w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination aux_lem_29532 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold aux_sym_7087 at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem lt_of_valuation_derivation_lem_77 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) (hnn : aux_sym_6 D w u < aux_sym_2 D w u)
    (hN : ¬ aux_sym_7087 D w u) : aux_sym_43 w u < 1 := by
  have hA := lt_of_valuation_lem_125 w hu
  refine lt_of_le_of_ne (le_of_valuation_lem_68 w u hA) fun h1 => ?_
  have hb := eq_of_valuation_derivation_lem_124 w hu hnn hN
  rw [h1, one_mul] at hb
  have key := le_of_valuation_derivation_lem_134 D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem aux_sym_5126 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < aux_sym_4 w u)
    (h : aux_sym_43 w u < 1) : max (w (u 0)) (w (u 1)) < aux_sym_4 w u ∨ max (w (u 2)) (w (u 3)) < aux_sym_4 w u := by
  unfold aux_sym_43 at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem aux_lt_lem_1000 {E N s : Γ} (h_step_45093 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem le_of_valuation_derivation_lem_70 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : aux_sym_9970 D u) (hN : aux_sym_7087 D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / aux_sym_4 w u) ^ 7 * aux_sym_2 D w u ^ 2 / aux_sym_43 w u ^ 5) ^ 7 ≤ (aux_sym_2 D w u * aux_sym_6 D w u) ^ 7 := by
  have hA := lt_of_valuation_lem_125 w hu
  have h_step_46026 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination aux_lem_29532 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_step_46026, Valuation.map_neg]
  have aux_sym_3145 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : aux_sym_4 w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (aux_sym_896 w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact aux_sym_3145.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have aux_sym_9897 : aux_sym_43 w u = 1 := by
    have aux_sym_8036 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold aux_sym_43
    rw [hnA, aux_sym_3145, h23, ← h13, max_self, min_self, div_self aux_sym_8036]
  rw [aux_sym_9897, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (aux_sym_2 D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := le_of_valuation_derivation_lem_134 D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (aux_sym_6 D w u)]
  exact key

end aux_sym_6082

theorem aux_lem_22404 : auxDef_10257 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have h_step_2653 := hS K F D u hu w δ q h2 hδ hq
  have aux_sym_5944 : aux_sym_5734 D w δ u = aux_sym_5278 D w δ u := h_step_2653.2.2 hnn
  have h_step_51935 := aux_sym_6082.lt_of_valuation_lem_125 w hu
  have hE : 0 < aux_sym_2 D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : aux_sym_43 w u ≤ 1 := aux_sym_6082.le_of_valuation_lem_68 w u h_step_51935
  have hs0 : 0 < aux_sym_43 w u := aux_sym_6082.lt_of_valuation_derivation_lem_36 w hu
  unfold aux_sym_5167.aux_sym_6426.aux_sym_5278 at aux_sym_5944
  set R := aux_sym_5734 D w δ u with h_step_40938
  set E := aux_sym_2 D w u with h_step_41183
  set N := aux_sym_6 D w u with h_step_50861
  set s := aux_sym_43 w u with h_step_2211
  set J := aux_sym_6248 D w δ u with h_step_5234
  set b := w (u 0 + u 1) with h_step_48490
  set A := aux_sym_4 w u with h_step_53407
  have h_step_2703 : (E * N) ^ 7 ≤ R := aux_sym_5944 ▸ le_max_of_le_left (le_max_left _ _)
  have h_step_39783 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := aux_sym_5944 ▸ le_max_of_le_left (le_max_right _ _)
  have h_step_33479 : (s * E) ^ 6 * J ^ 8 ≤ R := aux_sym_5944 ▸ le_max_of_le_right (le_max_left _ _)
  have h_step_45966 : J ^ 14 ≤ R := aux_sym_5944 ▸ le_max_of_le_right (le_max_right _ _)
  have h_step_46763 : (E * N) ^ 7 < R := by
    by_contra hc
    have h_step_45235 : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) h_step_2703
    by_cases hN : aux_sym_7087 D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact aux_sym_6082.of_valuation_derivation_lem_10 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_45235
      · exact aux_sym_6082.of_valuation_derivation_lem_56 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_45235
      · exact aux_sym_6082.of_valuation_derivation_lem_52 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_45235
    · have hbe := aux_sym_6082.eq_of_valuation_derivation_lem_124 w hu hnn hN
      have hslt := aux_sym_6082.lt_of_valuation_derivation_lem_77 w hu hnn hN
      rcases aux_sym_6082.aux_sym_5126 w u h_step_51935 hslt with hV | hV
      · exact aux_sym_6082.of_valuation_derivation_lem_31 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_45235
      · exact aux_sym_6082.of_valuation_derivation_lem_62 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_45235
  have h_step_31068 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [aux_sym_5944]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le h_step_46763 h) (lt_irrefl _)
    · exact h
  by_cases hN : aux_sym_7087 D w u
  ·
    have aux_sym_9572 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact aux_sym_6082.of_valuation_derivation_lem_77 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_46763
          (le_antisymm (not_lt.1 hc) h_step_39783)
      · exact lt_of_le_of_lt (aux_sym_6082.le_of_valuation_derivation_lem_70 w hu hN h) h_step_46763
      · by_contra hc
        exact aux_sym_6082.of_valuation_derivation_lem_86 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_46763
          (le_antisymm (not_lt.1 hc) h_step_39783)
    have aux_sym_5952 : J < s * E := by
      by_contra hc
      push Not at hc
      refine aux_sym_6082.of_valuation_derivation_lem_71 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h_step_46763 aux_sym_9572 hc
        (le_antisymm ?_ h_step_45966)
      have h_step_52579 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [aux_sym_5944]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right h_step_52579) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_step_46763 aux_sym_9572) h) (lt_irrefl _)
      · exact h
    have h_step_26522 : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le aux_sym_5952.le 6) le_rfl
    have h_step_12581 : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ h_step_33479
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [aux_sym_5944]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right h_step_26522))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_step_46763 aux_sym_9572) h) (lt_irrefl _)
      · exact h
    have aux_sym_10464 : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_5952.le 8)
    refine ⟨aux_sym_6082.aux_lt_lem_1000 hE (lt_of_lt_of_le h_step_46763 (h_step_12581 ▸ aux_sym_10464)), fun h => absurd hN h,
      fun _ => ⟨h_step_12581, aux_sym_5952, h_step_46763, aux_sym_9572⟩⟩
  ·
    have hbe : b = s * A := aux_sym_6082.eq_of_valuation_derivation_lem_124 w hu hnn hN
    have hslt := aux_sym_6082.lt_of_valuation_derivation_lem_77 w hu hnn hN
    have h_step_35337 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ h_step_51935.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have aux_sym_5952 : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (h_step_31068 _ (h_step_35337 ▸ hlt.le) ?_ le_rfl) h_step_45966
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases aux_sym_6082.aux_sym_5126 w u h_step_51935 hslt with hV | hV
      · exact aux_sym_6082.of_valuation_derivation_lem_76 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_46763 hc hR
      · exact aux_sym_6082.of_valuation_derivation_lem_68 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_46763 hc hR
    have h_step_45235 : R = (s * E) ^ 14 := by
      refine le_antisymm (h_step_31068 _ h_step_35337.le ?_ (pow_le_pow_left₀ zero_le aux_sym_5952 14)) (h_step_35337 ▸ h_step_39783)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le aux_sym_5952 8)
    exact ⟨aux_sym_6082.aux_lt_lem_1000 hE (h_step_45235 ▸ h_step_46763), fun _ => ⟨hslt, h_step_45235⟩, fun h => absurd h hN⟩

end aux_sym_5167.aux_sym_6426
