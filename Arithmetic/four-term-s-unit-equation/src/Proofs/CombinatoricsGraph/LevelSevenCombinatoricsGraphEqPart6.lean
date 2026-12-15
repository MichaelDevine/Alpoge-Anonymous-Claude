import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CombinatoricsGraphNs602

theorem combinatorics_graph_eq_lem_6064 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold artinGaloisDef_26
  rw [h]
  field_simp
  ring

theorem combinatorics_graph_le_lem_3110 {B A N c a b a' o matrix_linear_le_lem_2040 : Γ} (h : B * o ≤ a' * matrix_linear_le_lem_2040)
    (h1 : a' * a * matrix_linear_le_lem_2040 ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * matrix_linear_le_lem_2040) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * matrix_linear_le_lem_2040 ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem combinatorics_graph_le_lem_1736 {B A N c a b a' b' o matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 : Γ} (h : B * o ≤ max (a' * matrix_linear_le_lem_2040) (b' * polynomial_rings_le_lem_1078))
    (h1 : a' * a * matrix_linear_le_lem_2040 ^ 7 * c ≤ N) (h2 : b' * b * polynomial_rings_le_lem_1078 ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * matrix_linear_le_lem_2040) (b' * polynomial_rings_le_lem_1078) with hm | hm <;> rw [hm] at h
  · exact combinatorics_graph_le_lem_3110 h h1 hb ha'
  · rw [mul_comm a b]
    exact combinatorics_graph_le_lem_3110 h h2 ha hb'

theorem combinatorics_graph_le_lem_1022 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) :
    w (u 0 + u 1) ^ 7 * tensor_liouville_eq_lem D w u ≤ norm_le_lem w u ^ 7 * polynomial_rings_eq_lem_2 D w u := by
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, artinGaloisDef_26 D (u i) = l i := ⟨fun i => artinGaloisDef_26 D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, artinGaloisDef_26, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = l i - l j := fun i j => by
    rw [combinatorics_graph_eq_lem_6064 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j), hl, hl]
  set A := norm_le_lem w u with h_step_hyp_60346
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have matrix_linear_le_lem_662 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
  have h_step_hyp_48100 : pp D w u 1 0 ≤ polynomial_rings_eq_lem_2 D w u := hsym 0 1 ▸ matrix_linear_le_lem_662
  have h32 : pp D w u 3 2 ≤ polynomial_rings_eq_lem_2 D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ polynomial_rings_eq_lem_2 D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have h_step_hyp_47216 : ∀ i j, pp D w u i j ≤ polynomial_rings_eq_lem_2 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * polynomial_rings_eq_lem_2 D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have h_step_hyp_10702 : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ polynomial_rings_eq_lem_2 D w u → pp D w u j' j ≤ polynomial_rings_eq_lem_2 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * polynomial_rings_eq_lem_2 D w u := by
    intro i i' j j' hb h_discr_eq_hyp_4 hs hi hj
    have coreArithmeticDef_2274 : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination h_discr_eq_hyp_4 - l j * hs
    have core_arithmetic_eq_lem_15176 : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, coreArithmeticDef_2274, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact combinatorics_graph_le_lem_1736 core_arithmetic_eq_lem_15176 hi hj (hle i) (hle j) (hle i') (hle j')
  have h_eq_hyp_2200 := h_step_hyp_10702 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    matrix_linear_le_lem_662 h23
  have h_eq_hyp_1728 := h_step_hyp_10702 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) h_step_hyp_48100 h23
  have h_le_hyp_14082 := h_step_hyp_10702 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    matrix_linear_le_lem_662 h32
  have h_eq_hyp_528 := h_step_hyp_10702 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) h_step_hyp_48100 h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * polynomial_rings_eq_lem_2 D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact h_step_hyp_47216 _ _ (hdiag 0)
    · exact h_step_hyp_47216 _ _ matrix_linear_le_lem_662
    · exact h_eq_hyp_528
    · exact h_eq_hyp_1728
    · exact h_step_hyp_47216 _ _ h_step_hyp_48100
    · exact h_step_hyp_47216 _ _ (hdiag 1)
    · exact h_le_hyp_14082
    · exact h_eq_hyp_2200
    · rw [hsym 2 0]; exact h_eq_hyp_528
    · rw [hsym 2 1]; exact h_le_hyp_14082
    · exact h_step_hyp_47216 _ _ (hdiag 2)
    · exact h_step_hyp_47216 _ _ h23
    · rw [hsym 3 0]; exact h_eq_hyp_1728
    · rw [hsym 3 1]; exact h_eq_hyp_2200
    · exact h_step_hyp_47216 _ _ h32
    · exact h_step_hyp_47216 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : tensor_liouville_eq_lem D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem combinatorics_graph_eq_lem_1226 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26; field_simp

theorem combinatorics_graph_eq_lem_1148 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_1088 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_lt_lem_388 {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (h_step_hyp_48522 : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (h_le_hyp_6690 : n < E) (hpos : 0 < E * n) (core_arithmetic_eq_lem_1284 : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans h_step_hyp_48522
  have hsne : s ≠ 0 := hs0.ne'
  have h_ne_zero_hyp_798 : β ≠ 0 := hβ.ne'
  have h_le_hyp_810 : E * n ≠ 0 := hpos.ne'
  have h_step_hyp_4904 : E ≠ 0 := left_ne_zero_of_mul h_le_hyp_810
  have core_arithmetic_le_lem_1142 : n ≠ 0 := right_ne_zero_of_mul h_le_hyp_810
  have h_le_hyp_4022 : L ≠ 0 := by
    rintro rfl
    exact h_step_hyp_4904 (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 h_le_hyp_4022
  have h_le_hyp_2972 : β < 1 := h_step_hyp_48522.trans hs1
  have linear_recurrence_eq_lem_486 : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at core_arithmetic_eq_lem_1284
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at core_arithmetic_eq_lem_1284
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 h_step_hyp_4904)).1 core_arithmetic_eq_lem_1284
  have h_le_hyp_10968 : s ^ 5 < s := by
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
        calc β ^ 7 * E ≤ s ^ 5 * n := linear_recurrence_eq_lem_486
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have polynomial_rings_le_lem_1128 : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right h_le_hyp_10968 (pow_pos hLp 7)
      exact absurd a3 (not_le.2 polynomial_rings_le_lem_1128)
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    exact core_arithmetic_le_lem_1142 (by rw [hnn]; simp)
  have h_lt_hyp_628 : 0 < N := zero_lt_iff.2 val_fld_4070
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) h_lt_hyp_628
  have linear_recurrence_eq_lem_500 : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := linear_recurrence_eq_lem_486
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have h_lt_hyp_1854 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have h_le_hyp_9744 : β ^ 7 < s := (pow_le_of_le_one zero_le h_le_hyp_2972.le (by norm_num)).trans_lt h_step_hyp_48522
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' linear_recurrence_eq_lem_500 le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left h_le_hyp_9744
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos h_lt_hyp_628 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have h_step_hyp_30772 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := h_le_hyp_6690
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 h_lt_hyp_628
  have val_fld_2436 : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right h_step_hyp_30772 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := h_lt_hyp_1854
  have matrix_eq_zero_lem_168 : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have h_lt_hyp_2168 : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left h_lt_hyp_2168 (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have h_lt_hyp_724 : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right h_le_hyp_2972 hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := h_lt_hyp_1854
  exact ⟨hnn, hLp, h_lt_hyp_628, matrix_eq_zero_lem_168, val_fld_2436, h_lt_hyp_1854, h_lt_hyp_724⟩

theorem combinatorics_graph_eq_lem_2406 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ norm_le_lem w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem combinatorics_graph_eq_lem_1616 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [combinatorics_graph_eq_lem_2406]; rfl

theorem combinatorics_graph_eq_lem_4308 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_1616]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [combinatorics_graph_eq_lem_1616]; simp
      _ ≤ tensor_liouville_eq_lem D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem combinatorics_graph_prop_lem_1374 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_192 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (polynomial_rings_eq_lem_496 : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) < w (u 3))
    (hz : combinatoricsGraphDef_342 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) (hpos : 0 < tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u)
    (hep : tensor_liouville_eq_lem D w u ≤ pp D w u 1 3) :
    (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0) := by
  have h0 := coeff_ne_zero_of_val_lem 0
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2' := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have h_le_hyp_7358 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : norm_le_lem w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (matrix_linear_le_lem_662.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have polynomial_rings_eq_lem_1442 : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, matrix_linear_le_lem_662]
  have norm_le_lem_540 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_le_hyp_7358]
  have h_step_hyp_35230 : w (u 0 / u 1) = 1 := by
    rw [map_div₀, matrix_linear_le_lem_662, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_le_hyp_7358)]; exact h13
  have h_ne_zero_hyp_1696 : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero polynomial_rings_eq_lem_496 h3))
  have h_step_hyp_48522 : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 h_le_hyp_7358)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, combinatorics_graph_eq_lem_1148 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : tensor_liouville_eq_lem D w u = w (u 1 / u 3) * w (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : polynomial_rings_eq_lem_2 D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) ^ 7)
      (w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) ^ 7) := by
    unfold polynomial_rings_eq_lem_2; rw [hpp, hpp, polynomial_rings_eq_lem_1442, norm_le_lem_540, div_self h3, map_one, one_mul, one_mul]
  have h_step_hyp_21704 : u 2 * artinGaloisDef_26 D (u 2) = -(u 0 * artinGaloisDef_26 D (u 0) + u 1 * artinGaloisDef_26 D (u 1) + u 3 * artinGaloisDef_26 D (u 3)) := by
    rw [← combinatorics_graph_eq_lem_1226 D h2', ← combinatorics_graph_eq_lem_1226 D h0, ← combinatorics_graph_eq_lem_1226 D h1,
      ← combinatorics_graph_eq_lem_1226 D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have h_eq_hyp_9796 : artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
      (u 0 * artinGaloisDef_26 D (u 0) + u 1 * artinGaloisDef_26 D (u 1)) / (u 0 + u 1) - artinGaloisDef_26 D (u 3) := by
    rw [combinatorics_graph_eq_lem_1148 D polynomial_rings_eq_lem_496 h3, ← combinatorics_graph_eq_lem_1226 D h0, ← combinatorics_graph_eq_lem_1226 D h1, ← map_add]
    rfl
  have h_sum_mem_hyp_86 : u 2 / u 3 * (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) =
      -(u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))) - (u 0 + u 1) / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) := by
    field_simp
    linear_combination h_step_hyp_21704 - artinGaloisDef_26 D (u 3) * hsum
  have h_step_hyp_52604 : (u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3))) := by
    rw [h_eq_hyp_9796]
    field_simp
    linear_combination h_step_hyp_21704 - artinGaloisDef_26 D (u 3) * hsum
  have hB : w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) ≤ max (w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3))) := by
    have := congrArg w h_sum_mem_hyp_86
    rw [map_mul, norm_le_lem_540, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, polynomial_rings_eq_lem_1442]
    · rw [map_mul]
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 1 / u 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hnA, matrix_linear_le_lem_662, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold combinatoricsGraphDef_342 at hz
  have core_arithmetic_eq_lem_1284 := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, mvpoly_poly_supp_mem_lem_114] at core_arithmetic_eq_lem_1284
  rw [show prodDef_92 D w δ u ^ 14 = (prodDef_92 D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have h_step_hyp_30226 : prodDef_92 D w δ u = w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold prodDef_92
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold combinatoricsGraphDef_558; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, h_step_hyp_35230, norm_le_lem_540, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [h_step_hyp_30226] at hjs
  obtain ⟨hnn, hLp, h_lt_hyp_628, matrix_eq_zero_lem_168, val_fld_2436, h_lt_hyp_1854, h_lt_hyp_724⟩ :=
    combinatorics_graph_lt_lem_388 hs1 h_ne_zero_hyp_1696 h_step_hyp_48522 hB hE hn hN.1 hpos core_arithmetic_eq_lem_1284 hjs
  have h_le_hyp_4022 : artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have val_fld_4070 : artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 h_lt_hyp_628.ne'
  have hT : (u 0 + u 1) / u 3 * (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3))) =
      u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) := by
    rw [h_eq_hyp_9796]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have h_step_hyp_12122 : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3) := by
    rw [hU, combinatorics_graph_eq_lem_1088, combinatorics_graph_eq_lem_1148 D h1 h3]
  have h_step_hyp_9938 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero polynomial_rings_eq_lem_496 h3
  have h_ne_zero_hyp_144 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 h_ne_zero_hyp_144
  have h_step_hyp_22120 : w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) = w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) := by
    rw [h_step_hyp_52604, Valuation.map_neg, map_mul, norm_le_lem_540, one_mul]
  have prop_fld_1244 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have h_step_hyp_60002 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, prop_fld_1244, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have h_eq_hyp_7944 : (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold combinatoricsGraphDef_306 symbol; rw [map_neg]; field_simp; ring
  have core_arithmetic_exists_lem_718 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have h_le_hyp_4674 : w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3))) := by
    rw [h_eq_hyp_7944]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, combinatorics_graph_eq_lem_1226 D h_step_hyp_9938, h_step_hyp_22120,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero core_arithmetic_exists_lem_718 ((Valuation.ne_zero_iff w).2 h_ne_zero_hyp_144)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) := mul_le_mul' h_step_hyp_60002 le_rfl
      _ = w (artinGaloisDef_26 D (u 2) - artinGaloisDef_26 D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) * w (u 1 / u 3) * w (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) with hM
  have prop_fld_1538 : M ≠ 0 := (mul_pos (mul_pos hLp (h_ne_zero_hyp_1696.trans h_step_hyp_48522)) h_lt_hyp_628).ne'
  have e1 : w (((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 h_le_hyp_4674 with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt matrix_eq_zero_lem_168
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt val_fld_2436
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3)), h_step_hyp_22120]
    refine lt_of_le_of_lt ?_ val_fld_2436
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have matrix_linear_eq_lem_9940 : w (q ((u 0 + u 1) / u 3) * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ h_lt_hyp_1854
    exact mul_le_mul' (hq.bound _) le_rfl
  have matrix_linear_eq_lem_662 : w ((u 0 + u 1) / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) *
      ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, h_step_hyp_22120]; exact h_lt_hyp_724
  have h_mem_hyp_3222 : w ((u 0 + u 1) / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) *
      (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      polynomial_rings_eq_lem_1442, hM, mul_assoc]
  have hnum : combinatoricsGraphDef_90 D δ q u = ((u 0 + u 1) / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) *
      (artinGaloisDef_26 D ((u 0 + u 1) / u 3) - (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3))) +
      ((((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) *
          ((u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [combinatoricsGraphDef_90, sum_eq_lem_32, h_step_hyp_12122]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, norm_le_lem_540]
  have h_step_hyp_18508 : w (combinatoricsGraphDef_90 D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, h_mem_hyp_3222]
    rw [h_mem_hyp_3222]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) matrix_linear_eq_lem_9940) matrix_linear_eq_lem_662
  have h_step_hyp_26446 : w ((artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) * (u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)))) = M := by
    rw [map_mul, map_mul, polynomial_rings_eq_lem_1442, hM, mul_assoc]
  have h_ne_zero_hyp_318 : (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) * (u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))) ≠ 0 :=
    mul_ne_zero h_le_hyp_4022 (mul_ne_zero (div_ne_zero h0 h3) val_fld_4070)
  have hr : w (combinatoricsGraphDef_90 D δ q u /
      ((artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) * (u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))))) = 1 := by
    rw [map_div₀, h_step_hyp_18508, h_step_hyp_26446, div_self prop_fld_1538]
  have coreArithmeticDef_2274 : (∏ i, u i) ^ 2 * (combinatoricsGraphDef_90 D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (combinatoricsGraphDef_90 D δ q u /
          ((artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3)) * (u 0 / u 3 * (artinGaloisDef_26 D (u 0) - artinGaloisDef_26 D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold nu_2
  rw [coreArithmeticDef_2274, map_mul, map_pow w (combinatoricsGraphDef_90 D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, norm_le_lem_540, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, polynomial_rings_eq_lem_1442]

theorem combinatorics_graph_not_lem_12 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) < w (u 3)) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have h_step_hyp_3070 := hS K F D u hu w δ q h2 hδ hq
  have IsConvexMeasureExistsPred82 : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u := h_step_hyp_3070.2.2 hnn
  have hpos : 0 < tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u := by
    refine zero_lt_iff.2 fun h0 => h_step_hyp_3070.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have h_le_hyp_7358 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : norm_le_lem w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (matrix_linear_le_lem_662.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, combinatorics_graph_eq_lem_1148 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_le_hyp_7358), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ^ 7)
        (w (u j / u 3) * w (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u j)) ≤
        max (w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3))) (w (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3))) := by
      have := Valuation.map_sub w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (artinGaloisDef_26 D (u i) - artinGaloisDef_26 D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (artinGaloisDef_26 D (u j) - artinGaloisDef_26 D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (artinGaloisDef_26 D (u k) - artinGaloisDef_26 D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (artinGaloisDef_26 D (u k) - artinGaloisDef_26 D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (polynomial_rings_eq_lem_2 D w u) := by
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
  have h_lt_hyp_2282 : tensor_liouville_eq_lem D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : tensor_liouville_eq_lem D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (polynomial_rings_eq_lem_2 D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : combinatoricsGraphDef_342 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 := IsConvexMeasureExistsPred82.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have h_step_hyp_7208 : tensor_liouville_eq_lem D w u ≤ pp D w u 1 3 := h_lt_hyp_2282.trans (max_le le_rfl hc)
    have key := combinatorics_graph_prop_lem_192 D w δ q u h_ne_zero_hyp_556 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos h_step_hyp_7208
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL (Equiv.refl _) (combinatoricsGraphDef_90 D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0) < PolynomialRingsNs1248 D w δ u at polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [hR] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact absurd key (not_le.2 polynomial_rings_le_of_mvpoly_poly_lem_152)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have matrix_linear_eq_lem_9940 : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have abs_sum_le_lem_246 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have h_log_le_hyp_782 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, matrix_linear_eq_lem_9940]
    have artin_galois_eq_lem_4258 := combinatorics_graph_prop_lem_1374 hu (swap (0 : Fin 4) 1)
    have h_step_hyp_52362 : tensor_liouville_eq_lem D w (u ∘ swap (0 : Fin 4) 1) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_4308 D w u _
    have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w (u ∘ swap (0 : Fin 4) 1) = polynomial_rings_eq_lem_2 D w u := by
      unfold polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_1616, combinatorics_graph_eq_lem_1616, e0, e1, e2, matrix_linear_eq_lem_9940, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (artinGaloisDef_26 D (u 1))]
      congr 1
      ac_rfl
    have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [h_step_hyp_52362, h_step_hyp_13828]; exact hnn, ?_, ?_⟩
      · rw [abs_sum_le_lem_246, hv1, add_comm, matrix_linear_le_lem_662]; exact hN.2.1
      · rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, add_comm]; exact hN.2.2
    have h_step_hyp_15430 : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, h_log_le_hyp_782, matrix_linear_le_lem_662]; exact h13
    have h_eq_hyp_9568 := hS K F D (u ∘ swap (0 : Fin 4) 1) artin_galois_eq_lem_4258 w δ q h2 hδ hq
    have witt_subspace_prop_lem_538 : combinatoricsGraphDef_342 D w δ (u ∘ swap (0 : Fin 4) 1) =
        (tensor_liouville_eq_lem D w (u ∘ swap (0 : Fin 4) 1) * polynomial_rings_eq_lem_2 D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← h_eq_hyp_9568.2.2 h_step_hyp_38658.1, h_step_hyp_3070.2.1 (swap (0 : Fin 4) 1), hR, h_step_hyp_52362, h_step_hyp_13828]
    have h_lt_hyp_2148 : 0 < tensor_liouville_eq_lem D w (u ∘ swap (0 : Fin 4) 1) * polynomial_rings_eq_lem_2 D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [h_step_hyp_52362, h_step_hyp_13828]; exact hpos
    have h_step_hyp_41282 : tensor_liouville_eq_lem D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [h_step_hyp_52362, combinatorics_graph_eq_lem_1616, e1, matrix_linear_eq_lem_9940]; exact h_lt_hyp_2282.trans (max_le hc le_rfl)
    have h_step_hyp_31774 : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := artin_galois_eq_lem_4258.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := combinatorics_graph_prop_lem_192 D w δ q (u ∘ swap (0 : Fin 4) 1) h_ne_zero_hyp_556 artin_galois_eq_lem_4258.ne
      (artin_galois_eq_lem_4258.off 0 1 (by decide)) h_step_hyp_31774 hδ hq h_step_hyp_38658 h_step_hyp_15430 witt_subspace_prop_lem_538 h_lt_hyp_2148 h_step_hyp_41282
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL (swap (0 : Fin 4) 1)
      (combinatoricsGraphDef_90 D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨h_step_hyp_38658, rfl⟩)
    rw [hR, ← h_step_hyp_52362, ← h_step_hyp_13828] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact absurd key (not_le.2 polynomial_rings_le_of_mvpoly_poly_lem_152)

theorem combinatorics_graph_eq_lem_1750 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ norm_le_lem w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem combinatorics_graph_eq_lem_272 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_1750]
  rfl

theorem combinatorics_graph_eq_lem_2832 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ tensor_liouville_eq_lem D w u
    rw [combinatorics_graph_eq_lem_272]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ tensor_liouville_eq_lem D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [combinatorics_graph_eq_lem_272]; simp
      _ ≤ tensor_liouville_eq_lem D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem combinatorics_graph_prop_lem_156 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : CoreArithmeticOneNs D u) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_606 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (h_lt_hyp_638 : PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u) (hL : AbelianHeightsNs112 D w δ q u) :
    AbelianHeightsNs112 D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [h_lt_hyp_638]
  exact hL (σ * τ) E hE


theorem combinatorics_graph_not_lem_46 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h31 : w (u 3) < w (u 1)) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 witt_subspace_eq_lem_2272
    have hu' := combinatorics_graph_prop_lem_156 σ hu
    have hep := combinatorics_graph_eq_lem_2832 D w u σ
    have hnn' : polynomial_rings_eq_lem_2 D w (u ∘ σ) = polynomial_rings_eq_lem_2 D w u := by
      unfold polynomial_rings_eq_lem_2
      rw [combinatorics_graph_eq_lem_272, combinatorics_graph_eq_lem_272, s0, s1, s2, witt_subspace_eq_lem_2272]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : MatrixLinearExpansionNs D w (u ∘ σ) := by
      unfold MatrixLinearExpansionNs at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, witt_subspace_eq_lem_2272] using hN.2.1
    have h_eq_hyp_2564 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, witt_subspace_eq_lem_2272] using h31
    have hR' : PolynomialRingsNs1248 D w δ (u ∘ σ) = (tensor_liouville_eq_lem D w (u ∘ σ) * polynomial_rings_eq_lem_2 D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact combinatorics_graph_not_lem_12 hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (combinatorics_graph_prop_lem_606 σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' h_eq_hyp_2564 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem combinatorics_graph_eq_lem_5104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : artinGaloisDef_26 D (g / h) = D g / g - D h / h := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_4436 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]


theorem combinatorics_graph_le_lem_2620 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * combinatoricsGraphDef_306 D δ (-x) b - b * combinatoricsGraphDef_306 D δ x b) ≤ w (D b) := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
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
  have key : b * combinatoricsGraphDef_306 D δ (-x) b - b * combinatoricsGraphDef_306 D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold combinatoricsGraphDef_306 symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 h_ne_zero_hyp_556) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem combinatorics_graph_eq_lem_4470 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) =
      -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) - u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) ∧
    combinatoricsGraphDef_90 D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * artinGaloisDef_26 D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      artinGaloisDef_26 D (u 1 / u 3) * (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have h_step_hyp_52604 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold artinGaloisDef_26; field_simp
  have hrel : (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) =
      -(u 2 / u 3) * artinGaloisDef_26 D (u 2 / u 3) - u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) := by
    rw [combinatorics_graph_eq_lem_5104 D h1 h3, combinatorics_graph_eq_lem_5104 D h2 h3, combinatorics_graph_eq_lem_5104 D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨h_step_hyp_52604, hrel, ?_⟩
  have polynomial_rings_eq_lem_496 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : artinGaloisDef_26 D (-u 1 / u 3) = artinGaloisDef_26 D (u 1 / u 3) := by
    rw [neg_div, combinatorics_graph_eq_lem_4436]
  have h_eq_hyp_9796 : artinGaloisDef_26 D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have h_eq_hyp_322 : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) =
      u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1) := by
    rw [h_step_hyp_52604, hrel]; ring
  unfold combinatoricsGraphDef_90 sum_eq_lem_32
  simp only []
  rw [hU, h_eq_hyp_9796, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := artinGaloisDef_26 D (u 1 / u 3)
  rw [← h_eq_hyp_322]
  field_simp

theorem combinatorics_graph_prop_lem_920 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u)
    (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q)
    (log_height_finrank_log_le_lem_8 : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ w (artinGaloisDef_26 D (u 0 / u 1)))
    (hpe : w (artinGaloisDef_26 D (u 0 / u 1)) < w (artinGaloisDef_26 D (u 1 / u 3)))
    (hp0 : 0 < w (artinGaloisDef_26 D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (artinGaloisDef_26 D (u 1 / u 3)) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7) :
    w (combinatoricsGraphDef_90 D δ q u) = w (artinGaloisDef_26 D (u 1 / u 3)) * w (artinGaloisDef_26 D (u 0 / u 1)) := by
  obtain ⟨h_step_hyp_52604, hrel, matrix_linear_eq_lem_5150⟩ := combinatorics_graph_eq_lem_4470 D δ q u hu
  have h3 := hu.ne 3
  have h_eq_hyp_3250 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, log_height_finrank_log_le_lem_8 i, div_self h_eq_hyp_3250]
  set p := w (artinGaloisDef_26 D (u 0 / u 1)) with hp
  set r := w (artinGaloisDef_26 D (u 2 / u 3)) with hr
  set e := w (artinGaloisDef_26 D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with h_step_hyp_54758
  have polynomial_rings_eq_lem_496 : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [h_step_hyp_54758, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have h_step_hyp_17862 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have h_step_hyp_22120 : w (D b) = r := by
    rw [h_step_hyp_52604, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have h_eq_hyp_2206 : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_lt_hyp_728 : w (b * combinatoricsGraphDef_306 D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := combinatorics_graph_le_lem_2620 D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) polynomial_rings_eq_lem_496
    rw [h_step_hyp_22120] at hd
    have hle : w (b * combinatoricsGraphDef_306 D δ (-u 1 / u 3) b) ≤ max (w (b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b)) r := by
      have : b * combinatoricsGraphDef_306 D δ (-u 1 / u 3) b =
          (b * combinatoricsGraphDef_306 D δ (-(u 1 / u 3)) b - b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b) + b * combinatoricsGraphDef_306 D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) h_eq_hyp_2206
  have polynomial_rings_eq_lem_774 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have val_fld_6406 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, h_step_hyp_22120]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le polynomial_rings_eq_lem_774) ?_
    rw [pow_two]; exact h_eq_hyp_2206
  have val_fld_5644 : w (q b * artinGaloisDef_26 D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have val_fld_1524 : w (b * artinGaloisDef_26 D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, h_step_hyp_22120]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have val_fld_5822 : w ((b * combinatoricsGraphDef_306 D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact h_lt_hyp_728
  have hL : w (artinGaloisDef_26 D (u 1 / u 3) * (u 0 / u 3 * artinGaloisDef_26 D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * combinatoricsGraphDef_306 D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * artinGaloisDef_26 D (u 1 / u 3) ^ 2 + b * artinGaloisDef_26 D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt val_fld_5822 val_fld_6406)) val_fld_5644)) val_fld_1524)
  have hsum := congrArg w matrix_linear_eq_lem_5150
  rw [map_mul, map_pow, h_step_hyp_17862, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem combinatorics_graph_eq_lem_4298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (hN : MatrixLinearExpansionNs D w u) (log_height_finrank_log_le_lem_8 : ∀ i, w (u i) = w (u 3)) (hnA : norm_le_lem w u = w (u 3)) :
    prodDef_92 D w δ u = w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have h_ne_zero_hyp_1368 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  unfold prodDef_92
  simp only [hN, ↓reduceIte]
  have hj : combinatoricsGraphDef_558 D δ u = (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold combinatoricsGraphDef_558; field_simp [coeff_ne_zero_of_val_lem 1, coeff_ne_zero_of_val_lem 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    log_height_finrank_log_le_lem_8 0, log_height_finrank_log_le_lem_8 1, log_height_finrank_log_le_lem_8 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem combinatorics_graph_eq_lem_4078 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (log_height_finrank_log_le_lem_8 : ∀ i, w (u i) = w (u 3)) :
    nu_2 w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have h_ne_zero_hyp_1368 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  unfold nu_2
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, log_height_finrank_log_le_lem_8 0, log_height_finrank_log_le_lem_8 1, log_height_finrank_log_le_lem_8 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem combinatorics_graph_prop_lem_964 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u)
    (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ w (artinGaloisDef_26 D (u 0 / u 1)))
    (IsConvexMeasureExistsPred82 : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7)
    (h_step_hyp_14068 : PolynomialRingsNs1248 D w δ u ≠ 0) :
    PolynomialRingsNs1248 D w δ u ≤ nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0) := by
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have h_step_hyp_51978 : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_step_hyp_51978, Valuation.map_neg]
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have log_height_finrank_log_le_lem_8 : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact matrix_linear_le_lem_662.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with h_step_hyp_60346
  have h_ne_zero_hyp_1368 : A ≠ 0 := (Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3)
  have hnA : norm_le_lem w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (log_height_finrank_log_le_lem_8 i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, log_height_finrank_log_le_lem_8 i, log_height_finrank_log_le_lem_8 j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero h_ne_zero_hyp_1368 h_ne_zero_hyp_1368), mul_one]
  set p := w (artinGaloisDef_26 D (u 0 / u 1)) with hp
  set r := w (artinGaloisDef_26 D (u 2 / u 3)) with hr
  set e := w (artinGaloisDef_26 D (u 1 / u 3)) with he
  have hl : ∀ i j, artinGaloisDef_26 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => combinatorics_graph_eq_lem_5104 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 1 / u 3) := by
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
  have core_arithmetic_eq_lem_7230 : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : polynomial_rings_eq_lem_2 D w u = p ^ 7 := by
    unfold polynomial_rings_eq_lem_2; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have h_le_hyp_8564 : tensor_liouville_eq_lem D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (core_arithmetic_eq_lem_7230 _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 h_le_hyp_8564
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : tensor_liouville_eq_lem D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact h_le_hyp_8564
  have h_val_hyp_120 : e ^ 7 ≤ tensor_liouville_eq_lem D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => h_step_hyp_14068 ?_
    rw [hR, hnn, h]; simp
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = 1 := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hnA, log_height_finrank_log_le_lem_8 0, log_height_finrank_log_le_lem_8 1, log_height_finrank_log_le_lem_8 2, ← h_step_hyp_60346]
    simp only [max_self, min_self]
    exact div_self h_ne_zero_hyp_1368
  set X := w ((u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : prodDef_92 D w δ u = X ^ 7 := combinatorics_graph_eq_lem_4298 D w δ u coeff_ne_zero_of_val_lem hN log_height_finrank_log_le_lem_8 hnA
  have h_le_hyp_1786 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8 ≤ PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]; unfold combinatoricsGraphDef_342; exact le_max_of_le_right (le_max_left _ _)
    rw [mvpoly_poly_supp_mem_lem_114, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < tensor_liouville_eq_lem D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) h_val_hyp_120) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc tensor_liouville_eq_lem D w u ^ 6 * (X ^ 8) ^ 7 = tensor_liouville_eq_lem D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (tensor_liouville_eq_lem D w u * p ^ 7) ^ 7 := hz
        _ = tensor_liouville_eq_lem D w u ^ 6 * (tensor_liouville_eq_lem D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ tensor_liouville_eq_lem D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = tensor_liouville_eq_lem D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have h_step_hyp_44866 : ∀ i, w (u i) = w (u 3) := log_height_finrank_log_le_lem_8
  have h_norm_lt_hyp_26 := combinatorics_graph_prop_lem_920 D w δ q u hu hδ hq h_step_hyp_44866 hN.2.2 hrp hpe hp0 h_le_hyp_1786
  have h_eq_hyp_2426 : nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [combinatorics_graph_eq_lem_4078 w u _ coeff_ne_zero_of_val_lem log_height_finrank_log_le_lem_8, h_norm_lt_hyp_26]
  rw [h_eq_hyp_2426, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem combinatorics_graph_prop_lem_402 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_758 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem combinatorics_graph_eq_lem_3112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [combinatorics_graph_eq_lem_758]; rfl

theorem combinatorics_graph_eq_lem_6378 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [combinatorics_graph_eq_lem_3112]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [combinatorics_graph_eq_lem_3112] using this

theorem combinatorics_graph_not_lem_56 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) = w (u 3)) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) :
    False := by
  have h_step_hyp_3070 := hS K F D u hu w δ q h2 hδ hq
  have h_step_hyp_14068 : PolynomialRingsNs1248 D w δ u ≠ 0 := h_step_hyp_3070.1
  have IsConvexMeasureExistsPred82 : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u := h_step_hyp_3070.2.2 hnn
  by_cases hrp : w (artinGaloisDef_26 D (u 2 / u 3)) ≤ w (artinGaloisDef_26 D (u 0 / u 1))
  · have core_arithmetic_eq_of_has_deriv_lem_2 := combinatorics_graph_prop_lem_964 D w δ q u hu hδ hq hN h13 hrp IsConvexMeasureExistsPred82 hR h_step_hyp_14068
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL (Equiv.refl _) (combinatoricsGraphDef_90 D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact absurd core_arithmetic_eq_of_has_deriv_lem_2 (not_le.2 polynomial_rings_le_of_mvpoly_poly_lem_152)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have h_le_hyp_11494 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have h_mem_hyp_2798 : σ 3 = 1 := by decide
    have abs_sum_le_lem_246 : (u ∘ σ) 0 = u 2 := by simp [h_le_hyp_11494]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have matrix_linear_eq_lem_4296 : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have h_log_le_hyp_782 : (u ∘ σ) 3 = u 1 := by simp [h_mem_hyp_2798]
    have hvs : CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_402 hu σ
    have h_eq_hyp_9568 := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have h_supp_mem_hyp_58 : PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u := h_step_hyp_3070.2.1 σ
    have h_step_hyp_52362 : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_6378 D w u σ
    have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w (u ∘ σ) = polynomial_rings_eq_lem_2 D w u := by
      unfold polynomial_rings_eq_lem_2; rw [combinatorics_graph_eq_lem_3112, combinatorics_graph_eq_lem_3112, h_le_hyp_11494, hσ1, hσ2, h_mem_hyp_2798]
      exact max_comm _ _
    have h_step_hyp_51978 : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_hyp_51978, Valuation.map_neg]
    have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ σ) := by
      refine ⟨by rw [h_step_hyp_52362, h_step_hyp_13828]; exact hnn, ?_, ?_⟩
      · rw [abs_sum_le_lem_246, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, hbw]; exact hN.2.1
    have h_step_hyp_15430 : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, h_log_le_hyp_782]; exact h13.symm
    have h_step_hyp_44184 : w (artinGaloisDef_26 D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (artinGaloisDef_26 D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782]; exact (not_le.1 hrp).le
    have core_arithmetic_eq_of_has_deriv_lem_2 := combinatorics_graph_prop_lem_964 D w δ q (u ∘ σ) hvs hδ hq h_step_hyp_38658 h_step_hyp_15430 h_step_hyp_44184
      (h_eq_hyp_9568.2.2 (by rw [h_step_hyp_52362, h_step_hyp_13828]; exact hnn)) (by rw [h_supp_mem_hyp_58, hR, h_step_hyp_52362, h_step_hyp_13828]) (h_supp_mem_hyp_58 ▸ h_step_hyp_14068)
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL σ (combinatoricsGraphDef_90 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_step_hyp_38658, rfl⟩)
    rw [h_supp_mem_hyp_58] at core_arithmetic_eq_of_has_deriv_lem_2
    exact absurd core_arithmetic_eq_of_has_deriv_lem_2 (not_le.2 polynomial_rings_le_of_mvpoly_poly_lem_152)

theorem combinatorics_graph_eq_lem_4330 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_4328 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_5590 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    combinatoricsGraphDef_306 D δ g h = (δ g / g * artinGaloisDef_26 D h - δ h / h * artinGaloisDef_26 D g) / 2 := by
  unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
  field_simp

theorem combinatorics_graph_eq_zero_lem_454 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem combinatorics_graph_le_lem_2976 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem combinatorics_graph_le_lem_2360 {F : Type} [Field F] {w : Valuation F Γ} (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    {e1 e2 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * matrix_linear_le_lem_2040 + e2 * polynomial_rings_le_lem_1078) / 2) ≤ max (w matrix_linear_le_lem_2040) (w polynomial_rings_le_lem_1078) := by
  have core_arithmetic_exists_lem_718 : 0 < w 2 := (Valuation.pos_iff w).2 h_ne_zero_hyp_556
  rw [map_div₀, div_le_iff₀ core_arithmetic_exists_lem_718]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem combinatorics_graph_le_lem_2108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y) ≤ max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)) := by
  have e : combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y =
      ((δ (-y) + δ y) / y * artinGaloisDef_26 D x + (-(δ (-x) + δ x) / x) * artinGaloisDef_26 D y) / 2 := by
    rw [combinatorics_graph_eq_lem_5590 D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), combinatorics_graph_eq_lem_5590 D δ hx hy,
      combinatorics_graph_eq_lem_4328, combinatorics_graph_eq_lem_4328]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_454 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine combinatorics_graph_le_lem_2360 h_ne_zero_hyp_556 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem combinatorics_graph_le_lem_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h_ne_zero_hyp_556 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (1 / A) (B / A) + combinatoricsGraphDef_306 D δ A B) ≤ max (w (artinGaloisDef_26 D (B / A))) (w (artinGaloisDef_26 D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : combinatoricsGraphDef_306 D δ (1 / A) (B / A) + combinatoricsGraphDef_306 D δ A B =
      ((A * δ (1 / A) + δ A / A) * artinGaloisDef_26 D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * artinGaloisDef_26 D A) / 2 := by
    rw [combinatorics_graph_eq_lem_5590 D δ (one_div_ne_zero hA) hBA, combinatorics_graph_eq_lem_5590 D δ hA hB,
      combinatorics_graph_eq_lem_4330 D one_ne_zero hA, combinatorics_graph_eq_lem_4330 D hB hA]
    have h1 : artinGaloisDef_26 D (1 : F) = 0 := by unfold artinGaloisDef_26; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have h_step_hyp_3576 : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine combinatorics_graph_le_lem_2360 h_ne_zero_hyp_556 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel h_step_hyp_3576.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (combinatorics_graph_le_lem_2976 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ h_step_hyp_3576.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem combinatorics_graph_le_lem_1256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : CombinatoricsGraphStruct30 w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (sum_eq_lem_32 D δ q g h) ≤ max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h))) ^ 2 := by
  set m := max (w (combinatoricsGraphDef_306 D δ g h)) (max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)))
  have hj : w (combinatoricsGraphDef_306 D δ g h) ≤ m := le_max_left _ _
  have hg' : w (artinGaloisDef_26 D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (artinGaloisDef_26 D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have polynomial_rings_eq_lem_774 : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold sum_eq_lem_32
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (polynomial_rings_eq_lem_774 g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (polynomial_rings_eq_lem_774 h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem combinatorics_graph_prop_lem_1040 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0) (h_ne_zero_hyp_556 : (2 : F) ≠ 0)
    (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (a s X : Γ) (ha : 0 < a) (h_step_hyp_34306 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (h_le_hyp_5154 : (s * (w (v 0) * a * w (artinGaloisDef_26 D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (h_le_hyp_9974 : (s * (w (v 1) * a * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (artinGaloisDef_26 D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (artinGaloisDef_26 D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (artinGaloisDef_26 D (v 2 / v 3)) < w (artinGaloisDef_26 D (v 0 / v 1))) :
    X ^ 7 ≤ nu_2 w v (v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem 1)
  have h_log_le_hyp_782 : v 3 ≠ 0 := coeff_ne_zero_of_val_lem 3
  set x0 := w (v 0) with h_step_hyp_7778
  set x1 := w (v 1) with h_mem_hyp_1960
  set core_arithmetic_le_lem_6556 := w (artinGaloisDef_26 D (v 1 / v 3)) with h_step_hyp_25282
  set h_ne_zero_hyp_360 := w (artinGaloisDef_26 D (v 0 / v 1)) with h_step_hyp_56480
  set h_eq_hyp_5018 := w (artinGaloisDef_26 D (v 0 / v 3)) with h_step_hyp_31934
  set mvpolyPolyDef_1070 := w (combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) with h_step_hyp_26682
  set PolynomialRingsNs212 := x1 * a * core_arithmetic_le_lem_6556 ^ 7 / a ^ 2 with h_step_hyp_43310
  set h_step_hyp_13572 := x0 * x1 * h_ne_zero_hyp_360 ^ 7 / a ^ 2 with h_step_hyp_30104
  have h_lt_hyp_200 : 0 < PolynomialRingsNs212 * h_step_hyp_13572 := lt_of_lt_of_le hX hP
  have h_step_hyp_33868 : 0 < core_arithmetic_le_lem_6556 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul h_lt_hyp_200.ne') ?_
    rw [h_step_hyp_43310, h]; simp
  have h_step_hyp_50660 : 0 < h_ne_zero_hyp_360 := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul h_lt_hyp_200.ne') ?_
    rw [h_step_hyp_30104, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360 / a) ^ 7 = PolynomialRingsNs212 * h_step_hyp_13572 := by
    rw [hcd, h_step_hyp_43310, h_step_hyp_30104]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360 / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have h_le_hyp_10774 : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have h_lt_hyp_2168 : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set mvpolyPolySumDef_62 := artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_26 D (v 0 / v 1) / v 2 with h_step_hyp_48358
  have hmn : w mvpolyPolySumDef_62 = core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360 / a := by
    rw [h_step_hyp_48358, map_div₀, map_mul, h_step_hyp_34306]
  have hE : v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2 =
      mvpolyPolySumDef_62 + (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_26 D (v 2 / v 3) / v 2 +
        v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [h_step_hyp_48358]; unfold artinGaloisDef_1432; ring
  have hr1 : w (artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_26 D (v 2 / v 3) / v 2) < w mvpolyPolySumDef_62 := by
    rw [hmn, map_div₀, map_mul, h_step_hyp_34306]
    set h_step_hyp_26716 := w (artinGaloisDef_26 D (v 2 / v 3))
    show core_arithmetic_le_lem_6556 * h_step_hyp_26716 / a < core_arithmetic_le_lem_6556 * h_ne_zero_hyp_360 / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 h_step_hyp_33868) (inv_pos.2 ha)
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) = sum_eq_lem_32 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold complexAnalyticDef_2
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (combinatoricsGraphDef_306 D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max mvpolyPolyDef_1070 (max core_arithmetic_le_lem_6556 h_eq_hyp_5018) := by
    have e := combinatorics_graph_le_lem_2108 D hδ h_ne_zero_hyp_556 (div_ne_zero (coeff_ne_zero_of_val_lem 1) h_log_le_hyp_782) (div_ne_zero (coeff_ne_zero_of_val_lem 0) h_log_le_hyp_782)
    rw [show combinatoricsGraphDef_306 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (combinatoricsGraphDef_306 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3)) + combinatoricsGraphDef_306 D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have h_step_hyp_32836 : w (complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2)) ≤ max mvpolyPolyDef_1070 (max core_arithmetic_le_lem_6556 h_eq_hyp_5018) ^ 2 := by
    rw [h_step_hyp_32114]
    refine le_trans (combinatorics_graph_le_lem_1256 D hq (neg_ne_zero.2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) h_log_le_hyp_782))
      (neg_ne_zero.2 (div_ne_zero (coeff_ne_zero_of_val_lem 0) h_log_le_hyp_782))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [combinatorics_graph_eq_lem_4328, combinatorics_graph_eq_lem_4328]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have h_abs_hyp_36 : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w mvpolyPolySumDef_62 := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max mvpolyPolyDef_1070 (max core_arithmetic_le_lem_6556 h_eq_hyp_5018) ^ 2 / a ^ 2 < w mvpolyPolySumDef_62 := by
    rcases max_choice mvpolyPolyDef_1070 (max core_arithmetic_le_lem_6556 h_eq_hyp_5018) with hm | hm <;> rw [hm]
    · refine h_abs_hyp_36 _ (lt_of_le_of_lt ?_ h_lt_hyp_2168)
      have e : c * (x0 * mvpolyPolyDef_1070 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * mvpolyPolyDef_1070 ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice core_arithmetic_le_lem_6556 h_eq_hyp_5018 with hm' | hm' <;> rw [hm'] <;>
        refine h_abs_hyp_36 _ (lt_of_le_of_lt ?_ h_lt_hyp_2168)
      · have e : c * (x0 * core_arithmetic_le_lem_6556 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * PolynomialRingsNs212) ^ 2 := by
          rw [hcd, h_step_hyp_43310]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_le_hyp_9974)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * h_eq_hyp_5018 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * h_eq_hyp_5018 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_le_hyp_5154)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' h_le_hyp_10774 le_rfl) 2
  have norm_le_lem_480 : w (v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w mvpolyPolySumDef_62 := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, h_step_hyp_34306, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl h_step_hyp_32836
  have hw : w (v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) =
      w mvpolyPolySumDef_62 := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 norm_le_lem_480)
  unfold nu_2
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    h_step_hyp_34306, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem combinatorics_graph_le_lem_1908 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem combinatorics_graph_eq_lem_2582 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : norm_le_lem w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem combinatorics_graph_eq_lem_6390 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_eq_zero_lem_300 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp artinGaloisDef_26
  rw [div_self hi]
  simp

theorem combinatorics_graph_eq_lem_2636 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : artinGaloisDef_26 D (u j / u i) = -artinGaloisDef_26 D (u i / u j) := by
    rw [combinatorics_graph_eq_lem_4330 D hj hi, combinatorics_graph_eq_lem_4330 D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem combinatorics_graph_le_lem_766 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (a : Γ) (hA : norm_le_lem w u = a)
    (h_step_hyp_34306 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : artinGaloisDef_26 D (u k / u 2) = artinGaloisDef_26 D (u k / u 3) - artinGaloisDef_26 D (u 2 / u 3) := by
    rw [combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem 2), combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem k) (coeff_ne_zero_of_val_lem 3),
      combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3)]; ring
  have hb : w (artinGaloisDef_26 D (u k / u 2)) ≤ max (w (artinGaloisDef_26 D (u k / u 3))) (w (artinGaloisDef_26 D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, h_step_hyp_34306, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem combinatorics_graph_eq_lem_5496 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * artinGaloisDef_26 D (u 2 / u 3) = -((u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3)) - u 0 * artinGaloisDef_26 D (u 0 / u 1) ∧
    u 2 * artinGaloisDef_26 D (u 2 / u 3) = -((u 0 + u 1) * artinGaloisDef_26 D (u 0 / u 3)) + u 1 * artinGaloisDef_26 D (u 0 / u 1) := by
  have hl : ∀ i, u i * artinGaloisDef_26 D (u i) = D (u i) := fun i => by unfold artinGaloisDef_26; field_simp [coeff_ne_zero_of_val_lem i]
  have hD : u 0 * artinGaloisDef_26 D (u 0) + u 1 * artinGaloisDef_26 D (u 1) + u 2 * artinGaloisDef_26 D (u 2) + u 3 * artinGaloisDef_26 D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 2) (coeff_ne_zero_of_val_lem 3), combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3),
    combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1), combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)]
  constructor <;> linear_combination hD - artinGaloisDef_26 D (u 3) * hsum

theorem combinatorics_graph_le_lem_732 {a s E N witt_subspace_lt_lem_56 h_le_hyp_14884 IsMvpolyPolyMvpolyLePred2 xj h_step_hyp_7768 h_ne_zero_hyp_360 h_step_hyp_26716 : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : IsMvpolyPolyMvpolyLePred2 = s * a) (hxj : xj ≤ IsMvpolyPolyMvpolyLePred2)
    (h : a * h_step_hyp_26716 ≤ max (IsMvpolyPolyMvpolyLePred2 * h_step_hyp_7768) (xj * h_ne_zero_hyp_360)) (hpi : IsMvpolyPolyMvpolyLePred2 * a * h_step_hyp_7768 ^ 7 / a ^ 2 ≤ E)
    (h_step_hyp_18944 : witt_subspace_lt_lem_56 = IsMvpolyPolyMvpolyLePred2 * xj * h_ne_zero_hyp_360 ^ 7 / a ^ 2) (h_step_hyp_15068 : h_le_hyp_14884 = h_step_hyp_26716 ^ 7) (hN : N = max witt_subspace_lt_lem_56 h_le_hyp_14884)
    (hsN : s ^ 2 * E ≤ N) : h_le_hyp_14884 ≤ witt_subspace_lt_lem_56 := by
  have h_le_hyp_9924 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have h_lt_hyp_628 : N = h_le_hyp_14884 := by rw [hN]; exact max_eq_right hc.le
    have e : (IsMvpolyPolyMvpolyLePred2 * h_step_hyp_7768) ^ 7 = a ^ 7 * (s ^ 6 * (IsMvpolyPolyMvpolyLePred2 * a * h_step_hyp_7768 ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * h_le_hyp_14884 ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [h_step_hyp_15068, ← mul_pow]
      calc (a * h_step_hyp_26716) ^ 7 ≤ (IsMvpolyPolyMvpolyLePred2 * h_step_hyp_7768) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (IsMvpolyPolyMvpolyLePred2 * a * h_step_hyp_7768 ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have h_dvd_hyp_98 := (mul_le_mul_iff_of_pos_left h_le_hyp_9924).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq h_lt_hyp_628)).trans h_dvd_hyp_98) (not_le.2 hlt)
  · have hia : IsMvpolyPolyMvpolyLePred2 ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * h_le_hyp_14884 ≤ a ^ 7 * witt_subspace_lt_lem_56 := by
      rw [h_step_hyp_15068, ← mul_pow]
      calc (a * h_step_hyp_26716) ^ 7 ≤ (xj * h_ne_zero_hyp_360) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * h_ne_zero_hyp_360 ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (IsMvpolyPolyMvpolyLePred2 * (xj * h_ne_zero_hyp_360 ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * witt_subspace_lt_lem_56 := by rw [h_step_hyp_18944]; field_simp
    exact (mul_le_mul_iff_of_pos_left h_le_hyp_9924).1 h7

theorem combinatorics_graph_lt_lem_246 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (h_lt_hyp_1186 : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (matrix_linear_le_lem_662 : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have h_step_hyp_48100 : w (u 1 + u 0) = M := by rw [add_comm]; exact matrix_linear_le_lem_662
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨h_ne_hyp_266, h_le_hyp_11598⟩ := m 0 2 (lt_of_le_of_lt h0 h_lt_hyp_1186) h2
  obtain ⟨h_ne_zero_hyp_410, h_le_hyp_10858⟩ := m 0 3 (lt_of_le_of_lt h0 h_lt_hyp_1186) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 h_lt_hyp_1186) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 h_lt_hyp_1186) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem combinatorics_graph_prop_lem_554 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) (hV : max (w (u 0)) (w (u 1)) < norm_le_lem w u)
    (hbe : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have coeff_ne_zero_of_val_lem := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem i)
  obtain ⟨a, matrix_det_le_of_cont_lem⟩ : ∃ a, norm_le_lem w u = a := ⟨_, rfl⟩
  rw [matrix_det_le_of_cont_lem] at hV hbe
  have h_step_hyp_53820 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have h_step_hyp_35760 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    matrix_det_le_of_cont_lem ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have h_step_hyp_55124 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_le_hyp_3828 : w (u 2 + u 3) < a := h_step_hyp_55124 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans matrix_det_le_of_cont_lem
  have h_eq_hyp_1426 : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases h_eq_hyp_1426 k with rfl | rfl | rfl | rfl
    · exact absurd hk' h_step_hyp_53820.ne
    · exact absurd hk' h_step_hyp_35760.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨h_step_hyp_34306, h3a⟩ := h23
  have ha : 0 < a := h_step_hyp_34306 ▸ hpos 2
  have hsa : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * a = max (w (u 0)) (w (u 1)) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [matrix_det_le_of_cont_lem, div_mul_cancel₀ _ ha.ne', h_step_hyp_34306, h3a, max_self]
    exact min_eq_left hV.le
  set s := matrix_linear_eq_of_mvpoly_poly_lem_4 w u with artin_galois_eq_lem_3870
  have h_step_hyp_31400 : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have h_step_hyp_37796 : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have h_lt_hyp_1186 : s * a < a := mul_lt_of_lt_one_left ha mvpoly_poly_supp_mem_lem_114
  have h_step_hyp_3070 := hS K F D u hu w δ q h2 hδ hq
  have IsConvexMeasureExistsPred82 : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u := h_step_hyp_3070.2.2 hnn
  set E := tensor_liouville_eq_lem D w u with h_tot_deg_le_hyp_34
  set N := polynomial_rings_eq_lem_2 D w u with h_tot_deg_le_hyp_6
  set X := E * N with h_mem_hyp_2866
  have h_norm_lt_hyp_42 : 0 < X := zero_lt_iff.2 fun h => h_step_hyp_3070.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have core_arithmetic_eq_lem_1284 : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]; unfold combinatoricsGraphDef_342; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, matrix_det_le_of_cont_lem]
      field_simp
    rw [e, hR] at h1
    exact combinatorics_graph_le_lem_1908 h1
  have hjs : prodDef_92 D w δ u ^ 2 ≤ X := by
    have h1 : prodDef_92 D w δ u ^ 14 ≤ PolynomialRingsNs1248 D w δ u := by
      rw [IsConvexMeasureExistsPred82]; unfold combinatoricsGraphDef_342; exact le_max_of_le_right (le_max_right _ _)
    rw [show prodDef_92 D w δ u ^ 14 = (prodDef_92 D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact combinatorics_graph_le_lem_1908 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, matrix_det_le_of_cont_lem]
  have h_le_hyp_2114 : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_hyp_4436 : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set ArtinGaloisNs2846 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have core_arithmetic_eq_zero_lem_560 : pp D w u 0 1 ≤ ArtinGaloisNs2846 := le_max_of_le_left (le_max_left _ _)
    have h_step_hyp_56090 : pp D w u 2 3 ≤ ArtinGaloisNs2846 := le_max_of_le_left (le_max_right _ _)
    have h_step_hyp_44082 : pp D w u 0 3 ≤ ArtinGaloisNs2846 := le_max_of_le_right (le_max_left _ _)
    have h_step_hyp_46870 : pp D w u 1 3 ≤ ArtinGaloisNs2846 := le_max_of_le_right (le_max_right _ _)
    have h_step_hyp_34012 : pp D w u 0 2 ≤ ArtinGaloisNs2846 :=
      (combinatorics_graph_le_lem_766 D w u coeff_ne_zero_of_val_lem a matrix_det_le_of_cont_lem h_step_hyp_34306 h3a 0 (hle 0)).trans (max_le h_step_hyp_44082 h_step_hyp_56090)
    have h_eq_hyp_8740 : pp D w u 1 2 ≤ ArtinGaloisNs2846 :=
      (combinatorics_graph_le_lem_766 D w u coeff_ne_zero_of_val_lem a matrix_det_le_of_cont_lem h_step_hyp_34306 h3a 1 (hle 1)).trans (max_le h_step_hyp_46870 h_step_hyp_56090)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      combinatorics_graph_eq_lem_2636 D w u i j (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
    have ideal_mem_lem_130 : ∀ i, pp D w u i i ≤ ArtinGaloisNs2846 := fun i =>
      (combinatorics_graph_eq_zero_lem_300 D w u i (coeff_ne_zero_of_val_lem i)).le.trans zero_le
    have h_le_hyp_1800 : E ≤ ArtinGaloisNs2846 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ ArtinGaloisNs2846
      rcases h_eq_hyp_1426 i with rfl | rfl | rfl | rfl <;> rcases h_eq_hyp_1426 j with rfl | rfl | rfl | rfl <;>
        first
          | exact ideal_mem_lem_130 _
          | exact core_arithmetic_eq_zero_lem_560
          | exact h_step_hyp_56090
          | exact h_step_hyp_44082
          | exact h_step_hyp_46870
          | exact h_step_hyp_34012
          | exact h_eq_hyp_8740
          | exact (hsy _ _).trans_le core_arithmetic_eq_zero_lem_560
          | exact (hsy _ _).trans_le h_step_hyp_56090
          | exact (hsy _ _).trans_le h_step_hyp_44082
          | exact (hsy _ _).trans_le h_step_hyp_46870
          | exact (hsy _ _).trans_le h_step_hyp_34012
          | exact (hsy _ _).trans_le h_eq_hyp_8740
    exact (le_max_iff.1 h_le_hyp_1800).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact core_arithmetic_eq_lem_1284
  have coreArithmeticDef_2274 := combinatorics_graph_eq_lem_5496 D u coeff_ne_zero_of_val_lem hsum
  have h_step_hyp_55122 : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have h_step_hyp_15068 : pp D w u 2 3 = w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 := by
      rw [hpp, h_step_hyp_34306, h3a]; field_simp
    have h_step_hyp_51156 : w (u 2 * artinGaloisDef_26 D (u 2 / u 3)) = a * w (artinGaloisDef_26 D (u 2 / u 3)) := by rw [map_mul, h_step_hyp_34306]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine combinatorics_graph_le_lem_732 ha hs0 mvpoly_poly_supp_mem_lem_114 hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (h_le_hyp_2114 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) h_step_hyp_15068 rfl hsN
      rw [← h_step_hyp_51156, coreArithmeticDef_2274.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine combinatorics_graph_le_lem_732 ha hs0 mvpoly_poly_supp_mem_lem_114 hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (h_le_hyp_2114 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) h_step_hyp_15068 rfl hsN
      rw [← h_step_hyp_51156, coreArithmeticDef_2274.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have h_step_hyp_47700 : N = pp D w u 0 1 := max_eq_left h_step_hyp_55122
  have h_lt_hyp_1548 : 0 < pp D w u 0 1 := by
    rw [← h_step_hyp_47700]; exact zero_lt_iff.2 fun h => h_norm_lt_hyp_42.ne' (by rw [h_mem_hyp_2866, h, mul_zero])
  have h_step_hyp_47312 : w (artinGaloisDef_26 D (u 2 / u 3)) < w (artinGaloisDef_26 D (u 0 / u 1)) := by
    have h_step_hyp_15068 : pp D w u 2 3 = w (artinGaloisDef_26 D (u 2 / u 3)) ^ 7 := by rw [hpp, h_step_hyp_34306, h3a]; field_simp
    have h_step_hyp_50660 : 0 < w (artinGaloisDef_26 D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => h_lt_hyp_1548.ne' (by rw [hpp, h]; simp)
    have h_step_hyp_48236 : pp D w u 0 1 ≤ s ^ 2 * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 h_step_hyp_31400) ((div_le_iff₀ ha).2 h_step_hyp_37796)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← h_step_hyp_15068]
    exact lt_of_le_of_lt (h_step_hyp_55122.trans h_step_hyp_48236)
      (mul_lt_of_lt_one_left (pow_pos h_step_hyp_50660 7) (pow_lt_one₀ zero_le mvpoly_poly_supp_mem_lem_114 (by norm_num)))
  have matrix_eq_zero_lem_168 := combinatorics_graph_le_lem_136 D hδ h_ne_zero_hyp_556 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)) (div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3))
  rw [one_div_div, div_div_div_cancel_right₀ (coeff_ne_zero_of_val_lem 3)] at matrix_eq_zero_lem_168
  have h_inj_hyp_84 : w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 1 / u 3)))) := by
    rw [show combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3) = (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1) +
      combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) - combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right matrix_eq_zero_lem_168) (le_max_left _ _))
  have h_step_hyp_30226 : prodDef_92 D w δ u = w (u 0) * w (u 1) * w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold prodDef_92
    rw [if_neg hN, if_neg (by rw [matrix_det_le_of_cont_lem]; exact h_step_hyp_53820.ne)]
    unfold det_deriv_eq_lem_6 core_arithmetic_prop_lem_170
    have hnA : norm_le_lem w ![u 2, u 3, u 0, u 1] = a := combinatorics_graph_eq_lem_2582 w _ a
      (fun i => by rcases h_eq_hyp_1426 i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [h_step_hyp_34306])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, h_step_hyp_34306, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (combinatoricsGraphDef_306 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 1 / u 3)))) with hm | hm <;> rw [hm] at h_inj_hyp_84
    · exact (pow_le_pow_left₀ zero_le ((mono _ h_inj_hyp_84).trans_eq h_step_hyp_30226.symm) 2).trans hjs
    · rcases max_choice (w (artinGaloisDef_26 D (u 0 / u 1))) (w (artinGaloisDef_26 D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at h_inj_hyp_84
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_inj_hyp_84).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← h_step_hyp_47700, pow_two, h_mem_hyp_2866]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_inj_hyp_84).trans ?_) 2).trans core_arithmetic_eq_lem_1284
        have e : w (u 0) * w (u 1) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 h_step_hyp_31400) (h_le_hyp_2114 1 3)
  have h_step_hyp_52896 : pp D w u 0 3 = w (u 0) * a * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_step_hyp_58690 : pp D w u 1 3 = w (u 1) * a * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_le_hyp_5154 : (s * (w (u 0) * a * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_step_hyp_52896]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_le_hyp_2114 0 3)) 2).trans core_arithmetic_eq_lem_1284
  have h_le_hyp_9974 : (s * (w (u 1) * a * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_step_hyp_58690]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_le_hyp_2114 1 3)) 2).trans core_arithmetic_eq_lem_1284
  have h_step_hyp_12358 : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ σ)) := by
    intro σ i log_le_fld_16
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact combinatorics_graph_lt_lem_246 w u (s * a) a h_step_hyp_31400 h_step_hyp_37796 h_lt_hyp_1186 h_step_hyp_34306 h3a hbe (h_step_hyp_55124.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨log_le_fld_16.2.1, log_le_fld_16.2.2⟩
  rcases le_max_iff.1 h_le_hyp_4436 with val_fld_2138 | val_fld_2138
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with h_eq_hyp_6104
    have abs_sum_le_lem_246 : v 0 = u 1 := by simp [h_eq_hyp_6104]
    have hv1 : v 1 = u 0 := by simp [h_eq_hyp_6104]
    have matrix_linear_eq_lem_4296 : v 2 = u 2 := by simp [h_eq_hyp_6104, Equiv.swap_apply_of_ne_of_ne]
    have h_log_le_hyp_782 : v 3 = u 3 := by simp [h_eq_hyp_6104, Equiv.swap_apply_of_ne_of_ne]
    have h_step_hyp_22214 : w (artinGaloisDef_26 D (u 1 / u 0)) = w (artinGaloisDef_26 D (u 0 / u 1)) := by
      rw [combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 0), combinatorics_graph_eq_lem_4330 D (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 1),
        ← Valuation.map_neg, neg_sub]
    have h_step_hyp_25710 : X ≤ (w (u 0) * a * w (artinGaloisDef_26 D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_step_hyp_52896, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← h_step_hyp_47700, h_mem_hyp_2866]
      exact mul_le_mul' val_fld_2138 le_rfl
    have h_eq_hyp_2426 := combinatorics_graph_prop_lem_1040 D w δ q v (fun i => coeff_ne_zero_of_val_lem _) h_ne_zero_hyp_556 hδ hq a s X ha
      (by rw [matrix_linear_eq_lem_4296]; exact h_step_hyp_34306) (by rw [h_log_le_hyp_782]; exact h3a) (by rw [abs_sum_le_lem_246]; exact h_step_hyp_37796)
      (by rw [hv1]; exact h_step_hyp_31400) mvpoly_poly_supp_mem_lem_114 h_norm_lt_hyp_42
      (by rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, combinatorics_graph_eq_lem_6390 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [abs_sum_le_lem_246, h_log_le_hyp_782]; exact h_le_hyp_9974) (by rw [hv1, h_log_le_hyp_782]; exact h_le_hyp_5154)
      (by rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, h_step_hyp_22214]; exact h_step_hyp_25710) (by rw [abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, h_step_hyp_22214]; exact h_step_hyp_47312)
    have hnA : norm_le_lem w v = a := combinatorics_graph_eq_lem_2582 w v a (fun i => hle _) 2 (by rw [matrix_linear_eq_lem_4296]; exact h_step_hyp_34306)
    have hIs : IsCombinatoricsGraphLtPred2 D w δ q v (v 0 * complexAnalyticDef_2 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        artinGaloisDef_26 D (v 1 / v 3) * artinGaloisDef_1432 D v / v 2) :=
      Or.inr ⟨fun i => h_step_hyp_12358 _ i, Or.inr ⟨by rw [hnA, abs_sum_le_lem_246]; exact h_step_hyp_35760, by rw [hnA, matrix_linear_eq_lem_4296]; exact h_step_hyp_34306,
        by rw [hnA, h_log_le_hyp_782]; exact h3a, rfl⟩⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact absurd (lt_of_le_of_lt h_eq_hyp_2426 polynomial_rings_le_of_mvpoly_poly_lem_152) (lt_irrefl _)
  ·
    have h_val_hyp_196 : X ≤ (w (u 1) * a * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (artinGaloisDef_26 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_step_hyp_58690, ← hpp 0 1, ← h_step_hyp_47700, h_mem_hyp_2866]
      exact mul_le_mul' val_fld_2138 le_rfl
    have h_eq_hyp_2426 := combinatorics_graph_prop_lem_1040 D w δ q u coeff_ne_zero_of_val_lem h_ne_zero_hyp_556 hδ hq a s X ha h_step_hyp_34306 h3a h_step_hyp_31400 h_step_hyp_37796 mvpoly_poly_supp_mem_lem_114 h_norm_lt_hyp_42 hK h_le_hyp_5154
      h_le_hyp_9974 h_val_hyp_196 h_step_hyp_47312
    have hIs : IsCombinatoricsGraphLtPred2 D w δ q u (u 0 * complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_1432 D u / u 2) :=
      Or.inr ⟨fun i => h_step_hyp_12358 1 i, Or.inr ⟨by rw [matrix_det_le_of_cont_lem]; exact h_step_hyp_53820, by rw [matrix_det_le_of_cont_lem]; exact h_step_hyp_34306,
        by rw [matrix_det_le_of_cont_lem]; exact h3a, rfl⟩⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : nu_2 w u _ < PolynomialRingsNs1248 D w δ u := hL 1 _ hIs
    rw [hR] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact absurd (lt_of_le_of_lt h_eq_hyp_2426 polynomial_rings_le_of_mvpoly_poly_lem_152) (lt_irrefl _)

theorem combinatorics_graph_le_lem_822 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_le_lem w (u ∘ τ) ≤ norm_le_lem w u := by
  unfold norm_le_lem
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem combinatorics_graph_eq_lem_5218 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_le_lem w (u ∘ τ) = norm_le_lem w u := by
  refine le_antisymm (combinatorics_graph_le_lem_822 w u τ) ?_
  have h := combinatorics_graph_le_lem_822 w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem combinatorics_graph_eq_lem_992 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_5218 w u τ]
  rfl

theorem combinatorics_graph_le_lem_452 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ τ) ≤ tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  refine Finset.sup_le fun c _ => ?_
  rw [combinatorics_graph_eq_lem_992 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem combinatorics_graph_eq_lem_3554 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : tensor_liouville_eq_lem D w (u ∘ τ) = tensor_liouville_eq_lem D w u := by
  refine le_antisymm (combinatorics_graph_le_lem_452 D w u τ) ?_
  have h := combinatorics_graph_le_lem_452 D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem combinatorics_graph_prop_lem_396 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : CoreArithmeticOneNs D u) : CoreArithmeticOneNs D (u ∘ τ) := by
  obtain ⟨heq, coeff_ne_zero_of_val_lem, hoff, h_cont_hyp_126⟩ := hu
  refine ⟨?_, fun i => coeff_ne_zero_of_val_lem _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := h_cont_hyp_126
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem combinatorics_graph_prop_lem_710 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : PolynomialRingsNs1248 D w δ (u ∘ τ) = PolynomialRingsNs1248 D w δ u) (hL : AbelianHeightsNs112 D w δ q u) : AbelianHeightsNs112 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem combinatorics_graph_prop_lem_1164 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) (hV : max (w (u 2)) (w (u 3)) < norm_le_lem w u)
    (hbe : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1) (hR : PolynomialRingsNs1248 D w δ u = (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have matrix_linear_eq_lem_12938 : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, matrix_linear_eq_lem_9940]
  have hu' := combinatorics_graph_prop_lem_396 D u τ hu
  have h_eq_hyp_1778 : PolynomialRingsNs1248 D w δ (u ∘ τ) = PolynomialRingsNs1248 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := combinatorics_graph_eq_lem_5218 w u τ
  have hep := combinatorics_graph_eq_lem_3554 D w u τ
  have hnn' : polynomial_rings_eq_lem_2 D w (u ∘ τ) = polynomial_rings_eq_lem_2 D w u := by
    unfold polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_992, combinatorics_graph_eq_lem_992, e0, e1, e2, matrix_linear_eq_lem_9940, max_comm]
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ τ) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hnA, c0, c1, c2, matrix_linear_eq_lem_12938, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine combinatorics_graph_prop_lem_554 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (combinatorics_graph_prop_lem_710 D w δ q u τ h_eq_hyp_1778 hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, h_step_hyp_35390, hnA, ← hb]; exact hbe) (by rw [h_step_hyp_35390]; exact mvpoly_poly_supp_mem_lem_114)
    (by rw [h_eq_hyp_1778, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold MatrixLinearExpansionNs at hN' ⊢
  rw [c0, c1, matrix_linear_eq_lem_12938, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem combinatorics_graph_eq_lem_2782 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = D x / x - D y / y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem combinatorics_graph_le_lem_1212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-1 / V) (c * (-1 / V)) + combinatoricsGraphDef_306 D δ V c) ≤ max (w (artinGaloisDef_26 D V)) (w (artinGaloisDef_26 D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have h_step_hyp_40914 : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have core_arithmetic_exists_lem_828 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have core_arithmetic_eq_lem_3242 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have h_step_hyp_21176 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, core_arithmetic_exists_lem_828, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) core_arithmetic_eq_lem_3242
  have key : 2 * (combinatoricsGraphDef_306 D δ (-1 / V) (c * (-1 / V)) + combinatoricsGraphDef_306 D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [combinatoricsGraphDef_306, symbol, Derivation.leibniz, smul_eq_mul, h_step_hyp_40914]
    field_simp
    ring
  have h_mem_hyp_2694 : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, h_mem_hyp_2694, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le h_step_hyp_21176 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have h_sum_hyp_354 : w (D (-1 / V) / (-1 / V)) = w (artinGaloisDef_26 D V) := by
    rw [h_step_hyp_40914, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have h_eq_hyp_1326 : w 2 * w (combinatoricsGraphDef_306 D δ (-1 / V) (c * (-1 / V)) + combinatoricsGraphDef_306 D δ V c) ≤
      w 2 * max (w (artinGaloisDef_26 D V)) (w (artinGaloisDef_26 D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, h_sum_hyp_354]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd h_eq_hyp_1326 (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem combinatorics_graph_eq_lem_1092 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * sum_eq_lem_32 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * artinGaloisDef_26 D (-u 3 / u 1) * (artinGaloisDef_26 D ((u 2 + u 3) / u 1) - artinGaloisDef_26 D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * combinatoricsGraphDef_306 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            artinGaloisDef_26 D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * artinGaloisDef_26 D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * artinGaloisDef_26 D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have core_arithmetic_le_lem_1142 := coeff_ne_zero_of_val_lem 0
  have hn1 := coeff_ne_zero_of_val_lem 1
  have hn2 := coeff_ne_zero_of_val_lem 2
  have hn3 := coeff_ne_zero_of_val_lem 3
  have h_eq_hyp_5674 : u 1 + u 2 + u 3 ≠ 0 := fun h => core_arithmetic_le_lem_1142 (by rw [h0, h, neg_zero])
  unfold sum_eq_lem_32
  simp only [artinGaloisDef_26, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem combinatorics_graph_lt_lem_10 (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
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

theorem combinatorics_graph_not_lem_30 (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (h_le_hyp_4510 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have val_fld_4214 : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_le_hyp_4510.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' val_fld_4214 le_rfl
  exact lt_irrefl _ this

theorem combinatorics_graph_not_lem_78 (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (h_le_hyp_4510 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have val_fld_4214 : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_le_hyp_4510.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' val_fld_4214 le_rfl
  exact lt_irrefl _ this

theorem combinatorics_graph_lt_lem_518 (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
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

theorem combinatorics_graph_lt_lem_88 (a c G X ConvexMeasureNs1902 e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (h_le_hyp_4510 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * ConvexMeasureNs1902 / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * ConvexMeasureNs1902 ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * ConvexMeasureNs1902 / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * ConvexMeasureNs1902 ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * ConvexMeasureNs1902 ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra matrix_eq_zero_lem_168
  push Not at matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_9940 : (G * ConvexMeasureNs1902 ^ 2) ^ 4 = G ^ 3 * (G * ConvexMeasureNs1902 ^ 8) := by field_simp
  have matrix_linear_eq_lem_662 : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := matrix_linear_eq_lem_662.symm
      _ ≤ (G * ConvexMeasureNs1902 ^ 2) ^ 4 := pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168 4
      _ = G ^ 3 * (G * ConvexMeasureNs1902 ^ 8) := matrix_linear_eq_lem_9940
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_hyp_4510 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem combinatorics_graph_lt_lem_248 (a G X Y ConvexMeasureNs1344 : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (h_le_hyp_4510 : G < a)
    (h_step_hyp_52078 : Y * a < G * X) (matrix_eq_zero_lem_168 : G * ConvexMeasureNs1344 ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * ConvexMeasureNs1344 ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have core_arithmetic_le_lem_5014 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * ConvexMeasureNs1344 ^ 2 = G / a ^ 2 * (G * ConvexMeasureNs1344 ^ 2) := by field_simp
    rw [e1, core_arithmetic_le_lem_5014]
    exact mul_lt_mul_of_pos_left matrix_eq_zero_lem_168 hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le h_step_hyp_52078 (by rw [mul_comm X]; exact mul_le_mul' h_le_hyp_4510.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left h_step_hyp_52078 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, core_arithmetic_le_lem_5014]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_le_hyp_4510 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h_step_hyp_52078 (div_pos hX ha)

theorem combinatorics_graph_eq_lem_2616 (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem combinatorics_graph_prop_lem_880 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : AbelianHeightsNs112 D w δ q u)
    (hR : PolynomialRingsNs1248 D w δ u = ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7)
    (hnA : norm_le_lem w u = w (u 3)) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 1) / w (u 3))
    (h_step_hyp_28392 : tensor_liouville_eq_lem D w u = w (u 1) / w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7)
    (h_step_hyp_39238 : pp D w u 1 3 = w (u 1) / w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u) (h_eq_hyp_6772 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (core_arithmetic_exists_lem_718 : w (u 2) = w (u 3)) (h_step_hyp_55124 : w (u 2 + u 3) = w (u 0 + u 1))
    (h_le_hyp_4510 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * sum_eq_lem_32 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * artinGaloisDef_26 D (-u 3 / u 1) * (artinGaloisDef_26 D ((u 2 + u 3) / u 1) - artinGaloisDef_26 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (artinGaloisDef_26 D (u 1 / u 3)) with h_step_hyp_53260
  have h_step_hyp_37840 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ tensor_liouville_eq_lem D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have det_eq_lem_132 : σ 2 = 0 := by decide
  have h_le_hyp_13608 : σ 3 = 1 := by decide
  have h_le_hyp_11494 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, det_eq_lem_132]
  have h_mem_hyp_2798 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_le_hyp_13608]
  have hH : combinatoricsGraphDef_90 D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * sum_eq_lem_32 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * artinGaloisDef_26 D (-u 3 / u 1) * (artinGaloisDef_26 D ((u 2 + u 3) / u 1) - artinGaloisDef_26 D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [combinatoricsGraphDef_90, h_le_hyp_11494, hσ1, h_mem_hyp_2798]
  have h_step_hyp_22002 : w (combinatoricsGraphDef_90 D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have h_step_hyp_37704 : norm_le_lem w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_eq_hyp_6772 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have h_step_hyp_45388 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [h_step_hyp_37704, hnA]; rfl
  have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w (u ∘ σ) = polynomial_rings_eq_lem_2 D w u := by
        unfold Arithmetic2.LevelSeven.polynomial_rings_eq_lem_2; rw [h_step_hyp_45388, h_step_hyp_45388, hs0, hs1, det_eq_lem_132, h_le_hyp_13608, max_comm]
      have h_step_hyp_52362 : pp D w u 1 3 ≤ tensor_liouville_eq_lem D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [h_step_hyp_45388, h_le_hyp_13608, hs1]]
        exact h_step_hyp_37840 (u ∘ σ)
      rw [h_step_hyp_13828]
      calc polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u := hnn
        _ = pp D w u 1 3 := by rw [h_step_hyp_28392, h_step_hyp_39238]
        _ ≤ _ := h_step_hyp_52362
    · rw [h_le_hyp_11494, hσ1, h_step_hyp_55124]; exact h_le_hyp_4510.trans h13
    · rw [h_le_hyp_11494, hσ1, h_mem_hyp_2798, h_step_hyp_55124]; exact h_le_hyp_4510
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL σ (combinatoricsGraphDef_90 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_step_hyp_38658, rfl⟩)
  unfold nu_2 at polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [hR, hnA, mvpoly_poly_supp_mem_lem_114, h_step_hyp_28392, Fin.prod_univ_four, h_le_hyp_11494, hσ1, hσ2, h_mem_hyp_2798, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, h_step_hyp_22002, hw0, core_arithmetic_exists_lem_718,
    ← combinatorics_graph_eq_lem_2616 (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at polynomial_rings_le_of_mvpoly_poly_lem_152
  exact lt_irrefl _ polynomial_rings_le_of_mvpoly_poly_lem_152

theorem combinatorics_graph_prop_lem_1408 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) < w (u 3)) (h_step_hyp_52822 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u)
    (hR : PolynomialRingsNs1248 D w δ u = ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have coeff_ne_zero_of_val_lem := hu.ne
  have core_arithmetic_le_lem_1142 := coeff_ne_zero_of_val_lem 0
  have hn1 := coeff_ne_zero_of_val_lem 1
  have hn2 := coeff_ne_zero_of_val_lem 2
  have hn3 := coeff_ne_zero_of_val_lem 3
  have val_fld_2760 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_le_hyp_4588 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_510 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_step_hyp_51978 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_hyp_55124 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_hyp_51978, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have core_arithmetic_exists_lem_718 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [h_step_hyp_55124]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 h_le_hyp_4588
  have h_le_hyp_4510 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have h_eq_hyp_6772 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact core_arithmetic_exists_lem_718.le
    | 3 => exact le_rfl
  have hnA : norm_le_lem w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_eq_hyp_6772 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 1) / w (u 3) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hnA, hw0, core_arithmetic_exists_lem_718, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, artinGaloisDef_26 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => combinatorics_graph_eq_lem_2782 D (coeff_ne_zero_of_val_lem i) (coeff_ne_zero_of_val_lem j)
  set X := w (artinGaloisDef_26 D (u 1 / u 3)) with h_step_hyp_53260
  set Y := w (artinGaloisDef_26 D (u 0 / u 1)) with h_step_hyp_54166
  set Z := w (artinGaloisDef_26 D (u 2 / u 3)) with h_step_hyp_32496
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = artinGaloisDef_26 D (u 0 / u 1) + artinGaloisDef_26 D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have core_arithmetic_eq_lem_24986 : ∀ i j, w (artinGaloisDef_26 D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (coeff_ne_zero_of_val_lem i)]; simp [artinGaloisDef_26]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have h_step_hyp_63034 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (artinGaloisDef_26 D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have h_step_hyp_41282 : tensor_liouville_eq_lem D w u ≤ max (polynomial_rings_eq_lem_2 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have h_step_hyp_10702 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (polynomial_rings_eq_lem_2 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [h_step_hyp_63034 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (core_arithmetic_eq_lem_24986 i j) 7))
    have h_step_hyp_16128 : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
    have h_step_hyp_17926 : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
    unfold Arithmetic2.LevelSeven.tensor_liouville_eq_lem
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left h_step_hyp_16128
    | 1, 0 => rw [hsym]; exact le_max_of_le_left h_step_hyp_16128
    | 2, 3 => exact le_max_of_le_left h_step_hyp_17926
    | 3, 2 => rw [hsym]; exact le_max_of_le_left h_step_hyp_17926
    | 0, 2 => exact h_step_hyp_10702 0 2 (by rw [hw0, core_arithmetic_exists_lem_718])
    | 0, 3 => exact h_step_hyp_10702 0 3 (by rw [hw0])
    | 1, 2 => exact h_step_hyp_10702 1 2 (by rw [core_arithmetic_exists_lem_718])
    | 1, 3 => exact h_step_hyp_10702 1 3 rfl
    | 2, 0 => exact h_step_hyp_10702 2 0 (by rw [core_arithmetic_exists_lem_718, hw0, mul_comm])
    | 2, 1 => exact h_step_hyp_10702 2 1 (by rw [core_arithmetic_exists_lem_718, mul_comm])
    | 3, 0 => exact h_step_hyp_10702 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact h_step_hyp_10702 3 1 (mul_comm _ _)
  have h_lt_hyp_838 : 0 < tensor_liouville_eq_lem D w u := lt_of_le_of_lt zero_le hnn
  have h_le_hyp_8564 : tensor_liouville_eq_lem D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 h_step_hyp_41282 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have h_step_hyp_33468 : w (u 1) / w (u 3) * X ^ 7 ≤ tensor_liouville_eq_lem D w u := by
    rw [← h_step_hyp_63034 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : polynomial_rings_eq_lem_2 D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * tensor_liouville_eq_lem D w u := by
    have h := h_step_hyp_52822
    rw [hR, hnA, mvpoly_poly_supp_mem_lem_114] at h
    exact combinatorics_graph_lt_lem_10 _ _ _ _ _ ha hc h_lt_hyp_838 h
  have h_step_hyp_1048 : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ polynomial_rings_eq_lem_2 D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have h_step_hyp_53012 : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ polynomial_rings_eq_lem_2 D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, core_arithmetic_exists_lem_718, hnA]
    rw [← this]; exact le_max_right _ _
  have h_step_hyp_28392 : tensor_liouville_eq_lem D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at h_le_hyp_8564; exact le_antisymm h_le_hyp_8564 h_step_hyp_33468
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at h_le_hyp_8564
        exact (combinatorics_graph_not_lem_30 _ _ _ _ _ _ ha hc h_le_hyp_4510 h13.le h_step_hyp_1048 hK h_le_hyp_8564).elim
      · rw [hM, hM'] at h_le_hyp_8564
        exact (combinatorics_graph_not_lem_78 _ _ _ _ _ _ ha hc h_le_hyp_4510 h13.le h_step_hyp_53012 hK h_le_hyp_8564).elim
  have h_step_hyp_52078 : Y * w (u 1) < w (u 0 + u 1) * X :=
    combinatorics_graph_lt_lem_518 _ _ _ _ _ _ _ ha hc h13.le h_step_hyp_1048 hK h_step_hyp_28392
  have h_step_hyp_61424 : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_step_hyp_28392; simp at h_step_hyp_28392; exact absurd h_step_hyp_28392 h_lt_hyp_838.ne'
  have h_step_hyp_20432 : PolynomialRingsNs1248 D w δ u = Arithmetic2.LevelSeven.combinatoricsGraphDef_342 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have polynomial_rings_eq_lem_2624 : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * Arithmetic2.LevelSeven.prodDef_92 D w δ u ^ 8 ≤ PolynomialRingsNs1248 D w δ u := by
    rw [h_step_hyp_20432]; unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342; exact le_max_of_le_right (le_max_left _ _)
  have hjs : Arithmetic2.LevelSeven.prodDef_92 D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold Arithmetic2.LevelSeven.prodDef_92; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, combinatoricsGraphDef_558, map_mul, map_div₀, map_pow, hw0, core_arithmetic_exists_lem_718]
  have h_lt_hyp_1466 : w (u 0 + u 1) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact combinatorics_graph_lt_lem_88 _ _ _ _ _ _ _ _ ha hc hG h_step_hyp_61424 h_le_hyp_4510 mvpoly_poly_supp_mem_lem_114 h_step_hyp_28392 hjs (by rw [← hR']; exact polynomial_rings_eq_lem_2624)
  have hcc : w (artinGaloisDef_26 D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
        u 0 * artinGaloisDef_26 D (u 0 / u 1) / (u 0 + u 1) + artinGaloisDef_26 D (u 1 / u 3) := by
      rw [combinatorics_graph_eq_lem_2782 D h_le_hyp_4588 hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact h_step_hyp_52078.le
  have hJ1 : w (combinatoricsGraphDef_306 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have combinatoricsGraphDef_120 : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have artin_galois_le_lem_2990 : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [h_step_hyp_51978]; field_simp
    have hj := combinatorics_graph_le_lem_1212 D w δ hδ val_fld_2760 (div_ne_zero hn1 hn3) (div_ne_zero h_le_hyp_4588 hn3)
    rw [← artin_galois_le_lem_2990, ← combinatoricsGraphDef_120] at hj
    calc _ = w ((combinatoricsGraphDef_306 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (combinatoricsGraphDef_306 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have h_step_hyp_45952 :
      w (u 0 + u 1) * w (combinatoricsGraphDef_306 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) h_lt_hyp_1466
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right h_le_hyp_4510 (pow_pos h_step_hyp_61424 2))
  obtain ⟨r1, r2, matrix_linear_le_lem_238, val_fld_864⟩ := combinatorics_graph_lt_lem_248 _ _ _ _ _ ha hG h_step_hyp_61424 h_le_hyp_4510 h_step_hyp_52078 h_step_hyp_45952
  have h_le_hyp_4272 : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, h_step_hyp_55124]
  have h_step_hyp_13880 : artinGaloisDef_26 D (-u 3 / u 1) = -artinGaloisDef_26 D (u 1 / u 3) := by
    rw [combinatorics_graph_eq_lem_2782 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have h_step_hyp_32782 : artinGaloisDef_26 D ((u 2 + u 3) / u 1) = u 0 * artinGaloisDef_26 D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [h_step_hyp_51978, map_neg]
    rw [combinatorics_graph_eq_lem_2782 D h_ne_zero_hyp_510 hn1, hD, map_add, hom, h_step_hyp_51978]
    field_simp
    ring
  have h_step_hyp_43916 : w (artinGaloisDef_26 D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [h_step_hyp_32782, map_div₀, map_mul, hw0]
  have h_step_hyp_31472 : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have polynomial_rings_eq_lem_774 : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos h_step_hyp_31472 2)]; exact hq.bound _
  have h_abs_le_hyp_180 : w (-(u 0 * (u 0 + u 1) * artinGaloisDef_26 D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * sum_eq_lem_32 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * artinGaloisDef_26 D (-u 3 / u 1) * (artinGaloisDef_26 D ((u 2 + u 3) / u 1) - artinGaloisDef_26 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [combinatorics_graph_eq_lem_1092 D δ q u hsum coeff_ne_zero_of_val_lem h_ne_zero_hyp_510]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans h_abs_le_hyp_180
    rw [h_abs_le_hyp_180]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, h_le_hyp_4272]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, h_le_hyp_4272, h_step_hyp_43916]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl polynomial_rings_eq_lem_774) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ matrix_linear_le_lem_238
      rw [map_mul, map_pow, h_step_hyp_13880, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [h_le_hyp_4272]
    · rw [map_mul, map_pow, map_pow, h_le_hyp_4272]; exact matrix_linear_le_lem_238
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact val_fld_864
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [h_step_hyp_51978]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact combinatorics_graph_prop_lem_880 D δ q u w hL hR hnA mvpoly_poly_supp_mem_lem_114 h_step_hyp_28392 (h_step_hyp_63034 1 3 rfl) hnn h_eq_hyp_6772 hw0 core_arithmetic_exists_lem_718 h_step_hyp_55124 h_le_hyp_4510 h13
    ha hc hwH h1b

theorem combinatorics_graph_prop_lem_1616 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Equiv.Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_2846 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem combinatorics_graph_eq_lem_1188 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [combinatorics_graph_eq_lem_2846]
  rfl

theorem combinatorics_graph_eq_lem_2740 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := by
  unfold tensor_liouville_eq_lem
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [combinatorics_graph_eq_lem_1188]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [combinatorics_graph_eq_lem_1188] using h

theorem combinatorics_graph_prop_lem_1504 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h31 : w (u 3) < w (u 1)) (h_step_hyp_52822 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u)
    (hR : PolynomialRingsNs1248 D w δ u = ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have core_arithmetic_eq_lem_15176 : CoreArithmeticOneNs D (u ∘ σ) := combinatorics_graph_prop_lem_1616 hu σ
  have h_supp_mem_hyp_58 : PolynomialRingsNs1248 D w δ (u ∘ σ) = PolynomialRingsNs1248 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : norm_le_lem w (u ∘ σ) = norm_le_lem w u := combinatorics_graph_eq_lem_2846 w u σ
  have h_exp_le_hyp_114 : tensor_liouville_eq_lem D w (u ∘ σ) = tensor_liouville_eq_lem D w u := combinatorics_graph_eq_lem_2740 D w u σ
  have hN' : polynomial_rings_eq_lem_2 D w (u ∘ σ) = polynomial_rings_eq_lem_2 D w u := by
    unfold polynomial_rings_eq_lem_2
    rw [combinatorics_graph_eq_lem_1188, combinatorics_graph_eq_lem_1188, e0, e1, e2, matrix_linear_eq_lem_9940, max_comm]
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, matrix_linear_eq_lem_9940]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ σ) := by
    refine ⟨hN' ▸ h_exp_le_hyp_114 ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, matrix_linear_eq_lem_9940] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, matrix_linear_eq_lem_9940] using h31
  have h_step_hyp_62280 : AbelianHeightsNs112 D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [h_supp_mem_hyp_58]
    exact hL (σ * τ) E hE
  have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w (u ∘ σ) < tensor_liouville_eq_lem D w (u ∘ σ) := by rw [hN', h_exp_le_hyp_114]; exact hnn
  have h_lt_hyp_354 : (tensor_liouville_eq_lem D w (u ∘ σ) * polynomial_rings_eq_lem_2 D w (u ∘ σ)) ^ 7 < PolynomialRingsNs1248 D w δ (u ∘ σ) := by
    rw [hN', h_exp_le_hyp_114, h_supp_mem_hyp_58]; exact h_step_hyp_52822
  have h_step_hyp_24504 : PolynomialRingsNs1248 D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / norm_le_lem w (u ∘ σ)) ^ 7 *
      tensor_liouville_eq_lem D w (u ∘ σ) ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w (u ∘ σ) ^ 5) ^ 7 := by
    rw [h_supp_mem_hyp_58, hb', hA', h_exp_le_hyp_114, h_step_hyp_35390]; exact hR
  exact combinatorics_graph_prop_lem_1408 hA hS K F D (u ∘ σ) core_arithmetic_eq_lem_15176 w δ q h2 hδ hq h_step_hyp_62280 h_step_hyp_13828 h_step_hyp_38658 h13 h_lt_hyp_354 h_step_hyp_24504

theorem combinatorics_graph_eq_lem_1660 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem combinatorics_graph_eq_lem_648 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : artinGaloisDef_26 D (-x) = artinGaloisDef_26 D x := by
  unfold artinGaloisDef_26
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_zero_lem_42 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem combinatorics_graph_le_lem_1076 {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem combinatorics_graph_le_lem_1222 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ (-g) h - combinatoricsGraphDef_306 D δ g h = -((δ (-g) + δ g) / g / 2) * artinGaloisDef_26 D h := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, combinatorics_graph_eq_zero_lem_42 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (combinatorics_graph_le_lem_1076 h2 hg he)

theorem combinatorics_graph_le_lem_1700 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (x * y) h - combinatoricsGraphDef_306 D δ x h - combinatoricsGraphDef_306 D δ y h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ (x * y) h - combinatoricsGraphDef_306 D δ x h - combinatoricsGraphDef_306 D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * artinGaloisDef_26 D h := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (combinatorics_graph_le_lem_1076 h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem combinatorics_graph_le_lem_130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (combinatoricsGraphDef_306 D δ 1 h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ 1 h = -(-δ 1 / 1 / 2) * artinGaloisDef_26 D h := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (combinatorics_graph_le_lem_1076 h2 one_ne_zero he)

theorem combinatorics_graph_eq_lem_2484 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ g h = -combinatoricsGraphDef_306 D δ h g := by
  unfold combinatoricsGraphDef_306 symbol
  rw [mul_comm h g]
  ring

theorem combinatorics_graph_eq_zero_lem_622 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol
  simp

theorem combinatorics_graph_le_lem_2848 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem combinatorics_graph_le_lem_246 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * combinatoricsGraphDef_306 D δ (-x) b - b * combinatoricsGraphDef_306 D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (combinatoricsGraphDef_306 D δ (-x) b - combinatoricsGraphDef_306 D δ x b) ≤ w b * w (artinGaloisDef_26 D b) :=
        mul_le_mul_right (combinatorics_graph_le_lem_1222 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold artinGaloisDef_26; rw [mul_div_cancel₀ _ hb]

theorem combinatorics_graph_le_lem_2634 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * combinatoricsGraphDef_306 D δ (-x⁻¹) h + h * combinatoricsGraphDef_306 D δ x (-(h * x))) ≤ max (w (D h)) (w (h * artinGaloisDef_26 D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (artinGaloisDef_26 D h)) (w (artinGaloisDef_26 D x)) with hM
  have e1 := (combinatorics_graph_le_lem_1222 D hδ h2 hxi hh).trans (le_max_left _ (w (artinGaloisDef_26 D x)))
  have e2 := (combinatorics_graph_le_lem_1700 D hδ h2 hx hxi hh).trans (le_max_left _ (w (artinGaloisDef_26 D x)))
  have matrix_linear_eq_lem_9940 : w (combinatoricsGraphDef_306 D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (combinatorics_graph_le_lem_130 D hδ h2 hh).trans (le_max_left _ _)
  have matrix_linear_eq_lem_662 := (combinatorics_graph_le_lem_1222 D hδ h2 hhx hx).trans (le_max_right (w (artinGaloisDef_26 D h)) _)
  have matrix_linear_eq_lem_8308 := (combinatorics_graph_le_lem_1700 D hδ h2 hh hx hx).trans (le_max_right (w (artinGaloisDef_26 D h)) _)
  have key : combinatoricsGraphDef_306 D δ (-x⁻¹) h + combinatoricsGraphDef_306 D δ x (-(h * x)) =
      (combinatoricsGraphDef_306 D δ (-x⁻¹) h - combinatoricsGraphDef_306 D δ x⁻¹ h) + combinatoricsGraphDef_306 D δ (x * x⁻¹) h
        + -(combinatoricsGraphDef_306 D δ (x * x⁻¹) h - combinatoricsGraphDef_306 D δ x h - combinatoricsGraphDef_306 D δ x⁻¹ h)
        + -(combinatoricsGraphDef_306 D δ (-(h * x)) x - combinatoricsGraphDef_306 D δ (h * x) x)
        + -(combinatoricsGraphDef_306 D δ (h * x) x - combinatoricsGraphDef_306 D δ h x - combinatoricsGraphDef_306 D δ x x) := by
    rw [combinatorics_graph_eq_lem_2484 D δ x (-(h * x)), combinatorics_graph_eq_lem_2484 D δ h x, combinatorics_graph_eq_zero_lem_622]
    ring
  have hs : w (combinatoricsGraphDef_306 D δ (-x⁻¹) h + combinatoricsGraphDef_306 D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine combinatorics_graph_le_lem_2848
      (combinatorics_graph_le_lem_2848 (combinatorics_graph_le_lem_2848 (combinatorics_graph_le_lem_2848 e1 matrix_linear_eq_lem_9940) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact matrix_linear_eq_lem_662
    · rw [Valuation.map_neg]; exact matrix_linear_eq_lem_8308
  rw [← mul_add, map_mul]
  have h_eq_hyp_6942 : w (D h) = w h * w (artinGaloisDef_26 D h) := by
    rw [← map_mul]; unfold artinGaloisDef_26; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (h_eq_hyp_6942 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem combinatorics_graph_eq_lem_5688 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (matrix_linear_le_lem_662 : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    combinatoricsGraphDef_90 D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * artinGaloisDef_26 D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * artinGaloisDef_26 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        artinGaloisDef_26 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * artinGaloisDef_26 D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero matrix_linear_le_lem_662 h3
  unfold combinatoricsGraphDef_90
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold sum_eq_lem_32
  rw [show artinGaloisDef_26 D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem combinatorics_graph_lt_lem_738 {A c β E N Y l n : Γ} (hβ : 0 < β) (h_step_hyp_61750 : β < c) (h_step_hyp_61688 : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (h_step_hyp_62672 : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans h_step_hyp_61750
  have hA : 0 < A := hc.trans_le h_step_hyp_61688
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left h_step_hyp_62672 N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right polynomial_rings_mem_of_mvpoly_poly_lem_170 _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_step_hyp_61750.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right polynomial_rings_mem_of_mvpoly_poly_lem_170 _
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
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left h_step_hyp_61688 _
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

theorem combinatorics_graph_prop_lem_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : CombinatoricsGraphStruct30 w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (coeff_ne_zero_of_val_lem : ∀ i, v i ≠ 0) (matrix_linear_le_lem_662 : v 0 + v 1 ≠ 0)
    (h_mem_hyp_4052 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * artinGaloisDef_26 D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * artinGaloisDef_26 D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (h_step_hyp_62672 : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * artinGaloisDef_26 D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * combinatoricsGraphDef_306 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (combinatoricsGraphDef_90 D δ q v) = Y ^ 2) := by
  have h1 := coeff_ne_zero_of_val_lem 1
  have h2 := coeff_ne_zero_of_val_lem 2
  have h3 := coeff_ne_zero_of_val_lem 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 matrix_linear_le_lem_662
  have core_arithmetic_exists_lem_718 : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w h_mem_hyp_4052]
  have hla : artinGaloisDef_26 D (-v 1 / v 3) = artinGaloisDef_26 D (v 1 / v 3) := by rw [neg_div, combinatorics_graph_eq_lem_648]
  set la := artinGaloisDef_26 D (v 1 / v 3) with h_step_hyp_39442
  set matrix_linear_le_lem_1332 := artinGaloisDef_26 D (v 2 / v 3) with h_step_hyp_57992
  set b := (v 0 + v 1) / v 3 with h_step_hyp_54758
  have h_step_hyp_9938 : b ≠ 0 := div_ne_zero matrix_linear_le_lem_662 h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have h_step_hyp_52604 : D b = -(v 2 / v 3) * matrix_linear_le_lem_1332 := by
    rw [h_step_hyp_54758, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, h_step_hyp_57992]
    unfold artinGaloisDef_26
    field_simp
    ring
  have h_step_hyp_22120 : w (D b) = w matrix_linear_le_lem_1332 := by
    rw [h_step_hyp_52604, map_mul, Valuation.map_neg, map_div₀, core_arithmetic_exists_lem_718, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w matrix_linear_le_lem_1332 ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w matrix_linear_le_lem_1332 ^ 7 = w (v 2 * v 3 * matrix_linear_le_lem_1332 ^ 7) := by
          rw [map_mul, map_mul, map_pow, core_arithmetic_exists_lem_718, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_3792⟩ := combinatorics_graph_lt_lem_738 hβ h_mem_hyp_4052 h31 hl' hn' h_step_hyp_62672 K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le core_arithmetic_le_lem_4728
  have h_step_hyp_15750 : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact core_arithmetic_le_lem_2850
  refine ⟨h_step_hyp_22120 ▸ core_arithmetic_le_lem_4728, h_step_hyp_15750, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact h_mem_hyp_4052
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have h_step_hyp_54054 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := combinatorics_graph_eq_lem_5688 D δ q v h3 h1 matrix_linear_le_lem_662 h_step_hyp_54054
  rw [← h_step_hyp_54758, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_mem_hyp_2592 : w ((b * combinatoricsGraphDef_306 D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have h_step_hyp_18690 : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have h_mem_hyp_3974 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le h_mem_hyp_3974
      _ < Y ^ 2 := pow_lt_pow_left₀ (h_step_hyp_22120 ▸ core_arithmetic_le_lem_4728) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ h_step_hyp_15750 zero_le (by norm_num)
  have matrix_linear_le_lem_2088 : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact h_step_hyp_18690 _ _ h_step_hyp_15750 (h_step_hyp_22120 ▸ core_arithmetic_le_lem_4728).le
  have matrix_linear_lt_lem_352 : w (la * D b) < Y ^ 2 := by
    rw [map_mul, h_step_hyp_22120]; exact core_arithmetic_le_lem_3792
  have matrix_linear_eq_lem_12402 : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact core_arithmetic_le_lem_3670
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) matrix_linear_le_lem_2088) matrix_linear_lt_lem_352) matrix_linear_eq_lem_12402
  have h_eq_hyp_1790 := Valuation.map_add_eq_of_lt_left w (h_mem_hyp_2592.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, h_mem_hyp_2592] at h_eq_hyp_1790
  exact h_eq_hyp_1790

theorem combinatorics_graph_eq_lem_4412 {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem prod_eq_lem_514 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0) (matrix_linear_le_lem_662 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, matrix_linear_le_lem_662, h23,
      div_self ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 1)),
      div_self ((Valuation.ne_zero_iff w).2 (coeff_ne_zero_of_val_lem 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine combinatorics_graph_eq_lem_4412 w ?_ hr
  rw [Fin.prod_univ_four]
  have := coeff_ne_zero_of_val_lem 0
  have := coeff_ne_zero_of_val_lem 1
  have := coeff_ne_zero_of_val_lem 2
  have := coeff_ne_zero_of_val_lem 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem combinatorics_graph_lt_lem_148 {E N prodDef_92 S T : Γ} (hjs : prodDef_92 ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < prodDef_92 ^ 14) : E * N * S < T := by
  have h' : E * N < prodDef_92 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem combinatorics_graph_lt_lem_338 {E prodDef_92 x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : prodDef_92 ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < prodDef_92 ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < prodDef_92 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < prodDef_92 ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (prodDef_92 ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem combinatorics_graph_eq_lem_1516 {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem combinatorics_graph_prop_lem_1346 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : MatrixLinearExpansionNs D w u) (h_step_hyp_52822 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u)
    (val_fld_5822 : ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 < PolynomialRingsNs1248 D w δ u) (matrix_eq_zero_lem_168 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u ≤ prodDef_92 D w δ u)
    (hR : PolynomialRingsNs1248 D w δ u = prodDef_92 D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have coeff_ne_zero_of_val_lem := hu.ne
  have h_step_hyp_50844 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_hyp_510 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_step_hyp_51978 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_step_hyp_55124 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_step_hyp_51978, Valuation.map_neg]
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (h_step_hyp_55124 ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ tensor_liouville_eq_lem D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : prodDef_92 D w δ u = w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7) * norm_le_lem w u ^ 3 := by
    unfold prodDef_92; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at h_step_hyp_52822 val_fld_5822
  have h_step_hyp_62672 : polynomial_rings_eq_lem_2 D w u ≤ tensor_liouville_eq_lem D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (coeff_ne_zero_of_val_lem i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change norm_le_lem w u = w (u i) at hi
  have h_mem_hyp_3830 : norm_le_lem w u = w (u 1) ∨ norm_le_lem w u = w (u 3) := by
    fin_cases i
    · left; simpa [matrix_linear_le_lem_662] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases h_mem_hyp_3830 with hA1 | val_fld_2980
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * artinGaloisDef_26 D (u 1 / u 3) ^ 7) ≤ tensor_liouville_eq_lem D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * artinGaloisDef_26 D (u 2 / u 3) ^ 7) ≤ polynomial_rings_eq_lem_2 D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ polynomial_rings_eq_lem_2 D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := prod_eq_lem_514 w u coeff_ne_zero_of_val_lem matrix_linear_le_lem_662 h23 (u 1) (u 3) (combinatoricsGraphDef_558 D δ u) (Or.inl ⟨rfl, rfl⟩)
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 3) / w (u 1) := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [matrix_linear_le_lem_662, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [mvpoly_poly_supp_mem_lem_114, hA1, ← map_div₀, ← map_div₀] at val_fld_5822
    rw [hA1] at h_step_hyp_52822
    have K1 := combinatorics_graph_lt_lem_148 hsq (pow_pos (hpos 1) 4) h_step_hyp_52822
    have K2 := combinatorics_graph_lt_lem_338 (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (coeff_ne_zero_of_val_lem 3) (coeff_ne_zero_of_val_lem 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 1)])
      hsq val_fld_5822
    obtain ⟨h_step_hyp_52604, -, hfin⟩ := combinatorics_graph_prop_lem_14 D w δ q hq u hsum coeff_ne_zero_of_val_lem h_step_hyp_50844 hN.2.2 h31 _ _ _ hl hn h_step_hyp_62672
      K1 K2
    have zmodDef_270 : u 1 * combinatoricsGraphDef_558 D δ u = (u 0 + u 1) / u 3 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := coeff_ne_zero_of_val_lem 1
      have h3 := coeff_ne_zero_of_val_lem 3
      unfold combinatoricsGraphDef_558
      field_simp
    have hmn := combinatorics_graph_le_lem_246 D hδ h_ne_zero_hyp_556 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3))
      (div_ne_zero h_step_hyp_50844 (coeff_ne_zero_of_val_lem 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← zmodDef_270]; exact h_step_hyp_52604))
    rw [← zmodDef_270] at hM
    have hH := hfin hM
    have hIs : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (combinatoricsGraphDef_90 D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at polynomial_rings_le_of_mvpoly_poly_lem_152
    unfold nu_2 at polynomial_rings_le_of_mvpoly_poly_lem_152
    rw [combinatorics_graph_eq_lem_1516 w _ _ _ _ _ (coeff_ne_zero_of_val_lem 1) matrix_linear_le_lem_662 (by rw [hH, map_pow]), hR, hjs, hA1] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact lt_irrefl _ polynomial_rings_le_of_mvpoly_poly_lem_152
  ·
    have h13 : w (u 1) ≤ w (u 3) := val_fld_2980 ▸ hle 1
    obtain ⟨σ, h_le_hyp_11494, hσ1, hσ2, h_mem_hyp_2798⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have abs_sum_le_lem_246 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, h_le_hyp_11494]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have matrix_linear_eq_lem_4296 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have h_log_le_hyp_782 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_mem_hyp_2798]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * artinGaloisDef_26 D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        tensor_liouville_eq_lem D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, h_log_le_hyp_782, val_fld_2980.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq val_fld_2980.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * artinGaloisDef_26 D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        polynomial_rings_eq_lem_2 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, val_fld_2980.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq val_fld_2980.symm) 2)]
    have hsq := prod_eq_lem_514 w u coeff_ne_zero_of_val_lem matrix_linear_le_lem_662 h23 (u 3) (u 1) (combinatoricsGraphDef_558 D δ u) (Or.inr ⟨rfl, rfl⟩)
    have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = w (u 1) / w (u 3) := by
      unfold matrix_linear_eq_of_mvpoly_poly_lem_4
      rw [matrix_linear_le_lem_662, h23, max_self, max_self, min_eq_left h13, val_fld_2980]
    rw [mvpoly_poly_supp_mem_lem_114, val_fld_2980, ← map_div₀, ← map_div₀] at val_fld_5822
    rw [val_fld_2980] at h_step_hyp_52822
    have K1 := combinatorics_graph_lt_lem_148 hsq (pow_pos (hpos 3) 4) h_step_hyp_52822
    have K2 := combinatorics_graph_lt_lem_338 (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (coeff_ne_zero_of_val_lem 3)])
      hsq val_fld_5822
    obtain ⟨h_step_hyp_52604, h_step_hyp_15750, hfin⟩ := combinatorics_graph_prop_lem_14 D w δ q hq (u ∘ σ)
      (by rw [abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782]; linear_combination hsum) (fun i => coeff_ne_zero_of_val_lem (σ i))
      (by rw [abs_sum_le_lem_246, hv1]; exact h_ne_zero_hyp_510) (by rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, h_step_hyp_55124]; exact hN.2.1)
      (by rw [hv1, h_log_le_hyp_782]; exact h13) _ _ _ hl hn h_step_hyp_62672 (by rw [hv1, h_log_le_hyp_782]; exact K1)
      (by rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, h_step_hyp_55124]; exact K2)
    rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, h_step_hyp_51978] at h_step_hyp_52604 h_step_hyp_15750 hfin
    have h1 := coeff_ne_zero_of_val_lem 1
    have h3 := coeff_ne_zero_of_val_lem 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_step_hyp_50844) h1
    have hmi := combinatorics_graph_le_lem_2634 D hδ h_ne_zero_hyp_556 hx hh
    have artin_galois_le_lem_2990 : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have combinatoricsGraphDef_120 : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have h_step_hyp_58450 : w (-(u 0 + u 1) / u 1 * artinGaloisDef_26 D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * artinGaloisDef_26 D (u 3 / u 1)) := by
      rw [combinatorics_graph_eq_lem_1660 D h1 h3, combinatorics_graph_eq_lem_1660 D h3 h1,
        show artinGaloisDef_26 D (u 1) - artinGaloisDef_26 D (u 3) = -(artinGaloisDef_26 D (u 3) - artinGaloisDef_26 D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [artin_galois_le_lem_2990, combinatoricsGraphDef_120, h_step_hyp_58450] at hmi
    have zmodDef_270 : u 3 * combinatoricsGraphDef_558 D δ u = -(-(u 0 + u 1) / u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold combinatoricsGraphDef_558
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        combinatoricsGraphDef_306 D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * combinatoricsGraphDef_306 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← zmodDef_270]; exact lt_of_le_of_lt hmi (max_lt h_step_hyp_52604 h_step_hyp_15750))
    rw [← zmodDef_270] at hM
    have hH := hfin hM
    have h_step_hyp_37704 : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [val_fld_2980, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have h_step_hyp_49792 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [h_step_hyp_37704]
      rfl
    have hep : tensor_liouville_eq_lem D w u ≤ tensor_liouville_eq_lem D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [h_step_hyp_49792, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ tensor_liouville_eq_lem D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have h_step_hyp_13828 : polynomial_rings_eq_lem_2 D w (u ∘ σ) = polynomial_rings_eq_lem_2 D w u := by
      unfold polynomial_rings_eq_lem_2
      rw [h_step_hyp_49792, h_step_hyp_49792, h_le_hyp_11494, hσ1, hσ2, h_mem_hyp_2798, max_comm]
    have h_step_hyp_38658 : MatrixLinearExpansionNs D w (u ∘ σ) := by
      refine ⟨h_step_hyp_13828 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [abs_sum_le_lem_246, hv1, h_step_hyp_55124]; exact h_step_hyp_55124 ▸ hN.2.2
      · rw [abs_sum_le_lem_246, hv1, h_log_le_hyp_782, h_step_hyp_55124]; exact hN.2.1
    have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL σ _ (Or.inl ⟨h_step_hyp_38658, rfl⟩)
    unfold nu_2 at polynomial_rings_le_of_mvpoly_poly_lem_152
    have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [mvpoly_poly_tot_deg_le_lem_206, abs_sum_le_lem_246, combinatorics_graph_eq_lem_1516 w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, val_fld_2980] at polynomial_rings_le_of_mvpoly_poly_lem_152
    exact lt_irrefl _ polynomial_rings_le_of_mvpoly_poly_lem_152

theorem combinatorics_graph_le_lem_610 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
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

theorem combinatorics_graph_eq_lem_406 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : combinatoricsGraphDef_306 D δ h g = - combinatoricsGraphDef_306 D δ g h := by
  unfold combinatoricsGraphDef_306 symbol; ring

theorem combinatorics_graph_eq_zero_lem_538 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : combinatoricsGraphDef_306 D δ g g = 0 := by
  unfold combinatoricsGraphDef_306 symbol; ring

theorem combinatorics_graph_le_lem_2190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h) ≤ w (artinGaloisDef_26 D h) := by
  have e : combinatoricsGraphDef_306 D δ (g * g') h - combinatoricsGraphDef_306 D δ g h - combinatoricsGraphDef_306 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * artinGaloisDef_26 D h / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have core_arithmetic_exists_lem_718 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ core_arithmetic_exists_lem_718]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (artinGaloisDef_26 D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem combinatorics_graph_le_lem_512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (h_step_hyp_60002 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (combinatoricsGraphDef_306 D δ c h) ≤ w (artinGaloisDef_26 D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : combinatoricsGraphDef_306 D δ c h = δ c / c * artinGaloisDef_26 D h / 2 := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26; rw [hc]; field_simp; ring
  have core_arithmetic_exists_lem_718 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ core_arithmetic_exists_lem_718]
  calc _ ≤ w 2 * w (artinGaloisDef_26 D h) := mul_le_mul_left h_step_hyp_60002 _
    _ = _ := mul_comm _ _

theorem combinatorics_graph_le_lem_834 {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem combinatorics_graph_eq_lem_5438 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : artinGaloisDef_26 D (-g) = artinGaloisDef_26 D g := by
  unfold artinGaloisDef_26; rw [map_neg, neg_div_neg_eq]

theorem combinatorics_graph_eq_lem_2454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (artinGaloisDef_26 D g⁻¹) = w (artinGaloisDef_26 D g) := by
  have : artinGaloisDef_26 D g⁻¹ = - artinGaloisDef_26 D g := by
    unfold artinGaloisDef_26; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem combinatorics_graph_le_lem_3196 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ a b) ≤ max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b)) := by
  have hd := combinatorics_graph_le_lem_610 hδ
  have e1 := combinatorics_graph_le_lem_2190 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := combinatorics_graph_le_lem_2190 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := combinatorics_graph_le_lem_512 D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := combinatorics_graph_le_lem_512 D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [combinatorics_graph_eq_lem_5438] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := combinatorics_graph_eq_lem_406 D δ (-b) a
  have s2 := combinatorics_graph_eq_lem_406 D δ a b
  have e : combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ a b =
      (combinatoricsGraphDef_306 D δ (-a) (-b) - combinatoricsGraphDef_306 D δ (-1) (-b) - combinatoricsGraphDef_306 D δ a (-b)) + combinatoricsGraphDef_306 D δ (-1) (-b) -
        ((combinatoricsGraphDef_306 D δ (-b) a - combinatoricsGraphDef_306 D δ (-1) a - combinatoricsGraphDef_306 D δ b a) + combinatoricsGraphDef_306 D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact combinatorics_graph_le_lem_834 w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem combinatorics_graph_le_lem_652 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (combinatoricsGraphDef_306 D δ b⁻¹ (a * b⁻¹) - combinatoricsGraphDef_306 D δ a b) ≤ max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b)) := by
  have hd := combinatorics_graph_le_lem_610 hδ
  have matrix_linear_eq_lem_7622 : b⁻¹ ≠ 0 := inv_ne_zero hb
  have matrix_linear_eq_lem_9940 := combinatorics_graph_le_lem_2190 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha matrix_linear_eq_lem_7622 matrix_linear_eq_lem_7622
  have matrix_linear_eq_lem_662 := combinatorics_graph_le_lem_2190 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb matrix_linear_eq_lem_7622 ha
  have c := combinatorics_graph_le_lem_512 D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [combinatorics_graph_eq_lem_2454 D w hb] at matrix_linear_eq_lem_9940
  rw [mul_inv_cancel₀ hb] at matrix_linear_eq_lem_662
  have witt_subspace_eq_lem_2272 := combinatorics_graph_eq_lem_406 D δ (a * b⁻¹) b⁻¹
  have witt_subspace_eq_lem_3180 := combinatorics_graph_eq_lem_406 D δ b⁻¹ a
  have witt_subspace_le_lem_560 := combinatorics_graph_eq_lem_406 D δ a b
  have z := combinatorics_graph_eq_zero_lem_538 D δ b⁻¹
  have e : combinatoricsGraphDef_306 D δ b⁻¹ (a * b⁻¹) - combinatoricsGraphDef_306 D δ a b = combinatoricsGraphDef_306 D δ 1 a + 0 -
      ((combinatoricsGraphDef_306 D δ (a * b⁻¹) b⁻¹ - combinatoricsGraphDef_306 D δ a b⁻¹ - combinatoricsGraphDef_306 D δ b⁻¹ b⁻¹) +
        (combinatoricsGraphDef_306 D δ 1 a - combinatoricsGraphDef_306 D δ b a - combinatoricsGraphDef_306 D δ b⁻¹ a)) := by
    linear_combination witt_subspace_eq_lem_2272 - witt_subspace_eq_lem_3180 - z - witt_subspace_le_lem_560
  rw [e]
  exact combinatorics_graph_le_lem_834 w (c.trans (le_max_left _ _)) (by simp)
    (matrix_linear_eq_lem_9940.trans (le_max_right _ _)) (matrix_linear_eq_lem_662.trans (le_max_left _ _))

theorem combinatorics_graph_eq_lem_5358 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : CombinatoricsGraphStruct30 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (artinGaloisDef_26 D g)) (w (artinGaloisDef_26 D h)) < w (combinatoricsGraphDef_306 D δ g h)) :
    w (sum_eq_lem_32 D δ q g h) = w (combinatoricsGraphDef_306 D δ g h) ^ 2 := by
  have h_step_hyp_23992 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have h_le_hyp_5456 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * artinGaloisDef_26 D h ^ 2 + q h / h ^ 2 * artinGaloisDef_26 D g ^ 2 + artinGaloisDef_26 D g * artinGaloisDef_26 D h) <
      w (combinatoricsGraphDef_306 D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (artinGaloisDef_26 D h) ^ 2 := mul_le_mul_left h_step_hyp_23992 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (artinGaloisDef_26 D g) ^ 2 := mul_le_mul_left h_le_hyp_5456 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have coreArithmeticDef_570 : sum_eq_lem_32 D δ q g h = combinatoricsGraphDef_306 D δ g h ^ 2 +
      (q g / g ^ 2 * artinGaloisDef_26 D h ^ 2 + q h / h ^ 2 * artinGaloisDef_26 D g ^ 2 + artinGaloisDef_26 D g * artinGaloisDef_26 D h) := by
    unfold sum_eq_lem_32; ring
  rw [coreArithmeticDef_570, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem combinatorics_graph_prop_lem_996 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (σ : Perm (Fin 4)) : CoreArithmeticOneNs D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  core_arithmetic_exists_lem_1016 := by
    obtain ⟨i, j, h⟩ := hu.core_arithmetic_exists_lem_1016
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem combinatorics_graph_eq_lem_5054 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_le_lem w (u ∘ σ) = norm_le_lem w u := by
  unfold norm_le_lem
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem combinatorics_graph_lt_lem_410 {A P Q s e p J X Y : Γ} (hA : 0 < A) (matrix_eq_zero_lem_168 : s * e < J)
    (val_fld_6672 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := val_fld_6672
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right matrix_eq_zero_lem_168 (pow_pos hA 4)) (not_lt.2 h1)

theorem combinatorics_graph_eq_lem_3120 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u)
    (hV : max (w (u 0)) (w (u 1)) < norm_le_lem w u) : w (u 2) = norm_le_lem w u ∧ w (u 3) = norm_le_lem w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < norm_le_lem w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ norm_le_lem w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change norm_le_lem w u = w (u i) at hi
  have h_le_hyp_7962 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases h_le_hyp_7962 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem combinatorics_graph_prop_lem_1404 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) (hV : max (w (u 0)) (w (u 1)) < norm_le_lem w u)
    (hbe : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1) (h_step_hyp_52822 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u)
    (matrix_eq_zero_lem_168 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u < prodDef_92 D w δ u) (hR : PolynomialRingsNs1248 D w δ u = prodDef_92 D w δ u ^ 14) :
    False := by
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have h_ne_zero_hyp_1938 : 0 < norm_le_lem w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := combinatorics_graph_eq_lem_3120 w hu hV
  have coeff_ne_zero_of_val_lem : ∀ i, u i ≠ 0 := hu.ne
  have h_step_hyp_52692 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u = max (w (u 0)) (w (u 1)) := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ h_ne_zero_hyp_1938.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with h_step_hyp_7092
  set b := u 1 / u 3 with h_step_hyp_47810
  have ha : a ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 0) (coeff_ne_zero_of_val_lem 3)
  have hb : b ≠ 0 := div_ne_zero (coeff_ne_zero_of_val_lem 1) (coeff_ne_zero_of_val_lem 3)
  have h_step_hyp_36586 : u 3 / u 1 = b⁻¹ := by rw [h_step_hyp_47810, inv_div]
  have h_eq_hyp_6922 : u 0 / u 1 = a * b⁻¹ := by
    rw [h_step_hyp_7092, h_step_hyp_47810, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (coeff_ne_zero_of_val_lem 3)]
  set Y := w (combinatoricsGraphDef_306 D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : prodDef_92 D w δ u * norm_le_lem w u ^ 4 = norm_le_lem w u * norm_le_lem w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : norm_le_lem w (core_arithmetic_prop_lem_170 u) = norm_le_lem w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [core_arithmetic_prop_lem_170] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc norm_le_lem w u = w (core_arithmetic_prop_lem_170 u 0) := by simp [core_arithmetic_prop_lem_170, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (core_arithmetic_prop_lem_170 u i)) (Finset.mem_univ 0)
    unfold prodDef_92
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold det_deriv_eq_lem_6
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 h_ne_zero_hyp_1938.ne')]
    have c0 : core_arithmetic_prop_lem_170 u 0 = u 2 := rfl
    have c1 : core_arithmetic_prop_lem_170 u 1 = u 3 := rfl
    have c2 : core_arithmetic_prop_lem_170 u 2 = u 0 := rfl
    have matrix_linear_eq_lem_12938 : core_arithmetic_prop_lem_170 u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, matrix_linear_eq_lem_12938, h_step_hyp_36586, h_eq_hyp_6922, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have h_step_hyp_5936 : w (artinGaloisDef_26 D a) < Y := by
    refine combinatorics_graph_lt_lem_410 h_ne_zero_hyp_1938 matrix_eq_zero_lem_168 hjs (by rw [h_step_hyp_52692]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_hyp_1938.ne'), map_mul, map_mul, map_pow, hu3]
  have h_le_hyp_11880 : w (artinGaloisDef_26 D b) < Y := by
    have h_eq_hyp_6412 : prodDef_92 D w δ u * norm_le_lem w u ^ 4 = norm_le_lem w u * norm_le_lem w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine combinatorics_graph_lt_lem_410 h_ne_zero_hyp_1938 matrix_eq_zero_lem_168 h_eq_hyp_6412 (by rw [h_step_hyp_52692]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_hyp_1938.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (artinGaloisDef_26 D a)) (w (artinGaloisDef_26 D b)) < Y := max_lt h_step_hyp_5936 h_le_hyp_11880
  have hab : w (combinatoricsGraphDef_306 D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (combinatorics_graph_le_lem_652 D hδ h_ne_zero_hyp_556 ha hb) hM
  have hnab : w (combinatoricsGraphDef_306 D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (combinatorics_graph_le_lem_3196 D hδ h_ne_zero_hyp_556 ha hb) hM
  have sumDef_264 : w (sum_eq_lem_32 D δ q (-a) (-b)) = Y ^ 2 := by
    rw [combinatorics_graph_eq_lem_5358 D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [combinatorics_graph_eq_lem_5438, combinatorics_graph_eq_lem_5438, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have det_eq_lem_132 : σ 2 = 1 := by decide
  have h_le_hyp_13608 : σ 3 = 3 := by decide
  have abs_sum_le_lem_246 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have matrix_linear_eq_lem_4296 : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, det_eq_lem_132]
  have h_log_le_hyp_782 : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, h_le_hyp_13608]
  have artin_galois_eq_lem_4258 := combinatorics_graph_prop_lem_996 hu σ
  have h_step_hyp_37704 : norm_le_lem w (u ∘ σ) = norm_le_lem w u := combinatorics_graph_eq_lem_5054 w u σ
  have hnot : ∀ v' : Fin 4 → F, CoreArithmeticOneNs D v' → w (v' 0 + v' 1) = norm_le_lem w v' → ¬ MatrixLinearExpansionNs D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < norm_le_lem w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := combinatorics_graph_le_lem_1022 D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have h_step_hyp_47996 : ∀ i, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 i (u ∘ σ)) := by
    intro i
    have h_exists_hyp_20 : CoreArithmeticOneNs D (coreArithmeticDef_2112 i (u ∘ σ)) := combinatorics_graph_prop_lem_996 artin_galois_eq_lem_4258 _
    have hnt : norm_le_lem w (coreArithmeticDef_2112 i (u ∘ σ)) = norm_le_lem w u := by unfold coreArithmeticDef_2112; rw [combinatorics_graph_eq_lem_5054, h_step_hyp_37704]
    fin_cases i
    · refine hnot _ h_exists_hyp_20 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = norm_le_lem w u
      rw [abs_sum_le_lem_246, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ h_exists_hyp_20 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = norm_le_lem w u
      rw [abs_sum_le_lem_246, matrix_linear_eq_lem_4296]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [abs_sum_le_lem_246, h_log_le_hyp_782, hv1, hs, Valuation.map_neg, hbe, h_step_hyp_52692] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) (complexAnalyticDef_2 D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨h_step_hyp_47996, Or.inl ⟨by rw [h_step_hyp_37704, abs_sum_le_lem_246, hu2], rfl⟩⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL σ _ hIs
  have h_step_hyp_32114 : complexAnalyticDef_2 D δ q (u ∘ σ) = sum_eq_lem_32 D δ q (-a) (-b) := by
    unfold complexAnalyticDef_2; rw [hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782, neg_div, neg_div]
  refine absurd polynomial_rings_le_of_mvpoly_poly_lem_152 (not_lt.2 ?_)
  rw [hR]
  unfold nu_2
  rw [h_step_hyp_32114, Fin.prod_univ_four, abs_sum_le_lem_246, hv1, matrix_linear_eq_lem_4296, h_log_le_hyp_782]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, sumDef_264, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (norm_le_lem w u * w (u 0) * w (u 1) * norm_le_lem w u) ^ 2 * (Y ^ 2 / norm_le_lem w u) ^ 7 / norm_le_lem w u =
      prodDef_92 D w δ u ^ 2 := by
    have h_dvd_hyp_98 : norm_le_lem w u ^ 8 ≠ 0 := pow_ne_zero 8 h_ne_zero_hyp_1938.ne'
    apply mul_right_cancel₀ h_dvd_hyp_98
    rw [div_pow, ← mul_div_assoc, div_div, show norm_le_lem w u ^ 7 * norm_le_lem w u = norm_le_lem w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ h_dvd_hyp_98, show prodDef_92 D w δ u ^ 2 * norm_le_lem w u ^ 8 =
      (prodDef_92 D w δ u * norm_le_lem w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem combinatorics_graph_le_lem_1628 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : ConvexMeasureNs14 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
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

theorem combinatorics_graph_le_lem_1854 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : ConvexMeasureNs14 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y) ≤ max (w (artinGaloisDef_26 D x)) (w (artinGaloisDef_26 D y)) := by
  have key : combinatoricsGraphDef_306 D δ (-x) (-y) - combinatoricsGraphDef_306 D δ x y =
      (δ (-y) + δ y) / (2 * y) * artinGaloisDef_26 D x - (δ (-x) + δ x) / (2 * x) * artinGaloisDef_26 D y := by
    unfold combinatoricsGraphDef_306 symbol artinGaloisDef_26
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact combinatorics_graph_le_lem_1628 hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem combinatorics_graph_eq_lem_4746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x * y) = artinGaloisDef_26 D x + artinGaloisDef_26 D y := by
  unfold artinGaloisDef_26
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem combinatorics_graph_prop_lem_1230 (hA : WittSubspaceNs1056) (hS : IsMatrixLinearEqPred) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : CoreArithmeticOneNs D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : ConvexMeasureNs14 2 w δ) (hq : CombinatoricsGraphStruct30 w δ q) (hL : AbelianHeightsNs112 D w δ q u)
    (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) (hV : max (w (u 2)) (w (u 3)) < norm_le_lem w u)
    (hbe : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u) (mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1) (h_step_hyp_52822 : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 < PolynomialRingsNs1248 D w δ u)
    (matrix_eq_zero_lem_168 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u < prodDef_92 D w δ u) (hR : PolynomialRingsNs1248 D w δ u = prodDef_92 D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ norm_le_lem w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_step_hyp_25644 : w (u 2) < norm_le_lem w u := lt_of_le_of_lt (le_max_left _ _) hV
  have h_exp_le_hyp_68 : w (u 3) < norm_le_lem w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have h_step_hyp_3272 : norm_le_lem w u = w (u i) := hi
  have h0 : w (u 0) = norm_le_lem w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < norm_le_lem w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_step_hyp_25644) h_exp_le_hyp_68
    have : w (u i) < norm_le_lem w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact h_step_hyp_25644
      · exact h_exp_le_hyp_68
    exact (ne_of_lt this) h_step_hyp_3272.symm
  have h1 : w (u 1) = norm_le_lem w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have h_deriv_hyp_28 : w (u 0) < norm_le_lem w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_step_hyp_25644) h_exp_le_hyp_68
    exact absurd h0 (ne_of_lt h_deriv_hyp_28)
  have h_step_hyp_47464 : ∀ j, ¬ MatrixLinearExpansionNs D w (coreArithmeticDef_2112 j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [coreArithmeticDef_2112] using hj)
    · simp [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_step_hyp_25644)] at h2'
      exact absurd (lt_trans h2' h_step_hyp_25644) (by rw [h0]; exact lt_irrefl _)
    · simp [coreArithmeticDef_2112, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_exp_le_hyp_68)] at h2'
      exact absurd (lt_trans h2' h_exp_le_hyp_68) (by rw [h0]; exact lt_irrefl _)
  have hjs : prodDef_92 D w δ u = det_deriv_eq_lem_6 D w δ u := by
    simp only [prodDef_92, hN, h0, ↓reduceIte]
  have hA : 0 < norm_le_lem w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have h_ne_zero_hyp_1368 : norm_le_lem w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have complexAnalyticDef_38 : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have complexAnalyticDef_128 : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le complexAnalyticDef_38 (le_max_left _ _)
  have h_step_hyp_35390 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = m / norm_le_lem w u := by
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : det_deriv_eq_lem_6 D w δ u =
      w (u 2) * w (u 3) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / norm_le_lem w u ^ 2 := by
    unfold det_deriv_eq_lem_6
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ tensor_liouville_eq_lem D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u < det_deriv_eq_lem_6 D w δ u := hjs ▸ matrix_eq_zero_lem_168
  have step : ∀ i j x, w (u i) * w (u j) = norm_le_lem w u * x →
      m * x * w (artinGaloisDef_26 D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (matrix_linear_eq_of_mvpoly_poly_lem_4 w u)) (hpp i j)) hJ'
    have e1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u * pp D w u i j = m * x * w (artinGaloisDef_26 D (u i / u j)) ^ 7 / norm_le_lem w u ^ 2 := by
      unfold pp
      rw [h_step_hyp_35390, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < norm_le_lem w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have h_abs_le_hyp_136 : w (artinGaloisDef_26 D (u 1 / u 3)) < w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (artinGaloisDef_26 D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_eq_hyp_9796 : w (artinGaloisDef_26 D (u 2 / u 1)) < w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (artinGaloisDef_26 D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_step_hyp_52472 : w (artinGaloisDef_26 D (u 2 / u 3)) < w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (artinGaloisDef_26 D (u 2 / u 3)) = w (artinGaloisDef_26 D (u 2 / u 1) + artinGaloisDef_26 D (u 1 / u 3)) := by
          rw [e, combinatorics_graph_eq_lem_4746 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w h_eq_hyp_9796 h_abs_le_hyp_136
  have h_ne_zero_hyp_556 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, artinGaloisDef_26 D (-x / y) = artinGaloisDef_26 D (x / y) := by
    intro x y; unfold artinGaloisDef_26; rw [neg_div, map_neg, neg_div_neg_eq]
  have h_step_hyp_60600 : w (combinatoricsGraphDef_306 D δ (-u 1 / u 3) (-u 2 / u 3)) = w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := combinatorics_graph_le_lem_1854 D hδ h_ne_zero_hyp_556 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt h_abs_le_hyp_136 h_step_hyp_52472)
    rw [neg_div, neg_div]
    calc _ = w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3) +
          (combinatoricsGraphDef_306 D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have sumDef_264 : w (complexAnalyticDef_2 D δ q u) = w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set ideal_zmod_eventually_lem := w (combinatoricsGraphDef_306 D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (artinGaloisDef_26 D (-u 1 / u 3)) < ideal_zmod_eventually_lem := (hon _ _).symm ▸ h_abs_le_hyp_136
    have hb' : w (artinGaloisDef_26 D (-u 2 / u 3)) < ideal_zmod_eventually_lem := (hon _ _).symm ▸ h_step_hyp_52472
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have h_lt_hyp_1260 : 0 < ideal_zmod_eventually_lem := lt_of_le_of_lt zero_le h_abs_le_hyp_136
    have sq : ∀ a b : Γ, a < ideal_zmod_eventually_lem → b < ideal_zmod_eventually_lem → a * b < ideal_zmod_eventually_lem ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * ideal_zmod_eventually_lem := mul_le_mul' le_rfl hb.le
        _ < ideal_zmod_eventually_lem * ideal_zmod_eventually_lem := mul_lt_mul_of_pos_right ha h_lt_hyp_1260
    unfold complexAnalyticDef_2 sum_eq_lem_32
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, h_step_hyp_60600]
    rw [Valuation.map_pow, h_step_hyp_60600]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : IsCombinatoricsGraphLtPred2 D w δ q u (complexAnalyticDef_2 D δ q u / u 0) := Or.inr ⟨h_step_hyp_47464, Or.inl ⟨h0, rfl⟩⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := hL (Equiv.refl _) _ hIs
  have h_eq_hyp_2426 : nu_2 w u (complexAnalyticDef_2 D δ q u / u 0) = PolynomialRingsNs1248 D w δ u := by
    rw [hR, hjs]
    unfold nu_2 det_deriv_eq_lem_6
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, sumDef_264, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (h_eq_hyp_2426 ▸ polynomial_rings_le_of_mvpoly_poly_lem_152)


theorem sum_mem_lem_1938 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem combinatorics_graph_le_lem_174 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_le_lem w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem core_arithmetic_ne_zero_lem_544 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) : 0 < norm_le_lem w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (combinatorics_graph_le_lem_174 w u 0)

theorem combinatorics_graph_eq_lem_692 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_le_lem w u) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4; exact div_mul_cancel₀ _ hA.ne'

theorem combinatorics_graph_le_lem_476 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_le_lem w u) :
    matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (combinatorics_graph_le_lem_174 w u 0) (combinatorics_graph_le_lem_174 w u 1))

theorem combinatorics_graph_lt_lem_280 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w u := by
  have hA := core_arithmetic_ne_zero_lem_544 w hu
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem combinatorics_graph_eq_lem_2108 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) : w (u 0 + u 1) = matrix_linear_eq_of_mvpoly_poly_lem_4 w u * norm_le_lem w u := by
  rw [combinatorics_graph_eq_lem_692 w u (core_arithmetic_ne_zero_lem_544 w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_mem_lem_1938 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold MatrixLinearExpansionNs at hN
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

theorem combinatorics_graph_lt_lem_708 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (hnn : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u)
    (hN : ¬ MatrixLinearExpansionNs D w u) : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1 := by
  have hA := core_arithmetic_ne_zero_lem_544 w hu
  refine lt_of_le_of_ne (combinatorics_graph_le_lem_476 w u hA) fun h1 => ?_
  have hb := combinatorics_graph_eq_lem_2108 w hu hnn hN
  rw [h1, one_mul] at hb
  have key := combinatorics_graph_le_lem_1022 D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem combinatorics_graph_lt_lem_352 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_le_lem w u)
    (h : matrix_linear_eq_of_mvpoly_poly_lem_4 w u < 1) : max (w (u 0)) (w (u 1)) < norm_le_lem w u ∨ max (w (u 2)) (w (u 3)) < norm_le_lem w u := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_4 at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem combinatorics_graph_lt_lem_606 {E N s : Γ} (h_step_hyp_50936 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem combinatorics_graph_le_lem_606 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : CoreArithmeticOneNs D u) (hN : MatrixLinearExpansionNs D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / norm_le_lem w u) ^ 7 * tensor_liouville_eq_lem D w u ^ 2 / matrix_linear_eq_of_mvpoly_poly_lem_4 w u ^ 5) ^ 7 ≤ (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 := by
  have hA := core_arithmetic_ne_zero_lem_544 w hu
  have h_step_hyp_51978 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_mem_lem_1938 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_step_hyp_51978, Valuation.map_neg]
  have matrix_linear_le_lem_662 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : norm_le_lem w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (combinatorics_graph_le_lem_174 w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact matrix_linear_le_lem_662.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have mvpoly_poly_supp_mem_lem_114 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u = 1 := by
    have coeff_ne_zero_of_val_lem : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold matrix_linear_eq_of_mvpoly_poly_lem_4
    rw [hnA, matrix_linear_le_lem_662, h23, ← h13, max_self, min_self, div_self coeff_ne_zero_of_val_lem]
  rw [mvpoly_poly_supp_mem_lem_114, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (tensor_liouville_eq_lem D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := combinatorics_graph_le_lem_1022 D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (polynomial_rings_eq_lem_2 D w u)]
  exact key

end CombinatoricsGraphNs602

theorem combinatorics_graph_eq_lem_4218 : IsMatrixLinearEqPred1424 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have h_step_hyp_3070 := hS K F D u hu w δ q h2 hδ hq
  have IsConvexMeasureExistsPred82 : PolynomialRingsNs1248 D w δ u = combinatoricsGraphDef_342 D w δ u := h_step_hyp_3070.2.2 hnn
  have h_ne_zero_hyp_1938 := CombinatoricsGraphNs602.core_arithmetic_ne_zero_lem_544 w hu
  have hE : 0 < tensor_liouville_eq_lem D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : matrix_linear_eq_of_mvpoly_poly_lem_4 w u ≤ 1 := CombinatoricsGraphNs602.combinatorics_graph_le_lem_476 w u h_ne_zero_hyp_1938
  have hs0 : 0 < matrix_linear_eq_of_mvpoly_poly_lem_4 w u := CombinatoricsGraphNs602.combinatorics_graph_lt_lem_280 w hu
  unfold Arithmetic2.LevelSeven.combinatoricsGraphDef_342 at IsConvexMeasureExistsPred82
  set R := PolynomialRingsNs1248 D w δ u with h_eq_hyp_7114
  set E := tensor_liouville_eq_lem D w u with h_step_hyp_46612
  set N := polynomial_rings_eq_lem_2 D w u with h_step_hyp_57466
  set s := matrix_linear_eq_of_mvpoly_poly_lem_4 w u with h_step_hyp_2560
  set J := prodDef_92 D w δ u with h_log_height_sum_hyp_2
  set b := w (u 0 + u 1) with h_step_hyp_54758
  set A := norm_le_lem w u with h_step_hyp_60346
  have h_le_hyp_730 : (E * N) ^ 7 ≤ R := IsConvexMeasureExistsPred82 ▸ le_max_of_le_left (le_max_left _ _)
  have h_le_hyp_11120 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := IsConvexMeasureExistsPred82 ▸ le_max_of_le_left (le_max_right _ _)
  have h_le_hyp_9406 : (s * E) ^ 6 * J ^ 8 ≤ R := IsConvexMeasureExistsPred82 ▸ le_max_of_le_right (le_max_left _ _)
  have h_le_hyp_12792 : J ^ 14 ≤ R := IsConvexMeasureExistsPred82 ▸ le_max_of_le_right (le_max_right _ _)
  have h_step_hyp_52822 : (E * N) ^ 7 < R := by
    by_contra hc
    have h_step_hyp_51082 : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) h_le_hyp_730
    by_cases hN : MatrixLinearExpansionNs D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact CombinatoricsGraphNs602.combinatorics_graph_not_lem_12 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_hyp_51082
      · exact CombinatoricsGraphNs602.combinatorics_graph_not_lem_56 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_hyp_51082
      · exact CombinatoricsGraphNs602.combinatorics_graph_not_lem_46 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_hyp_51082
    · have hbe := CombinatoricsGraphNs602.combinatorics_graph_eq_lem_2108 w hu hnn hN
      have hslt := CombinatoricsGraphNs602.combinatorics_graph_lt_lem_708 w hu hnn hN
      rcases CombinatoricsGraphNs602.combinatorics_graph_lt_lem_352 w u h_ne_zero_hyp_1938 hslt with hV | hV
      · exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_554 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_hyp_51082
      · exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1164 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_hyp_51082
  have h_step_hyp_35234 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [IsConvexMeasureExistsPred82]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le h_step_hyp_52822 h) (lt_irrefl _)
    · exact h
  by_cases hN : MatrixLinearExpansionNs D w u
  ·
    have val_fld_5822 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1408 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_hyp_52822
          (le_antisymm (not_lt.1 hc) h_le_hyp_11120)
      · exact lt_of_le_of_lt (CombinatoricsGraphNs602.combinatorics_graph_le_lem_606 w hu hN h) h_step_hyp_52822
      · by_contra hc
        exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1504 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_step_hyp_52822
          (le_antisymm (not_lt.1 hc) h_le_hyp_11120)
    have matrix_eq_zero_lem_168 : J < s * E := by
      by_contra hc
      push Not at hc
      refine CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1346 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h_step_hyp_52822 val_fld_5822 hc
        (le_antisymm ?_ h_le_hyp_12792)
      have h_le_hyp_14530 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [IsConvexMeasureExistsPred82]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right h_le_hyp_14530) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_step_hyp_52822 val_fld_5822) h) (lt_irrefl _)
      · exact h
    have h_le_hyp_7410 : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168.le 6) le_rfl
    have h_step_hyp_14276 : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ h_le_hyp_9406
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [IsConvexMeasureExistsPred82]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right h_le_hyp_7410))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_step_hyp_52822 val_fld_5822) h) (lt_irrefl _)
      · exact h
    have val_fld_6406 : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168.le 8)
    refine ⟨CombinatoricsGraphNs602.combinatorics_graph_lt_lem_606 hE (lt_of_lt_of_le h_step_hyp_52822 (h_step_hyp_14276 ▸ val_fld_6406)), fun h => absurd hN h,
      fun _ => ⟨h_step_hyp_14276, matrix_eq_zero_lem_168, h_step_hyp_52822, val_fld_5822⟩⟩
  ·
    have hbe : b = s * A := CombinatoricsGraphNs602.combinatorics_graph_eq_lem_2108 w hu hnn hN
    have hslt := CombinatoricsGraphNs602.combinatorics_graph_lt_lem_708 w hu hnn hN
    have h_eq_hyp_6132 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ h_ne_zero_hyp_1938.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have matrix_eq_zero_lem_168 : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (h_step_hyp_35234 _ (h_eq_hyp_6132 ▸ hlt.le) ?_ le_rfl) h_le_hyp_12792
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases CombinatoricsGraphNs602.combinatorics_graph_lt_lem_352 w u h_ne_zero_hyp_1938 hslt with hV | hV
      · exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1404 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_hyp_52822 hc hR
      · exact CombinatoricsGraphNs602.combinatorics_graph_prop_lem_1230 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_step_hyp_52822 hc hR
    have h_step_hyp_51082 : R = (s * E) ^ 14 := by
      refine le_antisymm (h_step_hyp_35234 _ h_eq_hyp_6132.le ?_ (pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168 14)) (h_eq_hyp_6132 ▸ h_le_hyp_11120)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le matrix_eq_zero_lem_168 8)
    exact ⟨CombinatoricsGraphNs602.combinatorics_graph_lt_lem_606 hE (h_step_hyp_51082 ▸ h_step_hyp_52822), fun _ => ⟨hslt, h_step_hyp_51082⟩, fun h => absurd h hN⟩

end Arithmetic2.LevelSeven
