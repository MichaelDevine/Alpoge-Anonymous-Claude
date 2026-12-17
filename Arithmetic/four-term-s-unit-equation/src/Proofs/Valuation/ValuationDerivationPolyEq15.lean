import Proofs.Valuation.ValuationDerivationPoly10

noncomputable section

namespace aux_sym_5167.aux_sym_6426

open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 Polynomial Equiv
open Classical

namespace AuxNs3057

def mk (a : ℝ) (b : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (a, b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem aux_sym_10709 {x : Γ} (hx : x ≠ 0) : x = mk (aux_sym_6360 x) (-aux_sym_9748 x) := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp [mk, aux_sym_6360, aux_sym_9748]

theorem aux_ne_zero_lem_324 (a : ℝ) (b : ℤ) : mk a b ≠ 0 := WithZero.coe_ne_zero

theorem aux_lem_581 (a a' : ℝ) (b b' : ℤ) : mk a b * mk a' b' = mk (a + a') (b + b') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem aux_lem_4047 (a : ℝ) (b : ℤ) : (mk a b)⁻¹ = mk (-a) (-b) := by
  simp [mk]; rfl

theorem aux_lem_11150 (a : ℝ) (b : ℤ) : aux_sym_9748 (mk a b) = -b := by simp [mk, aux_sym_9748]
theorem aux_eq_lem_14351 (a : ℝ) (b : ℤ) : aux_sym_6360 (mk a b) = a := by simp [mk, aux_sym_6360]

theorem aux_lem_19054 (a a' : ℝ) (b b' : ℤ) : mk a b ≤ mk a' b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  simp only [mk, WithZero.coe_le_coe]
  exact Prod.Lex.le_iff

theorem aux_sym_291 : (1 : Γ) = mk 0 0 := by simp [mk]; rfl

theorem aux_lem_10182 : aux_sym_9748 1 = 0 := by rw [aux_sym_291, aux_lem_11150]; rfl
theorem aux_sym_1385 : aux_sym_6360 1 = 0 := by rw [aux_sym_291, aux_eq_lem_14351]

theorem aux_lem_10337 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x * y) = aux_sym_9748 x + aux_sym_9748 y := by
  rw [aux_sym_10709 hx, aux_sym_10709 hy, aux_lem_581, aux_lem_11150, aux_lem_11150, aux_lem_11150]; ring

theorem aux_eq_lem_4225 {x : Γ} (hx : x ≠ 0) : aux_sym_9748 x⁻¹ = -aux_sym_9748 x := by
  rw [aux_sym_10709 hx, aux_lem_4047, aux_lem_11150, aux_lem_11150]

theorem aux_eq_lem_12649 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : aux_sym_9748 (x / y) = aux_sym_9748 x - aux_sym_9748 y := by
  rw [div_eq_mul_inv, aux_lem_10337 hx (inv_ne_zero hy), aux_eq_lem_4225 hy]; ring

theorem aux_eq_lem_11043 {x : Γ} (hx : x ≠ 0) (n : ℕ) : aux_sym_9748 (x ^ n) = n * aux_sym_9748 x := by
  induction n with
  | zero => simp [aux_lem_10182]
  | succ n ih => rw [pow_succ, aux_lem_10337 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem sum_prod_eq_of_finset_lem_32 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, f i ≠ 0) :
    aux_sym_9748 (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_9748 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [aux_lem_10182]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, aux_lem_10337 (hf a) (Finset.prod_ne_zero_iff.mpr
      fun i _ => hf i), ih]

theorem aux_sym_85 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y ≤ aux_sym_9748 x) := by
  conv_lhs => rw [aux_sym_10709 hx, aux_sym_10709 hy]
  rw [aux_lem_19054]
  constructor <;> rintro (h | ⟨h1, h2⟩) <;>
    first | exact Or.inl h | exact Or.inr ⟨h1, by omega⟩

theorem aux_sym_236 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ aux_sym_6360 x < aux_sym_6360 y ∨ (aux_sym_6360 x = aux_sym_6360 y ∧ aux_sym_9748 y < aux_sym_9748 x) := by
  rw [← not_le, aux_sym_85 hy hx]
  constructor
  · intro h
    rcases lt_trichotomy (aux_sym_6360 x) (aux_sym_6360 y) with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by by_contra h2; exact h (Or.inr ⟨h1.symm, by omega⟩)⟩
    · exact absurd (Or.inl h1) h
  · rintro (h | ⟨h1, h2⟩) (h' | ⟨h_step_48525, h2'⟩) <;> linarith

end AuxNs3057

namespace AuxNs3057

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)

theorem aux_sym_10167 {g : F} (hg : g ≠ 0) : S.aux_sym_6643 g = mk (aux_sym_6360 (S.aux_sym_6643 g)) 0 := by
  conv_lhs => rw [aux_sym_10709 ((Valuation.ne_zero_iff _).mpr hg)]
  rw [S.aux_sym_4058]; rfl

theorem aux_iff_lem_181 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    S.aux_sym_6643 x < S.aux_sym_6643 y ↔ aux_sym_6360 (S.aux_sym_6643 x) < aux_sym_6360 (S.aux_sym_6643 y) := by
  rw [aux_sym_236 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.aux_sym_4058, S.aux_sym_4058]
  simp

theorem aux_iff_lem_797 {x : F} (hx : x ≠ 0) : S.aux_sym_6643 x = 1 ↔ aux_sym_6360 (S.aux_sym_6643 x) = 0 := by
  constructor
  · intro h; rw [h, aux_sym_1385]
  · intro h; rw [aux_sym_10167 S hx, h, aux_sym_291]

theorem aux_lt_lem_1345 {x y : F} (h : S.aux_sym_6643 x < S.aux_sym_6643 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx; rw [map_zero]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  rw [aux_iff_lem_181 S hx hy] at h
  rw [aux_sym_236 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy), S.size, S.size]
  exact Or.inl h

theorem aux_eq_lem_13042 {x y : F} (h : S.aux_sym_6643 (x - y) < S.aux_sym_6643 y) (d : S.Dir) :
    aux_sym_9748 (S.w d x) = aux_sym_9748 (S.w d y) := by
  have := aux_lt_lem_1345 S h d
  rw [Valuation.map_eq_of_sub_lt (S.w d) this]

theorem aux_iff_lem_2009 {g : F} (hg : S.aux_sym_6643 g = 1) (d : S.Dir) : S.w d g ≤ 1 ↔ 0 ≤ aux_sym_9748 (S.w d g) := by
  have aux_sym_6713 : g ≠ 0 := by rintro rfl; simp at hg
  rw [aux_sym_85 ((Valuation.ne_zero_iff _).mpr aux_sym_6713) one_ne_zero, aux_lem_10182, aux_sym_1385, S.size, hg, aux_sym_1385]
  simp

theorem aux_iff_lem_623 {g : F} (hg : S.aux_sym_6643 g = 1) (d : S.Dir) : S.w d g < 1 ↔ 0 < aux_sym_9748 (S.w d g) := by
  have aux_sym_6713 : g ≠ 0 := by rintro rfl; simp at hg
  rw [aux_sym_236 ((Valuation.ne_zero_iff _).mpr aux_sym_6713) one_ne_zero, aux_lem_10182, aux_sym_1385, S.size, hg, aux_sym_1385]
  simp

theorem alg_hom_le_lem_6 {c : K} (hc : S.aux_sym_6643 (algebraMap K F c) ≤ 1) (d : S.Dir) :
    S.w d (algebraMap K F c) ≤ 1 := by
  by_cases c0 : c = 0
  · simp [c0]
  have h0 : algebraMap K F c ≠ 0 := by simpa using c0
  have hc' : aux_sym_6360 (S.aux_sym_6643 (algebraMap K F c)) ≤ 0 := by
    rw [aux_sym_85 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, aux_sym_1385] at hc
    rcases hc with h | h
    · exact h.le
    · exact h.1.le
  rw [aux_sym_85 ((Valuation.ne_zero_iff _).mpr h0) one_ne_zero, aux_sym_1385, aux_lem_10182, S.size, S.const]
  rcases hc'.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem alg_hom_eq_lem_243 {c : K} (hc : S.aux_sym_6643 (algebraMap K F c) = 1) (d : S.Dir) :
    S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by rintro h; rw [h] at hc; simp at hc
  rw [aux_sym_10709 ((Valuation.ne_zero_iff _).mpr h0), S.size, S.const, hc, aux_sym_1385, aux_sym_291]; rfl

theorem alg_hom_lt_lem_17 {g : F} (hg : S.aux_sym_6643 g = 1) {d : S.Dir} (hd : aux_sym_9748 (S.w d g) < 0) {c : K}
    (hc : S.aux_sym_6643 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) < S.w d g := by
  have h1 : 1 < S.w d g := by
    rw [← not_le, aux_iff_lem_2009 S hg]; omega
  exact lt_of_le_of_lt (alg_hom_le_lem_6 S hc d) h1

end AuxNs3057

namespace AuxNs3057

theorem sum_lem_9 (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (hk : ∀ i, 0 < k i) (hl : 0 < l) (X : Prop)
    (o h_step_36445 : ℤ) (aux_sym_4208 : Fin r → ℤ) (h_step_52772 : o < 0 → ∀ i, aux_sym_4208 i = o) (hnon : 0 ≤ o → ∀ i, 0 ≤ aux_sym_4208 i)
    (huniq : ∀ i j, 0 < aux_sym_4208 i → 0 < aux_sym_4208 j → i = j) (c1 : o - 1 ≤ h_step_36445) (c2 : 0 ≤ o → 0 ≤ h_step_36445)
    (aux_sym_10146 : X → o ≤ h_step_36445) (h_step_726 : ∀ i, aux_sym_4208 i - 1 ≤ h_step_36445) (h_step_44290 : X → ∀ i, aux_sym_4208 i ≤ h_step_36445)
    (aux_sym_3308 : ¬X → (o < 0 → (l : ℤ) ∣ o) ∧ ∀ i, 0 < aux_sym_4208 i → (k i : ℤ) ∣ aux_sym_4208 i) :
    ((r : ℚ) - 1) * ((max 0 (-o) : ℤ) : ℚ) - ((max 0 (-o) : ℤ) : ℚ) / l -
      ∑ i, ((max 0 (aux_sym_4208 i) : ℤ) : ℚ) / k i ≤ ((h_step_36445 - ∑ i, aux_sym_4208 i : ℤ) : ℚ) := by
  have hlq : (0 : ℚ) < l := by exact_mod_cast hl
  rcases lt_or_ge o 0 with ho | ho
  · have h_step_36207 := h_step_52772 ho
    have aux_sym_5944 : ∀ i, ((max 0 (aux_sym_4208 i) : ℤ) : ℚ) / k i = 0 := fun i => by
      rw [h_step_36207 i, max_eq_left ho.le]; simp
    rw [Finset.sum_eq_zero (fun i _ => aux_sym_5944 i)]
    simp only [h_step_36207, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [max_eq_right (by omega)]
    push_cast
    by_cases hX : X
    · have := aux_sym_10146 hX
      have : (0 : ℚ) ≤ (-(o : ℚ)) / l :=
        div_nonneg (by exact_mod_cast (by omega : (0:ℤ) ≤ -o)) hlq.le
      have : (o : ℚ) ≤ h_step_36445 := by exact_mod_cast aux_sym_10146 hX
      nlinarith
    · have hd := (aux_sym_3308 hX).1 ho
      have hle : (l : ℤ) ≤ -o := Int.le_of_dvd (by omega) (Int.dvd_neg.mpr hd)
      have : (1 : ℚ) ≤ (-(o : ℚ)) / l := by
        rw [le_div_iff₀ hlq, one_mul]; exact_mod_cast hle
      have : (o : ℚ) - 1 ≤ h_step_36445 := by exact_mod_cast c1
      nlinarith
  · rw [max_eq_left (by omega)]
    simp only [Int.cast_zero, mul_zero, zero_div, zero_sub]
    by_cases hex : ∃ i, 0 < aux_sym_4208 i
    · obtain ⟨i, hi⟩ := hex
      have hj : ∀ j, j ≠ i → aux_sym_4208 j = 0 := fun j hji => by
        have := hnon ho j
        by_contra h0
        exact hji (huniq j i (by omega) hi)
      have hs : ∑ j, aux_sym_4208 j = aux_sym_4208 i := Finset.sum_eq_single i (fun j _ hji => hj j hji) (by simp)
      have hs' : ∑ j, ((max 0 (aux_sym_4208 j) : ℤ) : ℚ) / k j = (aux_sym_4208 i : ℚ) / k i := by
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [hj j hji]; simp) (by simp),
          max_eq_right hi.le]
      rw [hs, hs']
      have h_step_36560 : (0 : ℚ) < k i := by exact_mod_cast hk i
      push_cast
      by_cases hX : X
      · have : (aux_sym_4208 i : ℚ) ≤ h_step_36445 := by exact_mod_cast h_step_44290 hX i
        have : (0 : ℚ) ≤ (aux_sym_4208 i : ℚ) /      k i := div_nonneg (by exact_mod_cast hi.le) h_step_36560.le
        linarith
      · have hd := (aux_sym_3308 hX).2 i hi
        have hle : (k i : ℤ) ≤ aux_sym_4208 i := Int.le_of_dvd hi hd
        have : (1 : ℚ) ≤ (aux_sym_4208 i : ℚ) / k i := by
          rw [le_div_iff₀ h_step_36560, one_mul]; exact_mod_cast hle
        have : (aux_sym_4208 i : ℚ) - 1 ≤ h_step_36445 := by exact_mod_cast h_step_726 i
        linarith
    · push Not at hex
      have h0 : ∀ i, aux_sym_4208 i = 0 := fun i => le_antisymm (hex i) (hnon ho i)
      simp only [h0, max_self, Int.cast_zero, zero_div, Finset.sum_const_zero, sub_zero, neg_zero]
      exact_mod_cast c2 ho

end AuxNs3057

namespace AuxNs3057

theorem aux_sym_1052 {Dir : Type} (s : Finset Dir) (r : ℕ) (k : Fin r → ℕ) (l : ℕ) (P H : Dir → ℚ)
    (Z : Fin r → Dir → ℚ) (hP : ∀ d, 0 ≤ P d) (d0 : Dir) (aux_sym_6653 : d0 ∈ s) (hP0 : 0 < P d0)
    (hH : ∑ d ∈ s, H d = 0) (aux_sym_5944 : ∀ i, ∑ d ∈ s, Z i d = ∑ d ∈ s, P d)
    (aux_sym_2202 : ∀ d, ((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i ≤ H d) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  set N := ∑ d ∈ s, P d with hN
  have h_step_7190 : 0 < N := lt_of_lt_of_le hP0 (Finset.single_le_sum (fun d _ => hP d) aux_sym_6653)
  have E : ∑ d ∈ s, (((r : ℚ) - 1) * P d - P d / l - ∑ i, Z i d / k i) =
      N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) := by
    have h1 : ∑ d ∈ s, ((r : ℚ) - 1) * P d = ((r : ℚ) - 1) * N := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ d ∈ s, P d / l = N / l := (Finset.sum_div _ _ _).symm
    have h3 : ∑ d ∈ s, ∑ i, Z i d / k i = ∑ i, N / k i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_div, aux_sym_5944]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h1, h2, h3]
    have h4 : N * ∑ i, (1 : ℚ) / k i = ∑ i, N / k i := by
      rw [Finset.mul_sum]; simp only [mul_one_div]
    linear_combination h4
  have hle : N * ((r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i) ≤ 0 := by
    rw [← E, ← hH]; exact Finset.sum_le_sum fun d _ => aux_sym_2202 d
  by_contra hq
  have : 0 < (r : ℚ) - 1 - 1 / l - ∑ i, (1 : ℚ) / k i := by linarith
  have := mul_pos h_step_7190 this
  linarith

end AuxNs3057

namespace AuxNs3057

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)

def auxDef_1582 (X : Set S.Dir) (t : F) : Prop := AuxNs1828 S t ∧ D t ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t) →
    ∀ d, aux_sym_9748 (S.w d g) - 1 ≤ aux_sym_9748 (S.w d (D g)) ∧ (0 ≤ aux_sym_9748 (S.w d g) → 0 ≤ aux_sym_9748 (S.w d (D g))) ∧
      (d ∈ X → aux_sym_9748 (S.w d g) ≤ aux_sym_9748 (S.w d (D g)))

theorem alg_hom_eq_lem_315 {g : F} (hg : S.aux_sym_6643 g = 1) {d0 : S.Dir} (aux_sym_6653 : aux_sym_9748 (S.w d0 g) < 0) {c : K}
    (hc : S.aux_sym_6643 (algebraMap K F c) ≤ 1) : S.aux_sym_6643 (g - algebraMap K F c) = 1 := by
  have e : S.w d0 (g - algebraMap K F c) = S.w d0 g := by
    apply Valuation.map_eq_of_sub_lt
    rw [show g - algebraMap K F c - g = -algebraMap K F c by ring, Valuation.map_neg]
    exact alg_hom_lt_lem_17 S hg aux_sym_6653 hc
  have aux_sym_6713 : S.w d0 g ≠ 0 := by
    intro h0; rw [h0, aux_sym_9748] at aux_sym_6653; simp at aux_sym_6653
  have h0 : g - algebraMap K F c ≠ 0 := by
    intro h; rw [h, map_zero] at e; exact aux_sym_6713 e.symm
  rw [aux_iff_lem_797 S h0, ← S.size d0, e, S.size, hg, aux_sym_1385]

theorem aux_sym_216 (X : Set S.Dir) {t : F} (hT : auxDef_1582 S X t) {g : F} (hg : S.aux_sym_6643 g = 1) {d0 : S.Dir}
    (aux_sym_6653 : aux_sym_9748 (S.w d0 g) < 0) {r : ℕ} (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ)
    (hk : ∀ i, Odd (k i)) (hl : Odd l)
    (hc : ∀ i, S.aux_sym_6643 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.aux_sym_6643 (algebraMap K F (c i - c j)) = 1)
    (aux_sym_2075 : ∀ d, d ∉ X → (aux_sym_9748 (S.w d g) < 0 → (l : ℤ) ∣ aux_sym_9748 (S.w d g)) ∧ ∀ i,
      0 < aux_sym_9748 (S.w d (g - algebraMap K F (c i))) → (k i : ℤ) ∣ aux_sym_9748 (S.w d (g - algebraMap K F (c i))))
    (h_step_19212 : S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t)) :
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  obtain ⟨_, ht, h_step_45247⟩ := hT
  have aux_sym_6713 : g ≠ 0 := by rintro rfl; simp at hg
  set gi : Fin r → F := fun i => g - algebraMap K F (c i) with hgi
  have h_step_17754 : ∀ i, S.aux_sym_6643 (gi i) = 1 := fun i => alg_hom_eq_lem_315 S hg aux_sym_6653 (hc i).1
  have h_step_36157 : ∀ i, gi i ≠ 0 := fun i h => by have := h_step_17754 i; rw [h] at this; simp at this
  have h_step_4457 : ∀ i, D (gi i) = D g := fun i => by simp [hgi]
  have h_step_50077 : S.aux_sym_6643 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_step_19825 : D g ≠ 0 := by
    intro h0; rw [h0, zero_mul, map_zero, hg, one_mul] at h_step_19212; exact h_step_50077 h_step_19212.symm
  have cg := h_step_45247 g aux_sym_6713 h_step_19212
  have h_step_50525 : ∀ i d, aux_sym_9748 (S.w d (gi i)) - 1 ≤ aux_sym_9748 (S.w d (D g)) ∧
      (0 ≤ aux_sym_9748 (S.w d (gi i)) → 0 ≤ aux_sym_9748 (S.w d (D g))) ∧
      (d ∈ X → aux_sym_9748 (S.w d (gi i)) ≤ aux_sym_9748 (S.w d (D g))) := fun i d => by
    have := h_step_45247 (gi i) (h_step_36157 i) (by rw [h_step_4457 i, h_step_17754 i, ← hg]; exact h_step_19212) d
    rwa [h_step_4457 i] at this
  set h := D g / ∏ i, gi i with hh
  have aux_sym_10645 : ∏ i, gi i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h_step_36157 i
  have h0 : h ≠ 0 := div_ne_zero h_step_19825 aux_sym_10645
  have nz : ∀ d {x : F}, x ≠ 0 → S.w d x ≠ 0 := fun d x hx => (Valuation.ne_zero_iff _).mpr hx
  have h_step_35954 : ∀ d, aux_sym_9748 (S.w d h) = aux_sym_9748 (S.w d (D g)) - ∑ i, aux_sym_9748 (S.w d (gi i)) := by
    intro d
    rw [hh, map_div₀, aux_eq_lem_12649 (nz d h_step_19825) (nz d aux_sym_10645), map_prod, sum_prod_eq_of_finset_lem_32 _ _ fun i => nz d (h_step_36157 i)]
  have pole : ∀ d, aux_sym_9748 (S.w d g) < 0 → ∀ i, aux_sym_9748 (S.w d (gi i)) = aux_sym_9748 (S.w d g) := by
    intro d hd i
    congr 1
    apply Valuation.map_eq_of_sub_lt
    rw [show gi i - g = -algebraMap K F (c i) by simp [hgi], Valuation.map_neg]
    exact alg_hom_lt_lem_17 S hg hd (hc i).1
  have h_step_13353 : ∀ d, 0 ≤ aux_sym_9748 (S.w d g) → ∀ i, 0 ≤ aux_sym_9748 (S.w d (gi i)) := by
    intro d hd i
    rw [← aux_iff_lem_2009 S (h_step_17754 i)]
    have h1 := (aux_iff_lem_2009 S hg d).mpr hd
    have h2 := alg_hom_le_lem_6 S (hc i).1 d
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h2)
  have uniq : ∀ d i j, 0 < aux_sym_9748 (S.w d (gi i)) → 0 < aux_sym_9748 (S.w d (gi j)) → i = j := by
    intro d i j hi hj
    by_contra hij
    rw [← aux_iff_lem_623 S (h_step_17754 i)] at hi
    rw [← aux_iff_lem_623 S (h_step_17754 j)] at hj
    have e : gi j - gi i = algebraMap K F (c i - c j) := by simp [hgi]
    have h3 := alg_hom_eq_lem_243 S ((hc i).2 j hij) d
    rw [← e] at h3
    have := lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hj hi)
    rw [h3] at this
    exact lt_irrefl _ this
  have kpos : ∀ i, 0 < k i := fun i => (hk i).pos
  have h_step_48 : 0 < l := hl.pos
  set s : Finset S.Dir := (S.fin h).toFinset ∪ (S.fin g).toFinset ∪
    Finset.univ.biUnion fun i => (S.fin (gi i)).toFinset with hs
  have hsum : ∀ x : F, (x = h ∨ x = g ∨ ∃ i, x = gi i) → ∑ d ∈ s, aux_sym_9748 (S.w d x) = 0 := by
    intro x hx
    rw [← finsum_eq_sum_of_support_subset _ ?_]
    · exact S.sum x
    intro d hd
    have hd' : d ∈ {d | aux_sym_9748 (S.w d x) ≠ 0} := hd
    simp only [hs, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ,
      Set.iUnion_true, Set.mem_union, Set.mem_iUnion, Set.Finite.coe_toFinset]
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl (Or.inl hd')
    · exact Or.inl (Or.inr hd')
    · exact Or.inr ⟨i, hd'⟩
  have rel : ∀ d i, max 0 (aux_sym_9748 (S.w d (gi i))) = aux_sym_9748 (S.w d (gi i)) + max 0 (-aux_sym_9748 (S.w d g)) := by
    intro d i
    rcases lt_or_ge (aux_sym_9748 (S.w d g)) 0 with ho | ho
    · rw [pole d ho i]; omega
    · have := h_step_13353 d ho i; omega
  have h_step_21896 : d0 ∈ s := by
    simp only [hs, Finset.mem_union, Set.Finite.mem_toFinset]
    exact Or.inl (Or.inr (show aux_sym_9748 (S.w d0 g) ≠ 0 by omega))
  refine aux_sym_1052 s r k l (fun d => ((max 0 (-aux_sym_9748 (S.w d g)) : ℤ) : ℚ)) (fun d => (aux_sym_9748 (S.w d h) : ℚ))
    (fun i d => ((max 0 (aux_sym_9748 (S.w d (gi i))) : ℤ) : ℚ)) (fun d => by exact_mod_cast le_max_left _ _)
    d0 h_step_21896 (by exact_mod_cast (show 0 < max 0 (-aux_sym_9748 (S.w d0 g)) by omega)) ?_ ?_ ?_
  · have := hsum h (Or.inl rfl)
    exact_mod_cast this
  · intro i
    have := hsum (gi i) (Or.inr (Or.inr ⟨i, rfl⟩))
    simp only [rel]
    push_cast
    rw [Finset.sum_add_distrib]
    have h' : ∑ d ∈ s, (aux_sym_9748 (S.w d (gi i)) : ℚ) = 0 := by exact_mod_cast this
    rw [h', zero_add]
  · intro d
    have := sum_lem_9 r k l kpos h_step_48 (d ∈ X) (aux_sym_9748 (S.w d g)) (aux_sym_9748 (S.w d (D g)))
      (fun i => aux_sym_9748 (S.w d (gi i))) (pole d) (h_step_13353 d) (uniq d) (cg d).1 (cg d).2.1 (cg d).2.2
      (fun i => (h_step_50525 i d).1) (fun hX i => (h_step_50525 i d).2.2 hX) (fun hX => aux_sym_2075 d hX)
    rw [← h_step_35954 d] at this
    exact this

end AuxNs3057

namespace AuxNs3057

theorem aux_lem_22073 {n : ℕ} (hn : Odd n) {m : ℤ} (h : (n : ℤ) ∣ 2 * m) : (n : ℤ) ∣ m :=
  (Int.isCoprime_two_right.mpr (by exact_mod_cast hn.natCast)).dvd_of_dvd_mul_left h

theorem aux_le_lem_10709 {x : Γ} (h : x ^ 2 ≤ 1) : x ≤ 1 := by
  by_contra h1
  have h1 : 1 < x := lt_of_not_ge h1
  have : 1 * x ≤ x * x := mul_le_mul_left h1.le x
  rw [one_mul, ← sq] at this
  exact absurd (lt_of_lt_of_le h1 this) (not_lt.mpr h)

theorem aux_eq_lem_2648 {x : Γ} (h : x ^ 2 = 1) : x = 1 := by
  refine le_antisymm (aux_le_lem_10709 h.le) ?_
  by_contra h1
  have h1 : x < 1 := lt_of_not_ge h1
  have : x * x ≤ x * 1 := mul_le_mul_right h1.le x
  rw [mul_one, ← sq, h] at this
  exact absurd (lt_of_le_of_lt this h1) (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)

theorem aux_lt_lem_393 : S.aux_sym_6643 (2 : F) < 1 := by
  have := S.small; simpa using this

theorem aux_lt_lem_537 {x : F} (hx : S.aux_sym_6643 x ≤ 1) : S.aux_sym_6643 (2 * x) < 1 := by
  rw [map_mul]
  calc S.aux_sym_6643 2 * S.aux_sym_6643 x ≤ S.aux_sym_6643 2 * 1 := mul_le_mul_right hx _
    _ = S.aux_sym_6643 2 := mul_one _
    _ < 1 := aux_lt_lem_393 S

theorem aux_sym_4168 {X : Set S.Dir} {t : F} (hT : auxDef_1582 S X t) {g : F} (hg : S.aux_sym_6643 g = 1)
    (hna : S.aux_sym_6643 (D g * t) ≠ S.aux_sym_6643 g * S.aux_sym_6643 (D t)) : ∃ a, S.aux_sym_6643 (g - a ^ 2) < 1 := by
  obtain ⟨⟨⟨_, hnorm, happ⟩, h_step_19628⟩, ht, _⟩ := hT
  obtain ⟨a, b, he⟩ := happ g
  rw [hg, mul_one] at he
  have he1 := lt_of_le_of_lt he (aux_lt_lem_393 S)
  set e := g - a ^ 2 - t * b ^ 2 with h_step_49467
  have hs1 : S.aux_sym_6643 (a ^ 2 + t * b ^ 2) = 1 := by
    rw [← hg]; apply Valuation.map_eq_of_sub_lt
    rw [show a ^ 2 + t * b ^ 2 - g = -e by rw [h_step_49467]; ring, Valuation.map_neg, hg]; exact he1
  rw [hnorm] at hs1
  have aux_sym_2090 : S.aux_sym_6643 a ^ 2 ≤ 1 := hs1 ▸ le_max_left _ _
  have hb2 : S.aux_sym_6643 t * S.aux_sym_6643 b ^ 2 ≤ 1 := hs1 ▸ le_max_right _ _
  have aux_sym_4153 := aux_le_lem_10709 aux_sym_2090
  have aux_sym_1489 : S.aux_sym_6643 (D t) ≠ 0 := (Valuation.ne_zero_iff _).mpr ht
  have h_step_27689 : 0 < S.aux_sym_6643 (D t) := zero_lt_iff.mpr aux_sym_1489
  have aux_sym_8993 : S.aux_sym_6643 (t * b ^ 2) < 1 := by
    by_contra aux_sym_1561
    have h1 : S.aux_sym_6643 (t * b ^ 2) = 1 := by
      rw [map_mul, map_pow] at aux_sym_1561 ⊢; exact le_antisymm hb2 (not_lt.mp aux_sym_1561)
    apply hna
    rw [hg, one_mul]
    have h_step_5815 : D g * t = (D e * t + 2 * a * (D a * t) + 2 * (t * b) * (D b * t)) +
        (t * b ^ 2) * D t := by
      have : g = e + a ^ 2 + t * b ^ 2 := by rw [h_step_49467]; ring
      rw [this, map_add, map_add, Derivation.leibniz, Derivation.leibniz_pow,
        Derivation.leibniz_pow]
      simp only [smul_eq_mul]
      ring
    rw [h_step_5815, Valuation.map_add_eq_of_lt_right, map_mul, h1, one_mul]
    rw [map_mul, h1, one_mul]
    have h_step_38456 : ∀ y : Γ, y ≤ S.aux_sym_6643 2 * S.aux_sym_6643 (D t) → y < S.aux_sym_6643 (D t) := fun y hy =>
      lt_of_le_of_lt hy (by
        calc S.aux_sym_6643 2 * S.aux_sym_6643 (D t) < 1 * S.aux_sym_6643 (D t) := mul_lt_mul_of_pos_right (aux_lt_lem_393 S) h_step_27689
          _ = S.aux_sym_6643 (D t) := one_mul _)
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · calc S.aux_sym_6643 (D e * t) ≤ S.aux_sym_6643 e * S.aux_sym_6643 (D t) := h_step_19628 e
        _ < 1 * S.aux_sym_6643 (D t) := mul_lt_mul_of_pos_right he1 h_step_27689
        _ = S.aux_sym_6643 (D t) := one_mul _
    · apply h_step_38456
      rw [map_mul, map_mul]
      calc S.aux_sym_6643 2 * S.aux_sym_6643 a * S.aux_sym_6643 (D a * t) ≤ S.aux_sym_6643 2 * S.aux_sym_6643 a * (S.aux_sym_6643 a * S.aux_sym_6643 (D t)) :=
            mul_le_mul_right (h_step_19628 a) _
        _ = S.aux_sym_6643 2 * (S.aux_sym_6643 a ^ 2 * S.aux_sym_6643 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.aux_sym_6643 2 * (1 * S.aux_sym_6643 (D t)) := mul_le_mul_right (mul_le_mul_left aux_sym_2090 _) _
        _ = S.aux_sym_6643 2 * S.aux_sym_6643 (D t) := by rw [one_mul]
    · apply h_step_38456
      rw [map_mul, map_mul, map_mul]
      calc S.aux_sym_6643 2 * (S.aux_sym_6643 t * S.aux_sym_6643 b) * S.aux_sym_6643 (D b * t) ≤
            S.aux_sym_6643 2 * (S.aux_sym_6643 t * S.aux_sym_6643 b) * (S.aux_sym_6643 b * S.aux_sym_6643 (D t)) := mul_le_mul_right (h_step_19628 b) _
        _ = S.aux_sym_6643 2 * ((S.aux_sym_6643 t * S.aux_sym_6643 b ^ 2) * S.aux_sym_6643 (D t)) := by rw [sq]; ac_rfl
        _ ≤ S.aux_sym_6643 2 * (1 * S.aux_sym_6643 (D t)) := mul_le_mul_right (mul_le_mul_left hb2 _) _
        _ = S.aux_sym_6643 2 * S.aux_sym_6643 (D t) := by rw [one_mul]
  refine ⟨a, ?_⟩
  rw [show g - a ^ 2 = e + t * b ^ 2 by rw [h_step_49467]; ring]
  exact Valuation.map_add_lt _ he1 aux_sym_8993

end AuxNs3057

namespace AuxNs3057

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : aux_sym_348 2 K F D)

theorem aux_eq_lem_3759 {x y : F} (hx : S.aux_sym_6643 x = 1) (h : S.aux_sym_6643 (x - y ^ 2) < 1) :
    S.aux_sym_6643 y = 1 ∧ ∀ d, aux_sym_9748 (S.w d x) = 2 * aux_sym_9748 (S.w d y) := by
  have h2 : S.aux_sym_6643 (y ^ 2) = 1 := by
    rw [← hx]; apply Valuation.map_eq_of_sub_lt
    rw [show y ^ 2 - x = -(x - y ^ 2) by ring, Valuation.map_neg, hx]; exact h
  have aux_sym_2778 : S.aux_sym_6643 y = 1 := aux_eq_lem_2648 (by rw [← map_pow]; exact h2)
  have aux_sym_3129 : y ≠ 0 := by rintro rfl; simp at aux_sym_2778
  refine ⟨aux_sym_2778, fun d => ?_⟩
  rw [aux_eq_lem_13042 S (by rw [h2]; exact h) d, map_pow,
    aux_eq_lem_11043 ((Valuation.ne_zero_iff _).mpr aux_sym_3129) 2]
  push_cast; ring

theorem aux_lt_lem_534 {a A g : F} (hA : S.aux_sym_6643 A ≤ 1) (ha : S.aux_sym_6643 a ≤ 1) (hga : S.aux_sym_6643 (g - a ^ 2) < 1) :
    S.aux_sym_6643 (g - A ^ 2 - (a - A) ^ 2) < 1 := by
  rw [show g - A ^ 2 - (a - A) ^ 2 = (g - a ^ 2) + 2 * (A * (a - A)) by ring]
  refine Valuation.map_add_lt _ hga (aux_lt_lem_537 S ?_)
  rw [map_mul]
  calc S.aux_sym_6643 A * S.aux_sym_6643 (a - A) ≤ S.aux_sym_6643 A * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le ha hA)) _
    _ = S.aux_sym_6643 A := mul_one _
    _ ≤ 1 := hA

theorem aux_eq_lem_6137 {B C : F} (hB : S.aux_sym_6643 B ≤ 1) (hC : S.aux_sym_6643 C ≤ 1) (h : S.aux_sym_6643 (B ^ 2 - C ^ 2) = 1) :
    S.aux_sym_6643 (B - C) = 1 := by
  apply aux_eq_lem_2648
  rw [← map_pow, ← h]
  apply Valuation.map_eq_of_sub_lt
  rw [show (B - C) ^ 2 - (B ^ 2 - C ^ 2) = 2 * (C * (C - B)) by ring, h]
  refine aux_lt_lem_537 S ?_
  rw [map_mul]
  calc S.aux_sym_6643 C * S.aux_sym_6643 (C - B) ≤ S.aux_sym_6643 C * 1 :=
        mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le hC hB)) _
    _ = S.aux_sym_6643 C := mul_one _
    _ ≤ 1 := hC

theorem aux_sym_294 [IsAlgClosed K] (X : Set S.Dir) {t : F} (hT : auxDef_1582 S X t) {r : ℕ} (k : Fin r → ℕ)
    (l : ℕ) (hk : ∀ i, Odd (k i)) (hl : Odd l) (d0 : S.Dir) (n : ℕ) :
    ∀ (g : F) (c : Fin r → K), S.aux_sym_6643 g = 1 → aux_sym_9748 (S.w d0 g) = -(n : ℤ) → 0 < n →
    (∀ i, S.aux_sym_6643 (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.aux_sym_6643 (algebraMap K F (c i - c j)) = 1) →
    (∀ d, d ∉ X → (aux_sym_9748 (S.w d g) < 0 → (l : ℤ) ∣ aux_sym_9748 (S.w d g)) ∧ ∀ i,
      0 < aux_sym_9748 (S.w d (g - algebraMap K F (c i))) →
        (k i : ℤ) ∣ aux_sym_9748 (S.w d (g - algebraMap K F (c i)))) →
    (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g c hg hn aux_sym_3122 hc aux_sym_2075
  by_cases h_step_19212 : S.aux_sym_6643 (D g * t) = S.aux_sym_6643 g * S.aux_sym_6643 (D t)
  · exact aux_sym_216 S X hT hg (d0 := d0) (by omega) c k l hk hl hc aux_sym_2075 h_step_19212
  obtain ⟨a, ha⟩ := aux_sym_4168 S hT hg h_step_19212
  obtain ⟨a1, hga⟩ := aux_eq_lem_3759 S hg ha
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (n := 2) two_pos
  have h_step_30459 : ∀ i, algebraMap K F (c i) = algebraMap K F (s i) ^ 2 := fun i => by
    rw [← hs i, map_pow]
  have hA1 : ∀ i, S.aux_sym_6643 (algebraMap K F (s i)) ≤ 1 := fun i =>
    aux_le_lem_10709 (by rw [← map_pow, ← h_step_30459]; exact (hc i).1)
  have aux_sym_8786 : ∀ i d, aux_sym_9748 (S.w d (g - algebraMap K F (c i))) =
      2 * aux_sym_9748 (S.w d (a - algebraMap K F (s i))) := fun i d => by
    have hu := alg_hom_eq_lem_315 S hg (show aux_sym_9748 (S.w d0 g) < 0 by omega) (hc i).1
    rw [h_step_30459 i] at hu ⊢
    exact (aux_eq_lem_3759 S hu (aux_lt_lem_534 S (hA1 i) a1.le ha)).2 d
  have hm : aux_sym_9748 (S.w d0 a) = -((n / 2 : ℕ) : ℤ) := by have := hga d0; omega
  have h0 := hga d0
  refine ih (n / 2) (by omega) a s a1 hm (by omega) ?_ ?_
  · intro i
    refine ⟨hA1 i, fun j hij => ?_⟩
    rw [map_sub]
    apply aux_eq_lem_6137 S (hA1 i) (hA1 j)
    rw [← h_step_30459, ← h_step_30459, ← map_sub]
    exact (hc i).2 j hij
  · intro d hd
    obtain ⟨h1, h2⟩ := aux_sym_2075 d hd
    refine ⟨fun hneg => aux_lem_22073 hl ?_, fun i hpos => aux_lem_22073 (hk i) ?_⟩
    · rw [← hga d]; exact h1 (by rw [hga d]; omega)
    · rw [← aux_sym_8786 i d]; exact h2 i (by rw [aux_sym_8786 i d]; omega)

end AuxNs3057

theorem AuxNs3057 : algHomSumDef_8 := by
  intro K F _ _ _ _ _ D u _ S X g r c k l hC hg hnc hk hl hc _ aux_sym_2075
  obtain ⟨t, hT⟩ := hC
  obtain ⟨d0, aux_sym_6653⟩ : ∃ d0, aux_sym_9748 (S.w d0 g) < 0 := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := S.regular g fun d => (AuxNs3057.aux_iff_lem_2009 S hg d).mpr (h d)
    exact hnc a ha
  exact AuxNs3057.aux_sym_294 S X hT k l hk hl d0 (-aux_sym_9748 (S.w d0 g)).toNat g c hg (by omega) (by omega) hc
    aux_sym_2075

end aux_sym_5167.aux_sym_6426
