import Proofs.WittSubspace.LevelSevenIrredNatDeg

noncomputable section

namespace Arithmetic2.LevelSeven

open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Polynomial Equiv
open Classical

namespace CoreArithmeticSizesNs

theorem submodule_matrix_abs_le_lem {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem core_arithmetic_le_lem_740 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine submodule_matrix_abs_le_lem ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem core_arithmetic_le_lem_2488 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine submodule_matrix_abs_le_lem ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem core_arithmetic_le_lem_3892 {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem core_arithmetic_le_lem_3666 (hδ : ConvexMeasureNs14 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem core_arithmetic_le_lem_6070 (hδ : ConvexMeasureNs14 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem core_arithmetic_le_lem_3430 (hδ : ConvexMeasureNs14 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using core_arithmetic_le_lem_6070 hδ g g

theorem core_arithmetic_le_lem_3476 (hδ : ConvexMeasureNs14 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def matrixDef_2 (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (matrixDef_2 δ t g a b r / 2) ^ 2

theorem core_arithmetic_le_lem_4560 (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (matrixDef_2 δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have h_le_hyp_7764 : w (2 * r) ≤ M := by rw [map_mul]; exact core_arithmetic_le_lem_3892 h21 hr
  have e : matrixDef_2 δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold matrixDef_2; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (core_arithmetic_le_lem_3666 hδ _ _).trans (by gcongr; exact max_le hs h_le_hyp_7764)
  · exact (core_arithmetic_le_lem_3666 hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (core_arithmetic_le_lem_3430 hδ a).trans (by gcongr)
  · exact (core_arithmetic_le_lem_6070 hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact core_arithmetic_le_lem_3430 hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (core_arithmetic_le_lem_6070 hδ 2 r).trans (by gcongr; exact core_arithmetic_le_lem_3892 h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (core_arithmetic_le_lem_3476 hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact core_arithmetic_le_lem_3892 h21 le_rfl

theorem prime_exists_of_computable_lem (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {t : F} (ht : IsCombinatoricsGraphExistsPred26 w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_le_hyp_11598
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (core_arithmetic_le_lem_3892 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem abs_le_lem_600 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem core_arithmetic_le_lem_6660 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem coeff_eq_lem_6 {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem core_arithmetic_le_lem_5286 (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {t : F} (ht : IsCombinatoricsGraphExistsPred26 w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 h_le_hyp_11598
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have mvpoly_poly_supp_mem_lem_114 : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have norm_le_lem_26 : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact mvpoly_poly_supp_mem_lem_114.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := mvpoly_poly_supp_mem_lem_114.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := norm_le_lem_26
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact core_arithmetic_le_lem_3892 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem core_arithmetic_le_lem_1128 (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (matrixDef_2 δ t g (a' + x) (b' + y) r - matrixDef_2 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := core_arithmetic_le_lem_3892 h21 le_rfl
  have h_step_hyp_48178 : w x ^ 2 ≤ M := hx.trans hM
  have h_step_hyp_10622 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := core_arithmetic_le_lem_740 ha' h_step_hyp_48178
  have hby : w t * w b' * w y ≤ M := core_arithmetic_le_lem_2488 hb' h_step_hyp_10622
  have hm : max (w a') (w x) ^ 2 ≤ M := abs_le_lem_600 ha' h_step_hyp_48178
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := core_arithmetic_le_lem_6660 hb' h_step_hyp_10622
  have h_step_hyp_10560 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : matrixDef_2 δ t g (a' + x) (b' + y) r - matrixDef_2 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold matrixDef_2; linear_combination (-1 : F) * h_step_hyp_10560
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have h_eq_hyp_808 : w (a' * x) ≤ M := by rwa [map_mul]
  have h_step_hyp_21042 : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs h_eq_hyp_808
  have h_ne_zero_hyp_1382 : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have core_arithmetic_exists_lem_718 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (core_arithmetic_le_lem_3430 hδ x).trans (by gcongr)
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3430 hδ y) hy
  · exact (core_arithmetic_le_lem_6070 hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (core_arithmetic_le_lem_3666 hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3476 hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact core_arithmetic_le_lem_740 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine core_arithmetic_le_lem_2488 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_exists_lem_718 (max_le h_step_hyp_21042 h_ne_zero_hyp_1382))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_exists_lem_718 (max_le hrs h_eq_hyp_808))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_exists_lem_718 (max_le hr hs))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_exists_lem_718 hax)
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_exists_lem_718 ?_)
    rwa [map_mul]
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem linear_recurrence_eq_lem_486 (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem linear_recurrence_eq_lem_500 (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem linear_recurrence_eq_lem_320 (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact linear_recurrence_eq_lem_500 hY hX

theorem linear_recurrence_eq_lem_844 (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  linear_recurrence_eq_lem_486 hX (hY.trans (core_arithmetic_le_lem_3892 hc le_rfl))

theorem linear_recurrence_eq_lem_372 (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  linear_recurrence_eq_lem_500 (hX.trans (core_arithmetic_le_lem_3892 hc le_rfl)) hY

end sizes

theorem core_arithmetic_ne_zero_lem_442 (h_le_hyp_11598 : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h_le_hyp_11598), mul_comm]; exact h

theorem matrix_linear_eq_of_mvpoly_poly_lem_8 (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {t : F} (ht : IsCombinatoricsGraphExistsPred26 w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := core_arithmetic_le_lem_5286 h2 h_le_hyp_11598 ht ha' hb' hr hr' hxy
  have hε0 := core_arithmetic_le_lem_1128 hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := core_arithmetic_le_lem_4560 hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := core_arithmetic_le_lem_3892 h21 le_rfl
  have h_step_hyp_48178 : w x ^ 2 ≤ M := hx.trans hM
  have h_step_hyp_10622 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := core_arithmetic_le_lem_740 ha' h_step_hyp_48178
  have hby : w t * w b' * w y ≤ M := core_arithmetic_le_lem_2488 hb' h_step_hyp_10622
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_integrable_hyp_54⟩ : ∃ ε, matrixDef_2 δ t g (a' + x) (b' + y) r =
      matrixDef_2 δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 ?_
    have : matrixDef_2 δ t g (a' + x) (b' + y) r - matrixDef_2 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [h_integrable_hyp_54]; ring
    rwa [this] at hε0
  rw [h_integrable_hyp_54]
  generalize matrixDef_2 δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hD hu
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hD hε
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_500 ha' hx
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 hax hby
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_500 hb2 hy
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hu hε
    · rw [map_pow, sq]; exact linear_recurrence_eq_lem_372 h21 hε hε
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 ha' hby
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 hax hb2
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 hax hby
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_500 ha' hy
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_320 hx hb2
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_372 h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 hax hby
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_844 h21 hax hy
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_844 h21 hby hx
  convert key using 2
  field_simp
  ring

theorem core_arithmetic_eq_zero_lem_180 (hδ : ConvexMeasureNs14 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := core_arithmetic_le_lem_6070 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := core_arithmetic_le_lem_3666 hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) {t g h a1 mvpoly_poly_eq_lem_1986 r1 a2 polynomial_rings_eq_lem_4406 r2 : F} {M : Γ}
    (polynomial_rings_lt_lem_106 : w a1 ^ 2 ≤ M) (hb1 : w t * w mvpoly_poly_eq_lem_1986 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (matrix_linear_eq_lem_2406 : w a2 ^ 2 ≤ M) (hb2 : w t * w polynomial_rings_eq_lem_4406 ^ 2 ≤ M) (norm_le_lem_480 : w r2 ≤ M) :
    w (matrixDef_2 δ t (g + h) (a1 + a2) (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) -
      (δ (g + h) - δ g - δ h) - matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 - matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 -
      2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := abs_le_lem_600 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
  have hm' : w t * max (w mvpoly_poly_eq_lem_1986) (w polynomial_rings_eq_lem_4406) ^ 2 ≤ M := core_arithmetic_le_lem_6660 hb1 hb2
  have prop_fld_1970 : w a1 * w a2 ≤ M := core_arithmetic_le_lem_740 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
  have h_ne_zero_hyp_1932 : w t * w mvpoly_poly_eq_lem_1986 * w polynomial_rings_eq_lem_4406 ≤ M := core_arithmetic_le_lem_2488 hb1 hb2
  have h_le_hyp_15296 : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ≤ M := Valuation.map_add_le w h_le_hyp_15296 hbb'
  have h_eq_hyp_2206 : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 norm_le_lem_480
  have core_arithmetic_exists_lem_718 : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : matrixDef_2 δ t (g + h) (a1 + a2) (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) -
      (δ (g + h) - δ g - δ h) - matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 - matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 -
      2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406))) * (δ (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) - δ mvpoly_poly_eq_lem_1986 - δ polynomial_rings_eq_lem_4406) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * polynomial_rings_eq_lem_4406) * (δ (t * mvpoly_poly_eq_lem_1986) - t * δ mvpoly_poly_eq_lem_1986 - mvpoly_poly_eq_lem_1986 * δ t) +
      2 * (δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) - t * mvpoly_poly_eq_lem_1986 * δ polynomial_rings_eq_lem_4406 - polynomial_rings_eq_lem_4406 * δ (t * mvpoly_poly_eq_lem_1986)) +
      2 * (δ (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) - δ (a1 * a2) - δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) +
      (-2) * (δ (-(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) + δ (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) := by
    unfold matrixDef_2; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact core_arithmetic_le_lem_740 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine core_arithmetic_le_lem_2488 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg]; exact core_arithmetic_exists_lem_718 (max_le hr1 norm_le_lem_480)
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_exists_lem_718 prop_fld_1970)
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w polynomial_rings_eq_lem_4406 * (w t * w mvpoly_poly_eq_lem_1986) = w t * w mvpoly_poly_eq_lem_1986 * w polynomial_rings_eq_lem_4406 := mul_comm _ _
      _ ≤ M := h_ne_zero_hyp_1932
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_exists_lem_718 ?_)
    rwa [map_mul]
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_exists_lem_718 (max_le h_le_hyp_15296 hbb'))
  · refine coeff_eq_lem_6 (core_arithmetic_eq_zero_lem_180 hδ _) ?_
    rw [Valuation.map_neg]; exact core_arithmetic_exists_lem_718 hp
  · refine coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) ?_
    rw [Valuation.map_neg]; exact core_arithmetic_exists_lem_718 (max_le h_eq_hyp_2206 (by rwa [Valuation.map_neg]))

theorem valPrimeSpectrumDef (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {t g h a1 mvpoly_poly_eq_lem_1986 r1 a2 polynomial_rings_eq_lem_4406 r2 : F}
    {M : Γ} (polynomial_rings_lt_lem_106 : w a1 ^ 2 ≤ M) (hb1 : w t * w mvpoly_poly_eq_lem_1986 ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (matrix_linear_eq_lem_2406 : w a2 ^ 2 ≤ M) (hb2 : w t * w polynomial_rings_eq_lem_4406 ^ 2 ≤ M) (norm_le_lem_480 : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) -
      val δ t g a1 mvpoly_poly_eq_lem_1986 r1 - val δ t h a2 polynomial_rings_eq_lem_4406 r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 polynomial_rings_lt_lem_106 hb1 hr1 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480
  have hD1 := core_arithmetic_le_lem_4560 hδ h2 polynomial_rings_lt_lem_106 hb1 hr1 hg
  have val_fld_5152 := core_arithmetic_le_lem_4560 hδ h2 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480 hh
  have h_exists_hyp_268 : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact core_arithmetic_le_lem_3892 h21 hr)
  have IsConvexMeasureExistsPred82 : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (core_arithmetic_le_lem_3666 hδ g h).trans (by
    gcongr; exact max_le (hg ▸ h_exists_hyp_268 polynomial_rings_lt_lem_106 hb1 hr1) (hh ▸ h_exists_hyp_268 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480))
  have prop_fld_1970 : w a1 * w a2 ≤ M := core_arithmetic_le_lem_740 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
  have h_ne_zero_hyp_1932 : w t * w mvpoly_poly_eq_lem_1986 * w polynomial_rings_eq_lem_4406 ≤ M := core_arithmetic_le_lem_2488 hb1 hb2
  have hp : w (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, h_integrable_hyp_54⟩ : ∃ ε, matrixDef_2 δ t (g + h) (a1 + a2) (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) =
      (δ (g + h) - δ g - δ h) + matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 + matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 +
      2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 ?_
    have : matrixDef_2 δ t (g + h) (a1 + a2) (mvpoly_poly_eq_lem_1986 + polynomial_rings_eq_lem_4406) (r1 + r2 + -(a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) -
      (δ (g + h) - δ g - δ h) - matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 - matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 -
      2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) = ε := by rw [h_integrable_hyp_54]; ring
    rwa [this] at hE
  rw [h_integrable_hyp_54]
  generalize matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 = D1 at hD1 ⊢
  generalize matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 = D2 at val_fld_5152 ⊢
  generalize δ (g + h) - δ g - δ h = Z at IsConvexMeasureExistsPred82 ⊢
  subst hg hh
  have hα := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 IsConvexMeasureExistsPred82
  have he1 := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 hD1
  have matrix_linear_eq_lem_6442 := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 val_fld_5152
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * a2 ^ 2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * (a1 * a2) * (t * mvpoly_poly_eq_lem_1986 ^ 2) +
      2 * (a1 * a2) * (t * polynomial_rings_eq_lem_4406 ^ 2) + 2 * (a1 * a2) * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) +
      2 * (a1 * a2) * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + 2 * (a1 * a2) * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * mvpoly_poly_eq_lem_1986 ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * polynomial_rings_eq_lem_4406 ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hα he1
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hα matrix_linear_eq_lem_6442
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hα hp
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hα hε
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 he1 matrix_linear_eq_lem_6442
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 he1 hp
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 he1 hε
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 matrix_linear_eq_lem_6442 hp
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 matrix_linear_eq_lem_6442 hε
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hp hε
    · rw [map_pow, sq]; exact linear_recurrence_eq_lem_372 h21 hε hε
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 polynomial_rings_lt_lem_106 h_ne_zero_hyp_1932
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 matrix_linear_eq_lem_2406 h_ne_zero_hyp_1932
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 prop_fld_1970 hb1
    · simp only [map_mul, map_pow]; exact linear_recurrence_eq_lem_486 prop_fld_1970 hb2
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 prop_fld_1970 h_ne_zero_hyp_1932
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 prop_fld_1970 h_ne_zero_hyp_1932
    · simp only [map_mul]; exact linear_recurrence_eq_lem_486 prop_fld_1970 h_ne_zero_hyp_1932
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact linear_recurrence_eq_lem_486 norm_le_lem_480 polynomial_rings_lt_lem_106
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact linear_recurrence_eq_lem_486 norm_le_lem_480 hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact linear_recurrence_eq_lem_486 hr1 matrix_linear_eq_lem_2406
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact linear_recurrence_eq_lem_486 hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact linear_recurrence_eq_lem_486 (core_arithmetic_le_lem_3892 h21 hr1) norm_le_lem_480
  convert key using 2
  field_simp
  ring

theorem core_arithmetic_le_lem_4004 {t a1 mvpoly_poly_eq_lem_1986 r1 a2 polynomial_rings_eq_lem_4406 r2 : F} {MatrixLinearNs328 M2 : Γ}
    (polynomial_rings_lt_lem_106 : w a1 ^ 2 ≤ MatrixLinearNs328) (hb1 : w t * w mvpoly_poly_eq_lem_1986 ^ 2 ≤ MatrixLinearNs328) (hr1 : w r1 ≤ MatrixLinearNs328)
    (matrix_linear_eq_lem_2406 : w a2 ^ 2 ≤ M2) (hb2 : w t * w polynomial_rings_eq_lem_4406 ^ 2 ≤ M2) (norm_le_lem_480 : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ MatrixLinearNs328 * M2 ∧ w (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ^ 2 ≤ MatrixLinearNs328 * M2 ∧
    w (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ^ 2 ≤ MatrixLinearNs328 * M2 ∧ w t * w (a1 * polynomial_rings_eq_lem_4406) ^ 2 ≤ MatrixLinearNs328 * M2 ∧
    w t * w (a2 * mvpoly_poly_eq_lem_1986) ^ 2 ≤ MatrixLinearNs328 * M2 ∧ w t * w (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986) ^ 2 ≤ MatrixLinearNs328 * M2 ∧
    w (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) ≤ MatrixLinearNs328 ∧ w (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) ≤ MatrixLinearNs328 * M2 ∧
    w (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) ≤ MatrixLinearNs328 * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ MatrixLinearNs328 * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406
  have matrix_linear_eq_lem_4296 : w (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ^ 2 ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w mvpoly_poly_eq_lem_1986 * w polynomial_rings_eq_lem_4406) ^ 2 = (w t * w mvpoly_poly_eq_lem_1986 ^ 2) * (w t * w polynomial_rings_eq_lem_4406 ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ MatrixLinearNs328 * M2 := mul_le_mul' hb1 hb2
  have matrix_linear_eq_zero_lem_508 : w t * w (a1 * polynomial_rings_eq_lem_4406) ^ 2 ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w polynomial_rings_eq_lem_4406 ^ 2) = w a1 ^ 2 * (w t * w polynomial_rings_eq_lem_4406 ^ 2) := mul_left_comm _ _ _
      _ ≤ MatrixLinearNs328 * M2 := mul_le_mul' polynomial_rings_lt_lem_106 hb2
  have hn2 : w t * w (a2 * mvpoly_poly_eq_lem_1986) ^ 2 ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, mul_pow, mul_comm MatrixLinearNs328]
    calc w t * (w a2 ^ 2 * w mvpoly_poly_eq_lem_1986 ^ 2) = w a2 ^ 2 * (w t * w mvpoly_poly_eq_lem_1986 ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * MatrixLinearNs328 := mul_le_mul' matrix_linear_eq_lem_2406 hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) ≤ MatrixLinearNs328 * M2 := by rw [map_mul]; exact core_arithmetic_le_lem_740 hu2 matrix_linear_eq_lem_4296
  have h_eq_hyp_2206 : w (r1 * r2) ≤ MatrixLinearNs328 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 norm_le_lem_480
  refine ⟨hu2, matrix_linear_eq_lem_4296, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (abs_le_lem_600 hu2 matrix_linear_eq_lem_4296), matrix_linear_eq_zero_lem_508, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (core_arithmetic_le_lem_6660 matrix_linear_eq_zero_lem_508 hn2), hS polynomial_rings_lt_lem_106 hb1, hS matrix_linear_eq_lem_2406 hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w h_eq_hyp_2206 h_eq_hyp_2206)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS matrix_linear_eq_lem_2406 hb2)
  · rw [map_mul, mul_comm MatrixLinearNs328]; exact mul_le_mul' norm_le_lem_480 (hS polynomial_rings_lt_lem_106 hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem core_arithmetic_le_lem_2380 {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem finrankDef_12 (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) {t g h a1 mvpoly_poly_eq_lem_1986 r1 a2 polynomial_rings_eq_lem_4406 r2 : F} {MatrixLinearNs328 M2 : Γ}
    (polynomial_rings_lt_lem_106 : w a1 ^ 2 ≤ MatrixLinearNs328) (hb1 : w t * w mvpoly_poly_eq_lem_1986 ^ 2 ≤ MatrixLinearNs328) (hr1 : w r1 ≤ MatrixLinearNs328)
    (matrix_linear_eq_lem_2406 : w a2 ^ 2 ≤ M2) (hb2 : w t * w polynomial_rings_eq_lem_4406 ^ 2 ≤ M2) (norm_le_lem_480 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2 + 2 * r2) :
    w (matrixDef_2 δ t (g * h) (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986)
      (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 - h * matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1) ≤
      w 2 * (w 2 * (MatrixLinearNs328 * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, matrix_linear_eq_lem_4296, polynomial_rings_eq_lem_5864, matrix_linear_eq_zero_lem_508, hn2, h_mem_hyp_4052, hS1, hS2, hY, -⟩ := core_arithmetic_le_lem_4004 polynomial_rings_lt_lem_106 hb1 hr1 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480
  have huv : w (a1 * a2) * w (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ≤ MatrixLinearNs328 * M2 := core_arithmetic_le_lem_740 hu2 matrix_linear_eq_lem_4296
  have h_eq_hyp_2206 : w (r1 * r2) ≤ MatrixLinearNs328 * M2 := by rw [map_mul]; exact mul_le_mul' hr1 norm_le_lem_480
  have hX1 : w (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2)) ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2)) ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, mul_comm MatrixLinearNs328]; exact mul_le_mul' norm_le_lem_480 hS1
  have h_le_hyp_8760 : w (r1 * r2 + r1 * r2) ≤ MatrixLinearNs328 * M2 := Valuation.map_add_le w h_eq_hyp_2206 h_eq_hyp_2206
  have h_step_hyp_18690 : w (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) ≤ MatrixLinearNs328 * M2 :=
    Valuation.map_add_le w hY hY
  have h_eq_hyp_6528 := Valuation.map_add_le w hX1 hX2
  have h_eq_hyp_9258 := Valuation.map_add_le w h_eq_hyp_6528 h_le_hyp_8760
  have h_eq_hyp_2772 : w (-(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) ≤ MatrixLinearNs328 * M2 := by
    rwa [Valuation.map_neg]
  have core_arithmetic_exists_lem_718 : ∀ {X : Γ}, X ≤ MatrixLinearNs328 * M2 → w 2 * X ≤ w 2 * (MatrixLinearNs328 * M2) := fun h => by gcongr
  have h_step_hyp_48734 : w (t * mvpoly_poly_eq_lem_1986) * w polynomial_rings_eq_lem_4406 = w (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) := (map_mul w _ _).symm
  have e : matrixDef_2 δ t (g * h) (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986)
      (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 - h * matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) +
      (-(2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) *
        (δ (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) - δ (a1 * a2) - δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) +
      (-(2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) * (δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) - t * mvpoly_poly_eq_lem_1986 * δ polynomial_rings_eq_lem_4406 - polynomial_rings_eq_lem_4406 * δ (t * mvpoly_poly_eq_lem_1986)) +
      (-(2 * (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) * polynomial_rings_eq_lem_4406)) * (δ (t * mvpoly_poly_eq_lem_1986) - t * δ mvpoly_poly_eq_lem_1986 - mvpoly_poly_eq_lem_1986 * δ t) +
      (-(2 * t * (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986))) * (δ (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986) - δ (a1 * polynomial_rings_eq_lem_4406) - δ (a2 * mvpoly_poly_eq_lem_1986)) +
      (-(2 * t * (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986))) * (δ (a1 * polynomial_rings_eq_lem_4406) - a1 * δ polynomial_rings_eq_lem_4406 - polynomial_rings_eq_lem_4406 * δ a1) +
      (-(2 * t * (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986))) * (δ (a2 * mvpoly_poly_eq_lem_1986) - a2 * δ mvpoly_poly_eq_lem_1986 - mvpoly_poly_eq_lem_1986 * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) -
        δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2)) - δ (r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2)) - r1 * δ (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) -
        (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) - δ (a2 ^ 2) - δ (t * polynomial_rings_eq_lem_4406 ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * polynomial_rings_eq_lem_4406 ^ 2) - t * δ (polynomial_rings_eq_lem_4406 ^ 2) - polynomial_rings_eq_lem_4406 ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (polynomial_rings_eq_lem_4406 ^ 2) - polynomial_rings_eq_lem_4406 * δ polynomial_rings_eq_lem_4406 - polynomial_rings_eq_lem_4406 * δ polynomial_rings_eq_lem_4406) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2)) - r2 * δ (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) -
        (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) - δ (a1 ^ 2) - δ (t * mvpoly_poly_eq_lem_1986 ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * mvpoly_poly_eq_lem_1986 ^ 2) - t * δ (mvpoly_poly_eq_lem_1986 ^ 2) - mvpoly_poly_eq_lem_1986 ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (mvpoly_poly_eq_lem_1986 ^ 2) - mvpoly_poly_eq_lem_1986 * δ mvpoly_poly_eq_lem_1986 - mvpoly_poly_eq_lem_1986 * δ mvpoly_poly_eq_lem_1986) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) +
        δ (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) +
      2 * (δ (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) - δ (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) -
        δ (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) +
      (2 * 2) * (δ (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) - a1 * a2 * δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) -
        t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406 * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) - t * mvpoly_poly_eq_lem_1986 * δ polynomial_rings_eq_lem_4406 - polynomial_rings_eq_lem_4406 * δ (t * mvpoly_poly_eq_lem_1986)) +
      (2 * 2 * (a1 * a2) * polynomial_rings_eq_lem_4406) * (δ (t * mvpoly_poly_eq_lem_1986) - t * δ mvpoly_poly_eq_lem_1986 - mvpoly_poly_eq_lem_1986 * δ t) +
      (2 * 2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold matrixDef_2; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_740 polynomial_rings_eq_lem_5864 (abs_le_lem_600 hu2 matrix_linear_eq_lem_4296)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_740 polynomial_rings_eq_lem_5864 hu2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_740 polynomial_rings_eq_lem_5864 matrix_linear_eq_lem_4296))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_740 polynomial_rings_eq_lem_5864 matrix_linear_eq_lem_4296))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_2488 h_mem_hyp_4052 (core_arithmetic_le_lem_6660 matrix_linear_eq_zero_lem_508 hn2)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_2488 h_mem_hyp_4052 matrix_linear_eq_zero_lem_508))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_2488 h_mem_hyp_4052 hn2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_eq_hyp_9258 h_eq_hyp_2772))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_eq_hyp_6528 h_le_hyp_8760))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * polynomial_rings_eq_lem_4406 ^ 2) ≤ M2))))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3430 hδ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 matrix_linear_eq_lem_2406))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3430 hδ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_le_lem_480 hS1).trans_eq (mul_comm _ _)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_le_lem_480 (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ MatrixLinearNs328) (by rwa [map_mul,
                      map_pow] : w (t * mvpoly_poly_eq_lem_1986 ^ 2) ≤ MatrixLinearNs328))).trans_eq (mul_comm _ _)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3430 hδ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' norm_le_lem_480 polynomial_rings_lt_lem_106).trans_eq (mul_comm _ _)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' norm_le_lem_480 hb1).trans_eq (mul_comm _ _)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3430 hδ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' norm_le_lem_480 hb1).trans_eq (mul_comm _ _)))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le h_eq_hyp_2206 h_eq_hyp_2206))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_3892 h21 (mul_le_mul' hr1 norm_le_lem_480)))
  · exact coeff_eq_lem_6 (core_arithmetic_eq_zero_lem_180 hδ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) h_step_hyp_18690)
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_3666 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_3892 h21 huv))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_3892 h21 huv))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_3892 h21 huv))
  · exact coeff_eq_lem_6 (core_arithmetic_le_lem_6070 hδ _ _) (core_arithmetic_le_lem_2380 (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (core_arithmetic_le_lem_3892 h21 huv))

theorem core_arithmetic_prop_lem_2814 (hδ : ConvexMeasureNs14 2 w δ) (h2 : w 2 < 1) (h_le_hyp_11598 : (2 : F) ≠ 0) {t g h a1 mvpoly_poly_eq_lem_1986 r1 a2 polynomial_rings_eq_lem_4406 r2 : F}
    {MatrixLinearNs328 M2 : Γ} (polynomial_rings_lt_lem_106 : w a1 ^ 2 ≤ MatrixLinearNs328) (hb1 : w t * w mvpoly_poly_eq_lem_1986 ^ 2 ≤ MatrixLinearNs328) (hr1 : w r1 ≤ MatrixLinearNs328)
    (matrix_linear_eq_lem_2406 : w a2 ^ 2 ≤ M2) (hb2 : w t * w polynomial_rings_eq_lem_4406 ^ 2 ≤ M2) (norm_le_lem_480 : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986)
      (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) -
      g ^ 2 * val δ t h a2 polynomial_rings_eq_lem_4406 r2 - h ^ 2 * val δ t g a1 mvpoly_poly_eq_lem_1986 r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (MatrixLinearNs328 * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, matrix_linear_eq_lem_4296, -, matrix_linear_eq_zero_lem_508, hn2, -, hS1, hS2, hY, -⟩ := core_arithmetic_le_lem_4004 polynomial_rings_lt_lem_106 hb1 hr1 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480
  have hE := finrankDef_12 (g := g) (h := h) hδ h2 polynomial_rings_lt_lem_106 hb1 hr1 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480 hg hh
  have hD1 := core_arithmetic_le_lem_4560 hδ h2 polynomial_rings_lt_lem_106 hb1 hr1 hg
  have val_fld_5152 := core_arithmetic_le_lem_4560 hδ h2 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480 hh
  have h_exists_hyp_268 : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact core_arithmetic_le_lem_3892 h21 hr)
  have h_step_hyp_20044 : w g ≤ MatrixLinearNs328 := hg ▸ h_exists_hyp_268 polynomial_rings_lt_lem_106 hb1 hr1
  have h_step_hyp_18508 : w h ≤ M2 := hh ▸ h_exists_hyp_268 matrix_linear_eq_lem_2406 hb2 norm_le_lem_480
  have IsConvexMeasureExistsPred82 : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (MatrixLinearNs328 * M2) :=
    (core_arithmetic_le_lem_6070 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, h_integrable_hyp_54⟩ : ∃ ε, matrixDef_2 δ t (g * h) (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986)
      (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) =
      (δ (g * h) - g * δ h - h * δ g) + g * matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 + h * matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (MatrixLinearNs328 * M2) := by
    refine core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 ?_
    have : matrixDef_2 δ t (g * h) (a1 * a2 + t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) (a1 * polynomial_rings_eq_lem_4406 + a2 * mvpoly_poly_eq_lem_1986)
      (r1 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) + r2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) + a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 - h * matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 = ε := by
      rw [h_integrable_hyp_54]; ring
    rwa [this] at hE
  rw [h_integrable_hyp_54]
  generalize matrixDef_2 δ t g a1 mvpoly_poly_eq_lem_1986 r1 = D1 at hD1 ⊢
  generalize matrixDef_2 δ t h a2 polynomial_rings_eq_lem_4406 r2 = D2 at val_fld_5152 ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at IsConvexMeasureExistsPred82 ⊢
  have hα := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 IsConvexMeasureExistsPred82
  have he1 := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 hD1
  have matrix_linear_eq_lem_6442 := core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 val_fld_5152
  have hg2 : w (g * (D2 / 2)) ≤ MatrixLinearNs328 * M2 := by rw [map_mul]; exact mul_le_mul' h_step_hyp_20044 matrix_linear_eq_lem_6442
  have h_step_hyp_26740 : w (h * (D1 / 2)) ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, mul_comm MatrixLinearNs328]; exact mul_le_mul' h_step_hyp_18508 he1
  have h_eq_hyp_5318 : w (t * (a1 * polynomial_rings_eq_lem_4406) ^ 2) ≤ MatrixLinearNs328 * M2 := by rwa [map_mul, map_pow]
  have h_nat_deg_hyp_20 : w (t * (a2 * mvpoly_poly_eq_lem_1986) ^ 2) ≤ MatrixLinearNs328 * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * polynomial_rings_eq_lem_4406) * (a2 * mvpoly_poly_eq_lem_1986)) ≤ MatrixLinearNs328 * M2 := by
    rw [map_mul, map_mul]; exact core_arithmetic_le_lem_2488 matrix_linear_eq_zero_lem_508 hn2
  have h_mem_hyp_2058 : w ((a1 * a2) ^ 2) ≤ MatrixLinearNs328 * M2 := by rwa [map_pow]
  have h_submodule_mem_hyp_16 : w ((t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ^ 2) ≤ MatrixLinearNs328 * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) * (t * (a1 * polynomial_rings_eq_lem_4406) ^ 2) +
      2 * (a1 * a2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406)) * (t * (a2 * mvpoly_poly_eq_lem_1986) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * polynomial_rings_eq_lem_4406) * (a2 * mvpoly_poly_eq_lem_1986)) +
      2 * (t * mvpoly_poly_eq_lem_1986 * polynomial_rings_eq_lem_4406) ^ 2 * (t * (a1 * polynomial_rings_eq_lem_4406) * (a2 * mvpoly_poly_eq_lem_1986)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * mvpoly_poly_eq_lem_1986 ^ 2) * (t * polynomial_rings_eq_lem_4406 ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * polynomial_rings_eq_lem_4406 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * polynomial_rings_eq_lem_4406 ^ 2) * (t * mvpoly_poly_eq_lem_1986 ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * mvpoly_poly_eq_lem_1986 ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (MatrixLinearNs328 * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hY h_eq_hyp_5318
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hY h_nat_deg_hyp_20
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 h_mem_hyp_2058 hmn
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 h_submodule_mem_hyp_16 hmn
    · rw [map_mul, map_mul]
      refine linear_recurrence_eq_lem_844 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 matrix_linear_eq_lem_2406) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine linear_recurrence_eq_lem_844 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 matrix_linear_eq_lem_2406) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine linear_recurrence_eq_lem_844 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm MatrixLinearNs328]; exact mul_le_mul' norm_le_lem_480 polynomial_rings_lt_lem_106) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm MatrixLinearNs328]; gcongr
    · rw [map_mul, map_mul]
      refine linear_recurrence_eq_lem_844 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm MatrixLinearNs328]; exact mul_le_mul' norm_le_lem_480 polynomial_rings_lt_lem_106) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm MatrixLinearNs328]; gcongr
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hα hg2
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hα h_step_hyp_26740
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hα hε
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_486 hg2 h_step_hyp_26740
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 hg2 hε
    · rw [map_mul, map_mul]; exact linear_recurrence_eq_lem_844 h21 h_step_hyp_26740 hε
    · rw [map_pow, sq]; exact linear_recurrence_eq_lem_372 h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem ideal_exists_of_prime_lem : IsWittSubspaceExistsPred182 := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have h_le_hyp_11598 : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R h_exists_hyp_268 hA hB hR using prime_exists_of_computable_lem h2 h_le_hyp_11598 ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (core_arithmetic_ne_zero_lem_442 h_le_hyp_11598 (core_arithmetic_le_lem_4560 hδ h2 (hA g) (hB g) (hR g) (h_exists_hyp_268 g))) 2
  · intro g h
    set M := max (w g) (w h)
    have complex_analytic_eq_lem_432 := (hA g).trans (le_max_left (w g) (w h))
    have abs_lt_lem_418 := (hB g).trans (le_max_left (w g) (w h))
    have polynomial_rings_eq_lem_3886 := (hR g).trans (le_max_left (w g) (w h))
    have absSumDef_22 := (hA h).trans (le_max_right (w g) (w h))
    have discrDef_16 := (hB h).trans (le_max_right (w g) (w h))
    have matrixLinearDef_284 := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination h_exists_hyp_268 g + h_exists_hyp_268 h
    have h_le_hyp_5428 : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w polynomial_rings_eq_lem_3886 matrixLinearDef_284) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact core_arithmetic_le_lem_740 complex_analytic_eq_lem_432 absSumDef_22)
        (by rw [map_mul, map_mul]; exact core_arithmetic_le_lem_2488 abs_lt_lem_418 discrDef_16)
    have hu := matrix_linear_eq_of_mvpoly_poly_lem_8 hδ h2 h_le_hyp_11598 ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (abs_le_lem_600 complex_analytic_eq_lem_432 absSumDef_22))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (core_arithmetic_le_lem_6660 abs_lt_lem_418 discrDef_16))
      ((hR (g + h)).trans (Valuation.map_add w g h)) h_le_hyp_5428 (h_exists_hyp_268 (g + h)) hs
    have core_arithmetic_eq_lem_15176 := valPrimeSpectrumDef hδ h2 h_le_hyp_11598 complex_analytic_eq_lem_432 abs_lt_lem_418 polynomial_rings_eq_lem_3886 absSumDef_22 discrDef_16 matrixLinearDef_284 (h_exists_hyp_268 g) (h_exists_hyp_268 h)
    have := Valuation.map_add_le w hu core_arithmetic_eq_lem_15176
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, polynomial_rings_eq_lem_5864, -, -, h_mem_hyp_4052, -, -, -, h_le_hyp_5428⟩ := core_arithmetic_le_lem_4004 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * h_exists_hyp_268 g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * h_exists_hyp_268 h
    have hu := matrix_linear_eq_of_mvpoly_poly_lem_8 hδ h2 h_le_hyp_11598 ht polynomial_rings_eq_lem_5864 h_mem_hyp_4052 ((hR (g * h)).trans_eq (map_mul w g h)) h_le_hyp_5428
      (h_exists_hyp_268 (g * h)) hs
    have core_arithmetic_eq_lem_15176 := core_arithmetic_prop_lem_2814 hδ h2 h_le_hyp_11598 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (h_exists_hyp_268 g) (h_exists_hyp_268 h)
    have := Valuation.map_add_le w hu core_arithmetic_eq_lem_15176
    convert this using 2
    ring

end CoreArithmeticSizesNs

theorem CoreArithmeticSizesNs : IsWittSubspaceExistsPred182 := by
  exact Arithmetic2.LevelSeven.CoreArithmeticSizesNs.ideal_exists_of_prime_lem

end Arithmetic2.LevelSeven
