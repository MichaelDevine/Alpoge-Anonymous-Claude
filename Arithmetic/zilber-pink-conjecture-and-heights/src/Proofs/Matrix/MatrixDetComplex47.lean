import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixComplex
import Proofs.Matrix.MatrixDetComplexMem
import Proofs.MvPolynomial.MvpolyMatrixDet75

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs602

open Metric Finset

noncomputable section

variable {n : ℕ}

def matrixDef_195 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem eq_of_matrix_lem_203 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixDef_264 0 (matrixDef_195 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem eq_of_matrix_lem_900 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : matrixDef_264 1 (matrixDef_195 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem aux_eq_lem_3600 (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, matrixDef_264 s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [matrixDef_264, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem aux_sym_1295 {P : AuxStruct203 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : AuxStruct10 P S i k i' k' v1 v2) :
    (∀ s ∈ AuxNs78 S i k i' k', P.e s = 0) ∨ ∃ aux_sym_10302 : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ aux_sym_10302 * X < u.im}.Finite ∧
      ({u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ aux_sym_10302 * X < u.im}.ncard : ℝ) ≤ aux_sym_10302 := by
  by_cases h0 : ∀ s ∈ AuxNs78 S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, aux_sym_2136⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ AuxNs78 S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (aux_sym_3256 P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero aux_sym_2136
  have h_step_6837 : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have h_step_16059 : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases h_step_6837 with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases h_step_16059 with hp | hp
  · obtain ⟨C, hC⟩ := aux_sym_1422.H.aux_lem_16029 n P (AuxNs78 S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          matrixDetComplexDef_46 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → matrixDef_149 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := aux_sym_1422.H.aux_lem_16029 n P (AuxNs78 S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          matrixDetComplexDef_46 g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → matrixDef_149 g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem aux_decl_21 {P : AuxStruct203 n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : AuxStruct10 P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (matrixDetComplexDef_30 P i k i' k' X).Finite ∧ ((matrixDetComplexDef_30 P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨aux_sym_2359, T1, aux_sym_446⟩ := aux_sym_10209 hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨aux_sym_6541, h_step_48365⟩ := aux_sym_1422.H.aux_lem_21042 n P
  obtain ⟨aux_sym_10302, hCF⟩ : ∃ aux_sym_10302 : ℝ, (∀ s ∈ AuxNs78 S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ aux_sym_10302 * X < u.im}.Finite ∧
      ({u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ aux_sym_10302 * X < u.im}.ncard : ℝ) ≤ aux_sym_10302 := by
    rcases aux_sym_1295 hs with h | ⟨aux_sym_10302, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨aux_sym_10302, Or.inr h⟩
  have hK0 : 0 ≤ |aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|aux_sym_10302| + |aux_sym_2359| * (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have h_step_24650 : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have h_step_8441 : ∀ u ∈ matrixDetComplexDef_30 P i k i' k' X, ∃ x : Fin 8 → ℤ, ((matrixDef_264 0 x).det : ℝ) ≤ X ∧
      ((matrixDef_264 1 x).det : ℝ) ≤ X ∧ matrixDetComplexDef_46 (matrixDef_264 0 x) (P.β u i) (P.β u k) ∧
      matrixDetComplexDef_46 (matrixDef_264 1 x) (P.β u i') (P.β u k') ∧ (i = k → matrixDef_149 (matrixDef_264 0 x)) ∧
      (i' = k' → matrixDef_149 (matrixDef_264 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨matrixDef_195 g g', ?_⟩
    rw [eq_of_matrix_lem_203, eq_of_matrix_lem_900]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! aux_sym_2789 hxf using h_step_8441
  have h_step_16161 : T1 ≤ max (max ⌈(|aux_sym_6541| + 1) * X ^ 2⌉₊ ⌈(|aux_sym_10302| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_2148 : (|aux_sym_6541| + 1) * X ^ 2 ≤
      ((max (max ⌈(|aux_sym_6541| + 1) * X ^ 2⌉₊ ⌈(|aux_sym_10302| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_507 : (|aux_sym_10302| + 1) * X ≤
      ((max (max ⌈(|aux_sym_6541| + 1) * X ^ 2⌉₊ ⌈(|aux_sym_10302| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_45282 : ((max (max ⌈(|aux_sym_6541| + 1) * X ^ 2⌉₊ ⌈(|aux_sym_10302| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|aux_sym_6541| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|aux_sym_10302| + 1) * X by positivity)
    have aux_sym_8407 := abs_nonneg aux_sym_6541
    have aux_sym_6691 := abs_nonneg aux_sym_10302
    have aux_sym_5404 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set aux_sym_6854 : ℕ := max (max ⌈(|aux_sym_6541| + 1) * X ^ 2⌉₊ ⌈(|aux_sym_10302| + 1) * X⌉₊) (max T1 2) with h_step_30236
  have aux_sym_5406 : (aux_sym_6854 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (aux_sym_6854 : ℝ) ^ (21 * (ε / 42)) ≤ ((|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) h_step_45282 (by positivity)
      _ = (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul h_step_24650.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h_step_38751 : ∀ (Sub : Finset ℂ), (aux_sym_2359 * (aux_sym_6854 : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |aux_sym_2359| * ((|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2359) (by positivity)).trans
      (mul_le_mul_of_nonneg_left aux_sym_5406 (abs_nonneg _))
  have hsplit : (|aux_sym_10302| + |aux_sym_2359| * (|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |aux_sym_10302| * X ^ ε + |aux_sym_2359| * ((|aux_sym_6541| + |aux_sym_10302| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have h_step_15232 : |aux_sym_10302| ≤ |aux_sym_10302| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply le_of_complex_finset_lem
  intro aux_sym_4990 h_step_52683
  have hbound : ∀ u ∈ aux_sym_4990, ∀ j, |(aux_sym_2789 u j : ℝ)| ≤ (aux_sym_6854 : ℝ) := by
    intro u hu j
    have hu' := h_step_52683 hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := aux_eq_lem_3600 (aux_sym_2789 u) j
    rw [← hab]
    have aux_sym_2965 : |(matrixDef_264 s (aux_sym_2789 u) a b : ℝ)| ≤ aux_sym_6541 * X ^ 2 := by
      fin_cases s
      · exact h_step_48365 X u (matrixDef_264 0 (aux_sym_2789 u)) i k hX hu'.1 hm hd a b
      · exact h_step_48365 X u (matrixDef_264 1 (aux_sym_2789 u)) i' k' hX hu'.1 hm' hd' a b
    have : aux_sym_6541 * X ^ 2 ≤ (|aux_sym_6541| + 1) * X ^ 2 := by nlinarith [le_abs_self aux_sym_6541]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ aux_sym_4990 → ((∀ s ∈ AuxNs78 S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (aux_sym_6854 : ℝ)) → AuxNs327 P S i k i' k' Sub aux_sym_2789 aux_sym_6854 := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (h_step_52683 (hsub hu)).1, fun u hu => (hxf u (h_step_52683 (hsub hu))).2.2.1,
      fun u hu => (hxf u (h_step_52683 (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (h_step_52683 (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (h_step_52683 (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ AuxNs78 S i k i' k', P.e s = 0
  · have hc := aux_sym_446 aux_sym_6854 aux_sym_4990 aux_sym_2789 h_step_16161 (mk aux_sym_4990 (subset_refl _) (Or.inl hz)) (of_complex_lem_244 _ _ (by norm_num) _ _)
    have := h_step_38751 aux_sym_4990
    have : 0 ≤ |aux_sym_10302| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨h_step_30989, h_step_9216⟩ := hF X hX
    have hl := aux_sym_446 aux_sym_6854 (aux_sym_4990.filter (fun u => u.im ≤ (aux_sym_6854 : ℝ))) aux_sym_2789 h_step_16161
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (of_complex_lem_244 _ _ (by norm_num) _ _)
    have h_step_38765 : ((aux_sym_4990.filter (fun u => ¬ u.im ≤ (aux_sym_6854 : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ matrixDetComplexDef_30 P i k i' k' X ∧ aux_sym_10302 * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨h_step_52683 hu'.1, ?_⟩
      have h1 : aux_sym_10302 * X ≤ (|aux_sym_10302| + 1) * X := by nlinarith [le_abs_self aux_sym_10302]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((aux_sym_4990.filter (fun u => ¬ u.im ≤ (aux_sym_6854 : ℝ))).card : ℝ) ≤ aux_sym_10302 := by
      have := Set.ncard_le_ncard h_step_38765 h_step_30989
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) h_step_9216
    have hu : aux_sym_4990 ⊆ aux_sym_4990.filter (fun u => u.im ≤ (aux_sym_6854 : ℝ)) ∪ aux_sym_4990.filter (fun u => ¬ u.im ≤ (aux_sym_6854 : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (aux_sym_6854 : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have h_step_48366 : (aux_sym_4990.card : ℝ) ≤ ((aux_sym_4990.filter (fun u => u.im ≤ (aux_sym_6854 : ℝ))).card : ℝ) +
        ((aux_sym_4990.filter (fun u => ¬ u.im ≤ (aux_sym_6854 : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := h_step_38751 aux_sym_4990
    have := le_abs_self aux_sym_10302
    linarith

end

end aux_sym_1422.H.AuxNs602

namespace aux_sym_1422.H

theorem aux_lem_10144 : aux_sym_428 := by
  intro n P S i k i' k' v1 v2 hc hI h_step_20312 hv1 h_step_33785 h_step_28602 h_step_23446 aux_sym_3543 ε hε
  exact AuxNs602.aux_decl_21 ⟨hc, hI, h_step_20312, hv1, h_step_33785, h_step_28602, h_step_23446, aux_sym_3543⟩ ε hε

end aux_sym_1422.H
