import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs
open NumberField Height MvPolynomial Module

namespace AbelianHeightsNs334

theorem discr_abs_le_lem_22 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem witt_subspace_le_lem_94 {F : Type} [Field F] [NumberField F] {ι B : Type} (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ IsMvpolyPolyFinPlaceExistsPred2 β Λ x := by
  unfold IsMvpolyPolyFinPlaceExistsPred2
  apply finsum_nonneg
  intro w
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem abelian_heights_le_lem_218 {q m m' : ℕ} (h : m ≤ m') : abelianHeightsDef_808 q m ≤ abelianHeightsDef_808 q m' := by
  unfold abelianHeightsDef_808 IsFinrankNeZeroPred
  gcongr

theorem abelian_heights_le_lem_866 (e : ℕ → ℕ) (n : ℕ) :
    (n + 1) * abelianHeightsDef_638 (abelianHeightsDef_772 e (abelianHeightsDef_302 n) (abelianHeightsDef_302 n)) ≤ MatrixLinearNs108 e n := by
  unfold MatrixLinearNs108
  omega

theorem abelian_heights_le_lem_578 (e : ℕ → ℕ) (n : ℕ) : abelianHeightsDef_302 n + 1 + 8 * (n + 1) ^ 3 ≤ MatrixLinearNs108 e n := by
  unfold MatrixLinearNs108
  omega

theorem abelian_heights_le_lem_1096 (e : ℕ → ℕ) {n N : ℕ} (hN : N ≤ n) :
    abelianHeightsDef_302 n + 1 + abelianHeightsDef_808 3 (N + 2) * (N + 1) ≤ MatrixLinearNs108 e n := by
  have h : abelianHeightsDef_808 3 (N + 2) * (N + 1) ≤ abelianHeightsDef_808 3 (n + 2) * (n + 1) :=
    Nat.mul_le_mul (abelian_heights_le_lem_218 (by omega)) (by omega)
  unfold MatrixLinearNs108
  omega

theorem abelian_heights_le_lem_510 {h r q t R c m : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ m) (hh : 0 ≤ h) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (ht : 0 ≤ t) (H : q * r * h ≤ t * h + R + q / m * c) : (r - t) * h ≤ R + c := by
  have h1 : q * ((r - t) * h) ≤ R + q / m * c := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hq) ht) hh]
  have h2 : q / m * c ≤ q * c := mul_le_mul_of_nonneg_right (div_le_self (by linarith) hm) hc
  have h3 : R ≤ q * R := by nlinarith [mul_nonneg (sub_nonneg.2 hq) hR]
  have h4 : q * ((r - t) * h) ≤ q * (R + c) := by nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem abelian_heights_le_lem_752 {a h n I X Y S : ℝ} (ha : a ≤ n) (hn : 0 ≤ n) (hh : 0 ≤ h) (hI : h ≤ I * X) (hX : 0 ≤ X)
    (hXY : X ≤ Y) (hI0 : 0 ≤ I) (hS : (n + 1) * I ≤ S) : a * h ≤ S * Y := by
  have h1 : a * h ≤ n * h := mul_le_mul_of_nonneg_right ha hh
  have h2 : n * h ≤ n * (I * X) := mul_le_mul_of_nonneg_left hI hn
  have h3 : (n + 1) * I * X ≤ S * X := mul_le_mul_of_nonneg_right hS hX
  have h4 : S * X ≤ S * Y := mul_le_mul_of_nonneg_left hXY (by nlinarith)
  nlinarith [mul_nonneg hI0 hX]

theorem abelian_heights_prop_lem_110 (hS : MatrixLinearNs320) (combinatoricsGraphDef_72 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : IsMvpolyPolyLogHeightExistsPred28 combinatoricsGraphDef_72 𝒟 e B C) : IsMvpolyPolyLogHeightExistsPred44 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C) := by
  intro n ι τ F _ _ _ _ Λ ρ s z hd hp hι hτ hρ hm hW hk hΛ hz hA
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have h_lt_hyp_894 : 0 ≤ coeffHeight ρ := logHeight_nonneg _
  have h_le_hyp_11494 : 0 ≤ coeffHeight s.σ := logHeight_nonneg _
  have hP := witt_subspace_le_lem_94 (fun _ : τ => ()) Λ z
  have hD := discr_abs_le_lem_22 F
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have val_fld_5594 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ s.m := by exact_mod_cast s.pos
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have artin_galois_eq_lem_8704 : (s.k / s.m : ℝ) ≤ n := by
    rw [div_le_iff₀ (by linarith)]
    have : (s.k : ℝ) ≤ n := by exact_mod_cast hk
    nlinarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have h_le_hyp_6554 : (0 : ℝ) ≤ (abelianHeightsDef_302 n : ℝ) := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ 8 * ((n : ℝ) + 1) ^ 3 := by positivity
  rcases hL n ι τ F Λ ρ z hd hp (by omega) (by omega)
      (fun i => let ⟨δ, hδ, h⟩ := hρ i; ⟨δ, by omega, h⟩) hΛ hz with hI | ⟨q, y, hq, hy, hli, mvpoly_poly_submodule_exists_lem_6⟩
  · have hS1 : ((n : ℝ) + 1) * (abelianHeightsDef_638 (abelianHeightsDef_772 e (abelianHeightsDef_302 n) (abelianHeightsDef_302 n)) : ℝ) ≤ MatrixLinearNs108 e n := by
      exact_mod_cast abelian_heights_le_lem_866 e n
    have := abelian_heights_le_lem_752 (a := (s.k / s.m - 1 / (n + 1) : ℝ)) (by linarith) core_arithmetic_le_lem_1142 h0 hI (add_nonneg h_lt_hyp_894 core_arithmetic_exists_lem_828)
      (Y := coeffHeight ρ + coeffHeight s.σ + finrank ℚ F) (by linarith) (Nat.cast_nonneg _) hS1
    linarith
  · have hH := hS n ι τ F Λ ρ s z q y hτ hm hW hΛ hA hy hli
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hS2 : ((abelianHeightsDef_302 n : ℝ) + 1 + 8 * ((n : ℝ) + 1) ^ 3) ≤ MatrixLinearNs108 e n := by
      exact_mod_cast abelian_heights_le_lem_578 e n
    have key := abelian_heights_le_lem_510 (r := (s.k / s.m : ℝ)) (c := coeffHeight s.σ) polynomial_rings_eq_lem_774 hm1 h0
      (R := ((abelianHeightsDef_302 n : ℝ) + 1) * coeffHeight ρ + IsMvpolyPolyFinPlaceExistsPred2 (fun _ => ()) Λ z +
        lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + lift e C n (finrank ℚ F) +
        8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F)
      (by have := mul_nonneg (add_nonneg h_le_hyp_6554 zero_le_one) h_lt_hyp_894; have := mul_nonneg hn3 core_arithmetic_exists_lem_828; linarith) h_le_hyp_11494 matrix_linear_exists_lem_1318 (by
          rw [mul_div_assoc] at hH
          linarith)
    have a1 : ((abelianHeightsDef_302 n : ℝ) + 1) * coeffHeight ρ ≤ MatrixLinearNs108 e n * coeffHeight ρ :=
      mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_894
    have a2 : coeffHeight s.σ ≤ MatrixLinearNs108 e n * coeffHeight s.σ :=
      le_mul_of_one_le_left h_le_hyp_11494 (by linarith)
    have a3 : 8 * ((n : ℝ) + 1) ^ 3 * finrank ℚ F ≤ MatrixLinearNs108 e n * finrank ℚ F :=
      mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_exists_lem_828
    linarith

theorem abelian_heights_prop_lem_572 (h_eq_hyp_8652 : IsMvpolyPolyLogHeightNeZeroPred2) (combinatoricsGraphDef_72 : Prop) (𝒟 : Set ℕ) (e : ℕ → ℕ) (B C : ℕ → ℕ → ℕ)
    (hL : IsMvpolyPolyLogHeightExistsPred28 combinatoricsGraphDef_72 𝒟 e B C) : IsMvpolyPolyLogHeightNeZeroPred4 combinatoricsGraphDef_72 𝒟 (MatrixLinearNs108 e) (lift e B) (lift e C) := by
  intro n N F _ _ Λ G z hd hp hN hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hΛ hz
  have h0 : 0 ≤ logHeight z := logHeight_nonneg z
  have h_ne_zero_hyp_1506 : 0 ≤ coeffHeight (fun _ : Unit => G) := logHeight_nonneg _
  have hP := witt_subspace_le_lem_94 (fun _ : Fin 3 => ()) (Λ : Set (Fin 3)) z
  have hD := discr_abs_le_lem_22 F
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hBD : (0 : ℝ) ≤ lift e B n (finrank ℚ F) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) hD
  have val_fld_5594 : (0 : ℝ) ≤ lift e C n (finrank ℚ F) := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_le_hyp_12796 : (N : ℝ) ≤ n := by exact_mod_cast hN
  have h_card_le_hyp_262 : (Λ.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ Λ
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  rcases hL n Unit (Fin 3) F (Λ : Set (Fin 3)) (fun _ => G) z hd (hp.imp id fun h => by simp [h])
      (by simp) (by simp) (fun _ => ⟨N, by omega, hG⟩) (fun l hl => hΛ l hl) (fun _ => hz) with
    hI | ⟨q, y, hq, hy, hli, mvpoly_poly_submodule_exists_lem_6⟩
  · have hS1 : ((n : ℝ) + 1) * (abelianHeightsDef_638 (abelianHeightsDef_772 e (abelianHeightsDef_302 n) (abelianHeightsDef_302 n)) : ℝ) ≤ MatrixLinearNs108 e n := by
      exact_mod_cast abelian_heights_le_lem_866 e n
    have := abelian_heights_le_lem_752 (a := (N - 3 + Λ.card - 1 / (n + 1) : ℝ)) (by linarith) core_arithmetic_le_lem_1142 h0 hI (add_nonneg h_ne_zero_hyp_1506 core_arithmetic_exists_lem_828)
      (Y := coeffHeight (fun _ : Unit => G) + finrank ℚ F) le_rfl (Nat.cast_nonneg _) hS1
    linarith
  · obtain ⟨polynomial_rings_eq_lem_774, hHL⟩ := h_eq_hyp_8652 N F Λ G z q y hG polynomial_rings_eq_of_mvpoly_poly_lem_560 hΛ hz hq hy hli
    have h_step_hyp_16228 : (q : ℝ) = 1 := by exact_mod_cast polynomial_rings_eq_lem_774
    rw [h_step_hyp_16228] at mvpoly_poly_submodule_exists_lem_6
    have hK : (((abelianHeightsDef_302 n + 1 + abelianHeightsDef_808 3 (N + 2) * (N + 1) : ℕ)) : ℝ) ≤ MatrixLinearNs108 e n := by
      exact_mod_cast abelian_heights_le_lem_1096 e hN
    push_cast at hK hHL
    have a1 : ((abelianHeightsDef_302 n : ℝ) + 1 + (abelianHeightsDef_808 3 (N + 2) : ℝ) * ((N : ℝ) + 1)) *
        (coeffHeight (fun _ : Unit => G) + finrank ℚ F) ≤
        MatrixLinearNs108 e n * (coeffHeight (fun _ : Unit => G) + finrank ℚ F) :=
      mul_le_mul_of_nonneg_right hK (add_nonneg h_ne_zero_hyp_1506 core_arithmetic_exists_lem_828)
    have a2 : (0 : ℝ) ≤ ((abelianHeightsDef_302 n : ℝ) + 1) * finrank ℚ F :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) core_arithmetic_exists_lem_828
    linarith

end AbelianHeightsNs334

theorem combinatorics_graph_eq_lem_5220 : AbelianHeightsNs334 := fun hS h_eq_hyp_8652 combinatoricsGraphDef_72 𝒟 e B C hL =>
  ⟨AbelianHeightsNs334.abelian_heights_prop_lem_110 hS combinatoricsGraphDef_72 𝒟 e B C hL, AbelianHeightsNs334.abelian_heights_prop_lem_572 h_eq_hyp_8652 combinatoricsGraphDef_72 𝒟 e B C hL⟩

end Arithmetic2.AbelianHeightsStateNs
