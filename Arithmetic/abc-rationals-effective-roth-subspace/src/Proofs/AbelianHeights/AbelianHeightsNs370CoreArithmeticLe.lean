import Proofs.AbelianHeights.TowerConstantsMvpolyPolyPred112

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.AbelianHeightsNs370
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Height
open Fintype (card)

theorem core_arithmetic_le_lem_6308 {σ : Type} {X b b' : ℕ} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X) (hb : b ≤ b')
    (h : WittSubspaceNs940.ConvexMeasurePermNs X b P) :
    WittSubspaceNs940.ConvexMeasurePermNs X b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right hX hb)⟩

theorem matrix_linear_le_lem_2 (A L : ℕ) (h : A ≤ L) : 2 * (2 ^ 2 ^ L + 2 ^ A) + 2 ≤ 2 ^ 2 ^ (L + 2) := by
  have h1 : 2 ^ A ≤ 2 ^ 2 ^ L :=
    Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.lt_two_pow_self (n := L)).le)
  have h2 : 2 ^ 2 ^ (L + 2) = (2 ^ 2 ^ L) ^ 4 := by
    rw [pow_add, pow_mul]
    norm_num
  have hu : 2 ≤ 2 ^ 2 ^ L := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  rw [h2]
  generalize 2 ^ 2 ^ L = u at h1 hu ⊢
  have h3 : 8 ≤ u ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ u ^ 3 := Nat.pow_le_pow_left hu 3
  have h4 : u ^ 4 = u ^ 3 * u := by ring
  rw [h4]
  nlinarith

theorem abelian_heights_le_lem_1052 (A : ℕ) : A + 1 ≤ 2 ^ (4 * A + 4) :=
  calc A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self (n := A)
    _ ≤ 2 ^ (4 * A + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem abelian_heights_le_lem_860 (A L : ℕ) : 2 * A + 1 ≤ artinGaloisDef_780 A L := by
  unfold artinGaloisDef_780 PolynomialRingsNs1930.AbelianHeightsNs338.wittSubspaceDef_372
  have hK := abelian_heights_le_lem_1052 A
  generalize 2 ^ (4 * A + 4) = K at hK ⊢
  have h3 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  calc 2 * A + 1 ≤ 10 ^ 12 * (K + 1) := by omega
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 := Nat.mul_le_mul_left _ h3
    _ = 10 ^ 12 * (K + 1) ^ 3 * 1 * 1 := by ring
    _ ≤ 10 ^ 12 * (K + 1) ^ 3 * 1 * (L + 2 + 1) := Nat.mul_le_mul_left _ (by omega)

theorem abelian_heights_le_lem_268 (A L m : ℕ) : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A L := by
  have h1 := abelian_heights_le_lem_860 A L
  have h2 : artinGaloisDef_780 A L ≤ 2 ^ 2 ^ artinGaloisDef_780 A L := by
    generalize artinGaloisDef_780 A L = n
    exact (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := n)).le)
  generalize 2 ^ 2 ^ artinGaloisDef_780 A L = N at h2
  have hA : A ≤ 2 ^ A := (Nat.lt_two_pow_self (n := A)).le
  calc 2 * A ^ 2 ≤ 2 * (2 ^ A) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
    _ = 2 ^ (2 * A + 1) := by ring
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (h1.trans h2)
    _ ≤ (m + 2) ^ N := Nat.pow_le_pow_left (by omega) N

theorem abelian_heights_le_of_log_lem_8 {A L m X : ℕ} {J : ℝ} (hX : 2 ≤ X)
    (matrix_eq_zero_lem_168 : ((m + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A L : ℕ) * Real.log X ≤ J) : (A : ℝ) ^ 2 ≤ J := by
  have h1 : 2 * A ^ 2 ≤ (m + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A L := abelian_heights_le_lem_268 A L m
  have hl : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have h2 := Real.log_two_gt_d9
  generalize (m + 2) ^ 2 ^ 2 ^ artinGaloisDef_780 A L = T at h1 matrix_eq_zero_lem_168
  have h_eq_hyp_8490 : 2 * (A : ℝ) ^ 2 ≤ T := by exact_mod_cast h1
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ Real.log 2 := by linarith
  nlinarith [mul_le_mul h_eq_hyp_8490 hl h_ne_zero_hyp_608 hT, sq_nonneg (A : ℝ)]

theorem sum_prop_of_mvpoly_poly_lem_4 {A n : ℕ} {J : ℝ} (hA : 1 ≤ A) (matrix_eq_zero_lem_168 : 1 ≤ J) (hn : n ≤ A + 1) :
    (n : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) ≤
        ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J := by
  have h1 : ((A + 1 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := A)
  have h2 : ((2 : ℕ) : ℝ) ≤ ((2 ^ A : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ 2 ^ A from (Nat.pow_le_pow_right (by norm_num) hA : 2 ^ 1 ≤ 2 ^ A))
  have hn' : (n : ℝ) ≤ (A : ℝ) + 1 := by exact_mod_cast hn
  push_cast at h1 h2 ⊢
  have e : (2 : ℝ) ^ (4 * A + 4) = ((2 : ℝ) ^ A) ^ 4 * 16 := by ring
  rw [e]
  generalize (2 : ℝ) ^ A = a at h1 h2 ⊢
  have hA' : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (a + 2) * (A * (a * J) + 1) ≤ 2 * a * (2 * a ^ 2 * J) := by
    have : A * (a * J) + 1 ≤ 2 * a ^ 2 * J := by
      have haJ : 0 ≤ a * J := mul_nonneg (by linarith) (by linarith)
      have t1 : (A : ℝ) * (a * J) ≤ a * (a * J) := mul_le_mul_of_nonneg_right (by linarith) haJ
      have t2 : J ≤ a * J := le_mul_of_one_le_left (by linarith) (by linarith)
      have matrix_linear_le_lem_2088 : a * J ≤ a * (a * J) := le_mul_of_one_le_left haJ (by linarith)
      have matrix_linear_lt_lem_352 : a * (a * J) = a ^ 2 * J := by ring
      linarith
    have : a + 2 ≤ 2 * a := by linarith
    apply mul_le_mul <;> nlinarith
  calc (n : ℝ) * ((a + 2) * (A * (a * J) + 1)) ≤ a * (2 * a * (2 * a ^ 2 * J)) := by
        apply mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    _ ≤ a ^ 4 * 16 * J := by nlinarith [sq_nonneg a, pow_pos (show (0:ℝ) < a by linarith) 4]

theorem abelian_heights_prop_lem_176 {s κ m : ℕ} {J : ℝ} (t : Fin s → ℚ) (a : Fin s) (hκ : 1 ≤ κ) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (ha : t a = 0) :
    WittSubspaceNs940.IsMvpolyPolyInfPlaceExistsPred10 κ m J t := by
  classical
  refine ⟨X a, X_ne_zero a, ⟨?_, fun d => ?_⟩, by simpa using ha⟩
  · rw [totalDegree_X]; exact hκ
  · rw [MvPolynomial.X, coeff_monomial]
    split_ifs <;> simp [Arithmetic2.artinGaloisDef, matrix_eq_zero_lem_168]

end ExplicitBounds.CountingFieldsBounds.TowerConstants.AbelianHeightsNs370

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic2 Arithmetic2.V Arithmetic2.V.WittSubspaceNs878 MvPolynomial Height
open Fintype (card)

theorem log_le_lem_820 : AbelianHeightsNs370 := by
  intro mvpolyPolyDef_368 wittSubspaceDef_534 mono height convexMeasureDef_208
  intro A L m X s ι Φ _ _ e ρ y ξ J hA h_le_hyp_11758 hs hX hρ het hξ hy matrix_eq_zero_lem_168
  classical
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8) matrix_eq_zero_lem_168
  by_cases hz : ∃ a, y (e a) = 0
  · obtain ⟨a, ha⟩ := hz
    exact Or.inr (AbelianHeightsNs370.abelian_heights_prop_lem_176 (y ∘ e) a Nat.one_le_two_pow h_lt_hyp_1466 ha)
  push_neg at hz
  obtain ⟨v, r, ρ', x, V, f, core_arithmetic_eq_lem_15176, hr, hsr, h_le_hyp_10960, h_step_hyp_5298, hx0, htan, hxe, hf, hP⟩ :=
    mvpolyPolyDef_368 X (2 ^ 2 ^ L) (2 ^ A) s ι Φ e ρ y ξ hX hρ het hξ hz
  by_cases hF : IsMvpolyPolyPropPred112 ξ y v (2 * J)
  · exact Or.inl ⟨v, core_arithmetic_eq_lem_15176, hF⟩
  right
  have h_le_hyp_9748 : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  have hA1 : 1 ≤ A := by omega
  have hsq := AbelianHeightsNs370.abelian_heights_le_of_log_lem_8 (A := A) (L := L) (m := m) hX matrix_eq_zero_lem_168
  have hJ1 : 1 ≤ J := le_trans (one_le_pow₀ (by exact_mod_cast hA1)) hsq
  have det_eq_lem_132 : (s : ℝ) ^ 2 ≤ J :=
    le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ A)) 2) hsq
  have hg := wittSubspaceDef_534 s {i // aeval y (ξ i) ≠ 0} (fun i => aeval y (ξ i.1))
    (Matrix.of fun a i => mvpolyPolyDerivDef_50 y (v a) (ξ i.1)) (2 * J) (fun i => i.2) hF
  have hxf : x ∘ f = fun i => aeval y (ξ i.1) := funext fun i => (hf i).1
  have h_step_hyp_4658 : V.submatrix id f = Matrix.of fun a i => mvpolyPolyDerivDef_50 y (v a) (ξ i.1) := by
    ext a i
    simp [(hf i).2 a]
  have hg' : PolynomialRingsNs1930.AbelianHeightsNs338.IsInfPlaceFinPlaceFinrankExistsPred4 (x ∘ f) (V.submatrix id f) (2 * J - (s : ℝ) ^ 2) :=
      by
    rw [hxf, h_step_hyp_4658]
    exact hg
  have h_step_hyp_7594 : PolynomialRingsNs1930.AbelianHeightsNs338.IsInfPlaceFinPlaceFinrankExistsPred4 x V (J / ((1 : ℕ) : ℝ)) :=
    mono (Fin s) _ _ f x V _ _ (by rw [Nat.cast_one, div_one]; linarith) hg'
  have hb : ∀ l, logHeight₁ (x l) ≤ ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) := by
    intro l
    obtain ⟨P, hPb, hPx⟩ := hP l
    rw [hPx]
    refine (height _ ι y P _ hPb hy).trans ?_
    have h_le_hyp_12378 : (card ι : ℝ) ≤ A := by exact_mod_cast (by omega : card ι ≤ A)
    have h0 : (0 : ℝ) ≤ 2 ^ A * J := by positivity
    gcongr
  have hsum : ∑ l, logHeight₁ (x l) ≤ ((2 ^ (4 * A + 4) : ℕ) : ℝ) * J :=
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : Fin s ⊕ Fin r,
          ((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1) :=
          Finset.sum_le_sum fun l _ => hb l
      _ = ((s + r : ℕ) : ℝ) * (((2 ^ A + 2 : ℕ) : ℝ) * (A * (2 ^ A * J) + 1)) := by simp
      _ ≤ _ := AbelianHeightsNs370.sum_prop_of_mvpoly_poly_lem_4 hA1 hJ1 (by omega)
  have hrel := convexMeasureDef_208 (2 ^ (4 * A + 4)) 1 (L + 2) m one_pos Nat.one_le_two_pow s r X ρ' x V J hs hr
    ((hsr.trans (by omega)).trans (AbelianHeightsNs370.abelian_heights_le_lem_1052 A)) hX
    (fun i => ⟨AbelianHeightsNs370.core_arithmetic_le_lem_6308 (by omega) (AbelianHeightsNs370.matrix_linear_le_lem_2 A L h_le_hyp_11758) (h_le_hyp_10960 i).1,
        (h_le_hyp_10960 i).2⟩)
    h_step_hyp_5298 hx0 htan matrix_eq_zero_lem_168 hsum h_step_hyp_7594
  have hxy : (fun i => x (.inl i)) = y ∘ e := funext hxe
  rw [hxy] at hrel
  exact hrel

end ExplicitBounds.CountingFieldsBounds.TowerConstants
