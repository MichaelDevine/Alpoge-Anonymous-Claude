module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2674
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLog
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart21
public import Proofs.ConvexMeasure.FieldSumExists126
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart40
public import Proofs.CoreArithmetic.CoreArithmeticNs1092CoreArithmetic2432
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart13

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_184 (hR : AnalyticZeroFree.Field.Quantitative.IsPrimeCardExistsPred2 L) : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) (sc sc' : CoreArithmeticNs3364)
    (g : CoreArithmeticNs2422) (p₀ : CoreArithmeticNs226 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328)
    (C : Chain2 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.MatrixLinearNs364 w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (MatrixLinearNs1768 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.CoreArithmeticNs3984 k) sc'.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀)
      (MatrixLinearNs1444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.ArtinGaloisNs814 sc'.ω τ' (G.M k) sc'.n (C.S r τ').convex_measure_eq_lem_2594 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : towerBound → convexMeasureDef_696 w.D (G.CoreArithmeticNs3984 k)), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((MatrixLinearNs1768 r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.artinGaloisDef_44, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.artinGaloisDef_1328 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
        ((MatrixLinearNs1444 (G.n - k) k τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M k) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 k o))) →
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N₀ (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o))
             (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => (MatrixLinearNs1444 G.n 0 τ').Y fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, h_eq_hyp_6070⟩ := artin_galois_prop_lem_2674 hR
  obtain ⟨c₂, h_coeff_eq_hyp_48⟩ := artin_galois_lt_lem_260 hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 core_arithmetic_le_lem_1142 prop_fld_1538 MatrixLinearNs1768 MatrixLinearNs1444 matrix_eq_zero_lem_168 N₀ _ hN₀ h_step_hyp_37122 hA κ hκ h_le_hyp_8556 hpos
  obtain ⟨A, h_ne_zero_hyp_1368, h_mem_hyp_808, h_mem_hyp_2498⟩ := hA
  have hF₁ : G.MatrixLinearNs364 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.artin_galois_prop_lem_4 (by omega)
  have hF₂ : G.MatrixLinearNs364 w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.artin_galois_prop_lem_4 (by omega)
  have h_step_hyp_56898 : G.MatrixLinearNs364 w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.artin_galois_prop_lem_4 (by omega)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_14216 : (100 : ℝ) ≤ sc'.T := sc'.artin_galois_le_lem_1846
  have h_ne_zero_hyp_1696 : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    rw [hd, w.finrank_card_le_lem_2]
    exact_mod_cast Module.finrank_pos
  have h_card_le_hyp_408 : d ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ sc'.T := hF.exp_eventually_lem_18.2.2.2
  have h_ne_hyp_148 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := le_trans core_arithmetic_eq_lem_3242 h_card_le_hyp_408
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact h_le_hyp_13716
  have h_card_eq_hyp_86 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.finrank_card_le_lem_2]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have h_lt_hyp_562 : sc'.T ^ 4 ≤ (G.u : ℝ) := h_step_hyp_56898.card_le_fld_26
  have h_lt_hyp_156 : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) h_lt_hyp_562
  have h_le_hyp_11628 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have h_eq_hyp_2426 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_156]
    have h_eq_hyp_5498 : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans h_le_hyp_11628 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := h_eq_hyp_5498.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left h_lt_hyp_562 (by positivity)
  have h_lt_hyp_1856 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have h_le_hyp_5852 : (G.N : ℝ) * w.artinGaloisDef_1328 ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_1856, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact h_mem_hyp_2498
  set h_step_hyp_36 : ℝ := (G.n : ℝ) / G.u + G.N * w.artinGaloisDef_1328 ^ 2 * A * N₀ / G.M 0 with h_eq_hyp_2388
  have h_le_hyp_2222 : 0 ≤ h_step_hyp_36 := by positivity
  have h_le_hyp_10426 : h_step_hyp_36 ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have h_lt_hyp_1052 : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans h_le_hyp_13692 (le_self_pow₀ val_fld_5822 (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : h_step_hyp_36 ≤ 1 / 2 := le_trans h_le_hyp_10426 h_lt_hyp_1052
  obtain ⟨gc, coreArithmeticDef_1412, matrix_linear_mem_lem_2216, h_mem_hyp_1758, h_exists_hyp_348⟩ := G.disjoint_exists_lem_14 hN₀ h_ne_zero_hyp_1368 h_mem_hyp_808
  have hB := h_eq_hyp_6070 w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ MatrixLinearNs1768 MatrixLinearNs1444
  have hsplit := artin_galois_le_lem_3746 w G C hF core_arithmetic_le_lem_1142 MatrixLinearNs1444
  have hB' : dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂
        G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂
        G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)))
        ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.norm_iff_lem p₀).abs_eq_zero_lem_218 _ _).1.trans (FilteredRingGrading.abs_le_lem_1176 (w.norm_iff_lem p₀).convex_measure_eq_lem_1214 _ _)).trans ?_
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, Real.coe_toNNReal _ h_ne_zero_hyp_1696, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit h_ne_zero_hyp_1696
    have h2 := dist_triangle ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (G.IsArtinGaloisEqPred2220 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444 ⊞₂
        G.IsArtinGaloisLtPred64 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444)))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.coreArithmeticDef_534 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1444))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768))
    linarith
  have hS : ∀ j < G.N, dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • (gc j • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)))
      ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    h_coeff_eq_hyp_48 w sc' g p₀ τ₀ τ₁ (G.artinGaloisDef_912 j hj) C G₀ e₀ ε₀ (hF₂.artinGaloisDef_912 j hj) MatrixLinearNs1768 (gc j) (fun k hk => (matrix_linear_mem_lem_2216 j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
    nlinarith
  have h_mem_hyp_1064 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := artin_galois_prop_lem_96 w sc' g p₀ G C MatrixLinearNs1768 MatrixLinearNs1444 core_arithmetic_le_lem_1142 N₀ gc coreArithmeticDef_1412 h_exists_hyp_348 (fun j hj => h_mem_hyp_1758.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos h_mem_hyp_1064 hu
  have hvol := ((w.norm_iff_lem p₀).abs_eq_zero_lem_218
    (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) 0).2.1
  have h_card_hyp_92 : Real.log (Fintype.card (convexMeasureDef_696 w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact h_step_hyp_37122
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have prop_fld_734 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have hsum := AnalyticZeroFree.Field.Quantitative.log_le_of_card_lem w p₀ _ hvol (fun (j : Fin G.N) => coreArithmeticDef_1412 j) h_mem_hyp_1758 val_fld_2864.le h_card_hyp_92 hε prop_fld_734 (fun j => hcop j j.2)
  have hX : norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold CoreArithmeticNs3528.matrixLinearDef_1008
    have h0 := AnalyticZeroFree.core_arithmetic_eq_zero_lem_848 (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 => (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (G.X h_step_hyp_13470.1))
        = dist (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ Finset.univ) fun h_step_hyp_13470 => (MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (G.X h_step_hyp_13470.1))
            (core_arithmetic_prop_lem_1546 (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ h_step_hyp_13470 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((MatrixLinearNs1768 (G.n - h_step_hyp_13470.1) h_step_hyp_13470.1 h_step_hyp_13470.2).Y (G.X h_step_hyp_13470.1)) 0 :=
          sum_le_lem_206 _ _ _
      _ ≤ ∑ h_step_hyp_32664 ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun h_step_hyp_13470 h_step_hyp_41374 => matrix_eq_zero_lem_168 _ _ _ _
            (G.galois_eq_lem_12 (Finset.mem_range.1 (Finset.mem_product.1 h_step_hyp_41374).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [h_card_eq_hyp_86]
  have hD : dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) Chain2.o ≤
      g.β * norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
    rw [(w.norm_iff_lem p₀).abs_eq_zero_lem_38]
    calc norm_integral_eq_of_measurable_lem (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768).matrix_linear_eq_lem_3254
        ≤ norm_integral_eq_of_measurable_lem (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) :=
          FilteredRingGrading.matrix_linear_le_lem_668 (w.norm_iff_lem p₀).convex_measure_eq_lem_1214 _
      _ = g.β * norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) := by
          rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_ne_zero_hyp_1696]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos val_fld_2864 a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ val_fld_5822 hab
  have h_le_hyp_14896 : coreArithmeticDef_620 h_step_hyp_36 sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : h_step_hyp_36 ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans h_le_hyp_10426 (key _ _ (by norm_num))
    have h_step_hyp_16180 : h_step_hyp_36 * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc h_step_hyp_36 * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right h_le_hyp_10426 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := ArtinGaloisNs980.artin_galois_le_lem_1834 h_le_hyp_2222 hε.le hu hx h_step_hyp_16180
    linarith
  have hF0 : 0 ≤ coreArithmeticDef_620 h_step_hyp_36 sc'.T := Real.sqrt_nonneg _
  have h_log_le_hyp_924 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have h_log_hyp_118 : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) h_lt_hyp_562
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) h_le_hyp_14216
    linarith
  have h_det_hyp_42 : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [CoreArithmeticNs3528.M, CoreArithmeticNs3528.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have h_le_hyp_3986 : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) h_det_hyp_42
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
  have h_eq_hyp_1548 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have h_le_hyp_7224 : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg h_eq_hyp_1548 core_arithmetic_exists_lem_828) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left h_le_hyp_3986 core_arithmetic_exists_lem_828
    have matrix_linear_eq_lem_662 : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right h_eq_hyp_1548 core_arithmetic_eq_lem_3242
  have h_step_hyp_58330 : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact h_le_hyp_8556
  have h_step_hyp_61424 : 0 ≤ norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768) := dist_nonneg
  exact CoreArithmeticNs1092.core_arithmetic_prop_lem_2432 (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := coreArithmeticDef_620 h_step_hyp_36 sc'.T)
    (X := norm_integral_eq_of_measurable_lem (G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768))
    (D := dist ((w.norm_iff_lem p₀).nu_2 (g.β.toNNReal • G.matrixLinearDef_1008 w (fun r τ' => (C.S r τ').convex_measure_eq_lem_2594) MatrixLinearNs1768)) Chain2.o)
    (h_le_hyp_6258 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (h_step_hyp_20110 := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.artinGaloisDef_1328) h_le_hyp_13692 hT' hN1 hN2 hβ matrix_linear_eq_zero_lem_1192 h_eq_hyp_1548 hnm h_le_hyp_7224 hκ h_step_hyp_58330 hF0 h_le_hyp_14896 h_step_hyp_61424 hX
    dist_nonneg hD le_rfl le_rfl (by linarith) h_card_hyp_30 hsum

end AnalyticZeroFree.Field.CoreArithmeticNs3528
