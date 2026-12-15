module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart5
public import Proofs.ArtinGalois.QuantitativeCardLt12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2588
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L}

theorem convex_measure_exists_lem_366 {n n' : ℕ} {b : ℕ → ℝ → ℝ≥0} (h : ConvexMeasureNs1910 n b) (hn : n ≤ n') : ConvexMeasureNs1910 n' b :=
  ⟨h.1, h.2.1, h.2.2.1, fun k hk => h.2.2.2 k (le_trans hn hk)⟩

theorem card_abs_prod_le_lem_4 : (Finset.univ : Finset (L ≃ₐ[ℚ] L)).card ≤ Fintype.card w.D := by
  rw [Finset.card_univ, w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

theorem card_le_lem_236 {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} {m : ℕ} {a : ConvexMeasureNs884 L} (hc : 1 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) : (Fintype.card w.D : ℝ) / sc.lo ≤ sc.τ := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, hW⟩, h_mem_hyp_660⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW
  have hT := sc.artin_galois_le_lem_1846
  have prop_fld_2202 : w.artinGaloisDef_1328 ^ 10 ≤ sc.T := h_mem_hyp_660.2.2
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have hcc : w.artinGaloisDef_1328 ≤ w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ hc1 (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
  have hβ : sc.T ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h_ne_zero_hyp_1696 : 0 < g.β := by linarith
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5822
  have h_le_hyp_12984 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_mem_hyp_3552 (by omega)
  have hlo : g.β * sc.T ≤ sc.lo := h_le_hyp_12984.trans h_le_hyp_10894
  have h_le_hyp_15048 : 0 < sc.lo := by nlinarith
  rw [div_le_iff₀ h_le_hyp_15048]
  have hinv : g.β⁻¹ * g.β = 1 := inv_mul_cancel₀ h_ne_zero_hyp_1696.ne'
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h1 : (Fintype.card w.D : ℝ) ≤ sc.T := by linarith
  have h2 : sc.T = g.β⁻¹ * (g.β * sc.T) := by rw [← mul_assoc, hinv, one_mul]
  have h3 : g.β⁻¹ * (g.β * sc.T) ≤ sc.τ * sc.lo :=
    mul_le_mul h_mem_hyp_2884 hlo (by positivity) h_le_hyp_8702.le
  linarith


theorem artin_galois_le_lem_28 {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) : 1 ≤ sc.lo := by
  obtain ⟨-, -, g, ⟨⟨-, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  exact (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ val_fld_5822)).trans h_le_hyp_10894

theorem artin_galois_prop_lem_2242 {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} (R : ArtinGaloisNs36 w sc c B) {m q n : ℕ} [NeZero q]
    {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) (hn : n ≤ m)
    {submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ coreArithmeticDef_782 τ₁ ε₁ : ℝ} {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (h_step_hyp_57296 : (L ≃ₐ[ℚ] L) → w.W.M.F)
    (h_eq_hyp_8354 : ∀ τ, (h_step_hyp_57296 τ).integrable_integral_eq_of_tendsto_lem = 0) (happ : ∀ τ, w.ConvexMeasureNs14 (h_step_hyp_57296 τ) submoduleAbsDef_18 matrixDetMatrixDef_18 e₁)
    (hnm : ∀ τ, w.WittSubspaceNs1054 sc.ω n (a τ) τ X (h_step_hyp_57296 τ) coreArithmeticDef_782 τ₁ ε₁)
    (hst : ∀ τ, ConvexMeasureNs1910 n (a τ)) (hR1 : 1 ≤ submoduleAbsDef_18) (hB0 : 0 ≤ matrixDetMatrixDef_18) (he₁ : 0 < e₁) (h_le_hyp_11430 : e₁ ≤ 1)
    (heN : 0 ≤ coreArithmeticDef_782) (hε0 : 0 ≤ ε₁) (hε : (Fintype.card w.D : ℝ) * ε₁ ≤ 1 / 20)
    (hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ τ₁) {S₀ AbelianHeightsNs252 S : ℝ}
    (h_eq_hyp_2056 : S₀ = (Fintype.card w.D : ℝ) * (submoduleAbsDef_18 + 2))
    (h_eq_hyp_7448 : AbelianHeightsNs252 = (Fintype.card w.D : ℝ) * matrixDetMatrixDef_18 +
      w.artinGaloisDef_1328 * (Fintype.card w.D : ℝ) * S₀ * Real.log (2 * S₀ / e₁))
    (hS : S = 2 * S₀ + sc.G + 2 * sc.e)
    (h_step_hyp_27026 : (Fintype.card w.D : ℝ) * (8 * S₀ * (Fintype.card w.D : ℝ) ^ 3 * AbelianHeightsNs252) / sc.e ^ 3 ≤ sc.ω.Λ)
    (h_step_hyp_48482 : (Fintype.card w.D : ℝ) * (AbelianHeightsNs252 + sc.G + w.artinGaloisDef_1328 * S * (2 * S / sc.e)) /
      (sc.e ^ 2 / (8 * S) * sc.ω.Λ) ≤ 1 / 2) :
    dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ => h_step_hyp_57296 τ) (R.matrix_linear_exists_lem_470 a q X) ≤
      70 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * coreArithmeticDef_782 + 13 * sc.e := by
  classical
  have h_step_hyp_3828 := card_le_lem_236 hc ha
  have h_le_hyp_3136 := artin_galois_le_lem_28 ha
  obtain ⟨g, h_step_hyp_6722, -, -⟩ := ha.2.2
  have hω : w.ArtinGaloisNs846 sc.ω := h_step_hyp_6722.2.2.1.artin_galois_le_lem_506
  have hcard := card_abs_prod_le_lem_4 (w := w)
  have hN : 1 ≤ Fintype.card w.D := w.card_le_lem_8
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have he := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  rw [h_eq_hyp_7448] at h_step_hyp_27026
  obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 Finset.univ hcard hN (fun τ => h_step_hyp_57296 τ) (fun _ => 1) sc.ω hω
    (fun τ _ => h_eq_hyp_8354 τ) (fun τ _ => happ τ) (fun _ _ => le_rfl) hR1 hB0 he₁ h_le_hyp_11430 he
    h_eq_hyp_2056 h_step_hyp_27026
  simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
  rw [← h_eq_hyp_7448] at h_eq_hyp_6110
  have h_step_hyp_38256 := ConvexMeasureNs10.matrix_linear_mem_lem_1724 (ω := sc.ω) (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun _ => ε₁)
    (fun τ P => ∀ E : towerBound → ZMod ((P : ℕ) ^ n), w.ConvexMeasureNs1418 P n τ₁ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ) (X o)) →
      dist (w.zmodZmodDef P (h_step_hyp_57296 τ)) (w.combinatoricsGraphDef_32.cone_2 P n (a τ) E) ≤ coreArithmeticDef_782)
    fun τ _ => hnm τ
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_38256
  have matrix_linear_mem_lem_1702 := R.prop_fld_2346 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith) (fun _ => ha) (fun _ => hq) (fun _ => hX)
    (fun _ => le_rfl)
  obtain ⟨-, -, h_le_hyp_5486⟩ := matrix_linear_mem_lem_1702
  have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) h_step_hyp_38256 h_step_hyp_568) h_le_hyp_5486
  have h_lt_hyp_1920 : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 ha.1 ha.2.1
  have hnn' : n ≤ (CoreArithmeticNs3364.depth sc m).n := by rw [h_lt_hyp_1920]; exact hn
  have h_card_le_hyp_260 : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hcard
  have key : sc.ω.ConvexMeasureNs2124 ((Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) fun P =>
      dist (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun τ => h_step_hyp_57296 τ)) (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) ≤
        20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * coreArithmeticDef_782 + 2 * sc.e := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 ?_ ?_
    · have := mul_le_mul_of_nonneg_right h_card_le_hyp_260 hε0
      linarith
    rintro P h_step_hyp_36616 ⟨⟨hN', hM'⟩, hT'⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω h_step_hyp_36616
    haveI : NeZero ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_hyp_49020 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P h_step_hyp_36616).2
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    have h_mem_hyp_3346 : ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ sc.Y ^ m := by
      rw [h_lt_hyp_1920]; exact pow_le_pow_left₀ hP0.le h_step_hyp_49020 m
    have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := le_trans (pow_nonneg hP0.le _) h_mem_hyp_3346
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have polynomial_rings_eq_lem_774 : sc.Y ^ m * sc.lo ≤ q := hq.1
    have h_eq_hyp_1520 : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by
      have : ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by nlinarith
      exact_mod_cast this
    have h_le_hyp_10292 : MatrixLinearNs1134 fun o (_ : Unit) => X o :=
      PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.funUnique Unit _).symm
    obtain ⟨E, h_step_hyp_57612, h_eq_hyp_6414⟩ := w.card_zmod_eq_of_prime_lem_6 (ν := Unit) hSp (CoreArithmeticNs3364.depth sc m).n (q := fun _ => q) q h_eq_hyp_1520
      (fun _ => le_rfl) (fun _ => X) h_le_hyp_10292
    have h_step_hyp_32250 : MatrixLinearNs1134 fun o (i : Unit × (L ≃ₐ[ℚ] L)) => E i o := by convert h_step_hyp_57612
    have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) : ℝ) / q ≤
        (Fintype.card w.D : ℝ) / sc.lo := by
      rw [div_le_div_iff₀ polynomial_rings_eq_lem_1442 (by linarith)]
      push_cast
      have h1 : ((P : ℕ) : ℝ) ^ (CoreArithmeticNs3364.depth sc m).n * sc.lo ≤ q := by nlinarith
      have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
      nlinarith
    have hy := hT' E ⟨h_step_hyp_57612, fun α τ' => (h_eq_hyp_6414 α τ').trans (h_sum_hyp_8.trans h_step_hyp_3828)⟩
    simp only [one_smul, Finset.univ_unique, convex_measure_mem_lem_64] at hy
    have h_step_hyp_19264 : ∀ α : Unit × (L ≃ₐ[ℚ] L), ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a α.2) :=
      fun α => convex_measure_exists_lem_366 (hst α.2) hnn'
    have hci : (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ))) =
        core_arithmetic_prop_lem_1546 Finset.univ fun α : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a α.2) (E α) :=
      w.convex_measure_eq_of_prime_zmod_lem_46 P _ (fun α : Unit × (L ≃ₐ[ℚ] L) => a α.2) h_step_hyp_19264 E h_step_hyp_32250
        (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (fun τ => ((), τ)) (fun i _ j _ h => congrArg Prod.snd h)
        (fun α h => absurd rfl (h α.2 (Finset.mem_univ _)))
    have val_fld_5684 : ∀ τ : L ≃ₐ[ℚ] L,
        dist (w.zmodZmodDef P (h_step_hyp_57296 τ)) (w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ))) ≤ coreArithmeticDef_782 := by
      intro τ
      have h_mem_hyp_1912 : MatrixLinearNs1134 (E ((), τ)) := AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 h_step_hyp_32250 ((), τ)
      have val_fld_2826 : MatrixLinearNs1134 (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) n ∘ E ((), τ)) :=
        h_mem_hyp_1912.comp (inj_zmod_eq_lem_18 (p := (P : ℕ)) hnn')
      have h_step_hyp_26672 : ∀ o, E ((), τ) o = w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (τ • w.artinGaloisDef_1058 1 X o) →
          (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) n ∘ E ((), τ)) o = w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ) (X o)) := by
        intro o h
        have e : τ • w.artinGaloisDef_1058 1 X o = core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ) (X o) := (w.artin_galois_eq_lem_4820 τ X o).symm
        simp only [Function.comp_apply, h, e, PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef]
        rw [ZMod.natCast_val, ← w.zmod_eq_lem_788 hSp hnn', ZMod.castHom_apply]
      have hpr : card_abs_prod_le_lem (fun o => (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) n ∘ E ((), τ)) o ≠ w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem τ) (X o))) ≤
          card_abs_prod_le_lem (fun o => E ((), τ) o ≠ w.matrix_linear_exists_lem_470 P (CoreArithmeticNs3364.depth sc m).n (τ • w.artinGaloisDef_1058 1 X o)) :=
        MeasureTheory.measureReal_mono (fun o h h' => h (h_step_hyp_26672 o h')) (MeasureTheory.measure_ne_top _ _)
      have hcone : w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ)) =
          w.combinatoricsGraphDef_32.cone_2 P n (a τ) (PlacedTensorLiouville.MatrixLinearNs370.zmodZmodDef (P : ℕ) n ∘ E ((), τ)) := by
        unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
        by_cases h7 : 7 ≤ (P : ℕ)
        · simp only [dif_pos h7]
          rw [(AnalyticZeroFree.Cone.convex_measure_eq_lem_5850 (w.combinatoricsGraphDef_32.sys P h7) (hst τ) hnn' h_mem_hyp_1912).2]
        · simp only [dif_neg h7]
      rw [hcone]
      exact hN' τ (Finset.mem_univ _) _ ⟨val_fld_2826, hpr.trans ((h_eq_hyp_6414 () τ).trans (h_sum_hyp_8.trans hτ))⟩
    have hsum : dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.zmodZmodDef P (h_step_hyp_57296 τ))
        (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ))) ≤
          (Fintype.card w.D : ℝ) * coreArithmeticDef_782 := by
      refine (sum_le_lem_206 _ _ _).trans ?_
      calc (∑ τ : L ≃ₐ[ℚ] L, dist (w.zmodZmodDef P (h_step_hyp_57296 τ))
            (w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ))))
          ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, coreArithmeticDef_782 := Finset.sum_le_sum fun τ _ => val_fld_5684 τ
        _ ≤ (Fintype.card w.D : ℝ) * coreArithmeticDef_782 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h_card_le_hyp_260 heN
    have hy' : dist (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ)))
        (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) ≤ sc.e := by
      rw [hci]
      exact (dist_comm _ _).trans_le hy
    have h4 := dist_triangle4 (w.zmodZmodDef P (core_arithmetic_prop_lem_1546 Finset.univ fun τ => h_step_hyp_57296 τ))
      (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.zmodZmodDef P (h_step_hyp_57296 τ))
      (core_arithmetic_prop_lem_1546 Finset.univ fun τ => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a τ) (E ((), τ)))
      (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X))
    refine h4.trans ?_
    have h5 := add_le_add (add_le_add hM' hsum) hy'
    refine h5.trans (le_of_eq ?_)
    ring
  have hy := R.approx X ha hq hX
  have hS0 : 0 ≤ S₀ := by rw [h_eq_hyp_2056]; positivity
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith
  have h_lt_hyp_2038 : 0 < S := by rw [hS]; positivity
  have hK : 0 < sc.e ^ 2 / (8 * S) := by positivity
  have hd' := w.sqrt_le_of_card_lem (S := S) (K := sc.e ^ 2 / (8 * S)) (η := 20 * (Fintype.card w.D : ℝ) * e₁ + (Fintype.card w.D : ℝ) * coreArithmeticDef_782 + 2 * sc.e) (ε := (Fintype.card w.D : ℝ) * ε₁ + sc.e + 1 / 10) h_eq_hyp_6110 hy he (by rw [hS]; linarith) (by rw [hS]; linarith) hK sc.ω hω key
    (by linarith)
  have hsq : Real.sqrt (8 * S * (sc.e ^ 2 / (8 * S))) = sc.e := by
    rw [show 8 * S * (sc.e ^ 2 / (8 * S)) = sc.e ^ 2 by field_simp]
    exact Real.sqrt_sq he.le
  rw [hsq] at hd'
  have val_fld_6406 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he.le (by nlinarith)
  have hde : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := by positivity
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2588
