module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois166
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart13
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleTendsto14Part2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

theorem sum_mem_lem_1200 {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → ArtinGaloisNs950 L} {n m F : ℕ} {Λ : ℝ}
    (h : E.ArtinGaloisStruct502 f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, ∑ l ∈ Finset.range (f a τ j), g (E.IsLogExpLePred8 (τ, j)) (E.artinGaloisDef_298 j) l =
      ∑ V ∈ E.IsSumProdNeZeroPred, ∑ k ∈ Finset.range (E.artinGaloisDef_166 V), ∑ l ∈ Finset.range (E.IsArtinGaloisLtPred58 (sumDef_508 f) V k), g V k l := by
  classical
  have h_le_hyp_4790 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.IsLogExpLePred8 x) (E.artinGaloisDef_298 x.2) l =
        ∑ l ∈ Finset.range (sumDef_508 f x.1 x.2), g (E.IsLogExpLePred8 x) (E.artinGaloisDef_298 x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [sumDef_508, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : sumDef_508 f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718, ∑ l ∈ Finset.range (f a τ j), g (E.IsLogExpLePred8 (τ, j)) (E.artinGaloisDef_298 j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718,
        ∑ l ∈ Finset.range (sumDef_508 f x.1 x.2), g (E.IsLogExpLePred8 x) (E.artinGaloisDef_298 x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => h_le_hyp_4790 (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.IsLogExpLePred8 x, E.artinGaloisDef_298 x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.matrixLinearDef_1342 p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.CoreArithmeticNs2718 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.artin_galois_lt_lem_254 x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.artin_galois_lt_lem_284 hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.CoreArithmeticNs2718 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.artin_galois_lt_lem_254 x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.artin_galois_lt_lem_284 hp.1 hp.2
    have h2 := E.artin_galois_lt_lem_254 (E.matrixLinearDef_1342 V k) hlt
    rw [hT] at h2
    obtain ⟨h_step_hyp_34306, h2b⟩ := h2
    have schemes_curves_mem_lem_272 : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.prop_fld_324])).1
      (Nat.lt_succ_iff.1 hp.2)
    have core_arithmetic_eq_lem_1694 : E.artinGaloisDef_298 (E.matrixLinearDef_1342 V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.prop_fld_324])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd h_step_hyp_34306
    simp only [matrixLinearDef_1342] at hsnd core_arithmetic_eq_lem_1694
    have hmul : E.artinGaloisDef_298 (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.artinGaloisDef_298 (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.prop_fld_324]) hmul
    simp only [matrixLinearDef_1342, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.CoreArithmeticNs2718 := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.artin_galois_lt_lem_254 x hx2
    simp only [IsArtinGaloisLtPred58, if_pos h2, h1]

theorem artin_galois_prop_lem_2568 (g : ArtinGaloisNs950 L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : ConvexMeasureNs1540 E.w E.sc m q) : E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred g) q := ⟨h1, h2, h3, ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg, hq⟩

theorem artin_galois_eq_lem_1920 {m F q : ℕ} (h : E.IsArtinGaloisLePred72 m (2 * F) q) : E.SchemesCurvesNs40 m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have h_le_hyp_12376 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ h_le_hyp_12376 (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
      _ ≤ q := h2

theorem artin_galois_le_lem_376 {g g' : ArtinGaloisNs950 L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.sumDef_312 g V ≤ E.sumDef_312 g' V := by
  unfold sumDef_312
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem artin_galois_eq_zero_lem_302 (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : towerBound → convexMeasureDef_696 E.w.D q) :
    E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j 0)) q X = 0 := by
  have h0 : E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j 0) = 0 := by
    funext τ' k μ
    simp [IsSubmoduleIffPred, artinGaloisDef_1080]
  rw [h0]
  exact E.ℛ.zero q X

theorem artin_galois_eq_zero_lem_490 : norm_integral_eq_of_measurable_lem (0 : E.w.W.M.F) = 0 := dist_self _

theorem card_eq_zero_lem_24 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [ConvexMeasureIncNs.b, ConvexMeasureIncNs.norm_iff_lem, Place.b, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  exact PlacedTensorLiouville.CoreArithmeticNs176.core_arithmetic_eq_zero_lem_78 _ _

theorem card_le_lem_112 {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 ≤ E.Z ^ (κ + 2) ∧
      (E.IsSumProdNeZeroPred.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.artinGaloisDef_610 ∧ E.artinGaloisDef_610 ≤ 1 := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_step_hyp_49662 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.finrank_card_le_lem_2, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.core_arithmetic_le_lem_6742)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have h_eq_hyp_3408 : (E.CoreArithmeticNs2718 : ℝ) ≤ E.Z := by
    have hK : (E.CoreArithmeticNs2718 : ℝ) ≤ E.g.K := by
      rw [E.matrix_linear_eq_lem_10742]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.prop_fld_1156)
      nlinarith [(Nat.cast_nonneg E.CoreArithmeticNs2718 : (0 : ℝ) ≤ E.CoreArithmeticNs2718)]
    exact hK.trans E.core_arithmetic_ne_lem_180
  have hη := E.g.val_fld_6058
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.prop_fld_1156
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.CoreArithmeticNs2718 ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.IsSumProdNeZeroPred.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.CoreArithmeticNs2718 : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold IsSumProdNeZeroPred
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718 := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold artinGaloisDef_610
    nlinarith
  · unfold artinGaloisDef_610
    nlinarith [E.prop_fld_1272]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
