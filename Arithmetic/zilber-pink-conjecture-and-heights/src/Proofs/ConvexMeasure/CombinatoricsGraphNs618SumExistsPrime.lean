module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMatrixPart4
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure1232
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart10
public import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private lemma sum_exists_of_prime_card_lem {Θ : Type} [Fintype Θ] [Nonempty Θ] (ω : ConvexMeasureNs10) (CoreArithmeticNs3170 : Θ → Nat.Primes → Prop)
    (mvpoly_poly_det_exists_lem_2 : Θ → Nat.Primes → ℝ) {o K : ℝ} (hK : 0 ≤ K)
    (h1 : ∀ P ∈ ω.S, ((Finset.univ.filter fun θ => ¬ CoreArithmeticNs3170 θ P).card : ℝ) / Fintype.card Θ ≤ o)
    (h2 : ∀ P ∈ ω.S, (∑ θ, if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else 0) / Fintype.card Θ ≤ o) :
    ∃ θ, ∑ P ∈ ω.S, ω.w P * (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K) ≤ (1 + K) * o := by
  have h_le_hyp_1950 : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  have hc : ∀ P ∈ ω.S, ∑ θ, (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K) ≤ (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
    intro P hP
    have e1 : ∀ θ, (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K) =
        (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else 0) + (if ¬ CoreArithmeticNs3170 θ P then K else 0) := by
      intro θ
      by_cases h : CoreArithmeticNs3170 θ P <;> simp [h]
    have e2 : ∑ θ, (if ¬ CoreArithmeticNs3170 θ P then K else 0) =
        ((Finset.univ.filter fun θ => ¬ CoreArithmeticNs3170 θ P).card : ℝ) * K := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun θ _ => e1 θ), Finset.sum_add_distrib, e2]
    have a1 := h1 P hP
    have a2 := h2 P hP
    rw [div_le_iff₀ h_le_hyp_1950] at a1 a2
    have a3 := mul_le_mul_of_nonneg_right a1 hK
    nlinarith
  have hsum : ∑ θ, ∑ P ∈ ω.S, ω.w P * (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K) ≤ ∑ h_step_hyp_13814 : Θ, (1 + K) * o := by
    have matrix_linear_eq_lem_9940 : ∑ h_step_hyp_13814 : Θ, (1 + K) * o = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [matrix_linear_eq_lem_9940, Finset.sum_comm]
    calc ∑ P ∈ ω.S, ∑ θ, ω.w P * (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K)
        = ∑ P ∈ ω.S, ω.w P * ∑ θ, (if CoreArithmeticNs3170 θ P then mvpoly_poly_det_exists_lem_2 θ P else K) := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ P ∈ ω.S, ω.w P * ((Fintype.card Θ : ℝ) * ((1 + K) * o)) :=
          Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hc P hP) (ω.nonneg P)
      _ = (Fintype.card Θ : ℝ) * ((1 + K) * o) := by rw [← Finset.sum_mul, ω.artin_galois_eq_of_sum_lem_26, one_mul]
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨θ, hθ⟩

set_option maxHeartbeats 800000 in
theorem CombinatoricsGraphNs232.convex_measure_prop_of_measurable_log_lem_2 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {V : Fin 2 → towerBound → 𝓞 L} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ} {o : ℝ} {Hn : ℕ} {t₀ lam σ : ℝ}
    (core_arithmetic_exists_lem_630 : w.TensorLiouvilleStruct48 ω S n V γ e i₀ o Hn t₀ lam σ) (ho : o ≤ S⁻¹ ^ 8) (ht₀ : S ^ 4 ≤ t₀) (h_le_hyp_7642 : t₀ ≤ lam)
    (val_fld_4140 : lam ≤ G)
    (hσ : 1 ≤ σ) (h_log_height_hyp_40 : σ ≤ S) (h_le_hyp_10888 : Real.log Hn ≤ S) (h_step_hyp_26646 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e)
    (he : e ≤ 1) (hi₀ : i₀ + 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : ConvexMeasureNs1910 i₀ om) (h_lt_hyp_1790 : ∀ i μ, (om i μ : ℝ) ≤ S - 1)
    (val_fld_2332 : ∀ i μ, (om i μ : ℝ) ≤ om (i + 1) μ + max (γ μ) 0)
    (hlip : ∀ i μ μ', 0 < μ → 0 < μ' → |(om i μ : ℝ) - om i μ'| ≤ S * |Real.log μ - Real.log μ'|)
    (ht : w.ArtinGaloisNs2378 ω S n (fun _ => ![om, om]) V) {B e' : ℝ} (hB₀ : 0 ≤ B) (hB : B ≤ G) (matrix_linear_eq_zero_lem_1192 : e' ≤ 3 / 2)
    (h : w.ConvexMeasureNs1088 ω S n (fun _ => ![om, om]) V B e') :
    w.ConvexMeasureNs1088 ω S n (fun _ => ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om]) V
      (B + S ^ 30 + 4 * w.artinGaloisDef_1328 * lam * (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) ^ 2 * Real.log (2 * Hn))
      (e' + 2 / S) := by
  classical
  have hq := hreg.1
  obtain ⟨h_le_hyp_1344, h_step_hyp_57512, h_log_le_hyp_990, h_le_hyp_8320⟩ := hq
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have h_mem_hyp_1054 : w.artinGaloisDef_1328 ≤ S := hreg.artin_galois_le_lem_1856
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := le_trans (Nat.cast_nonneg _) w.finrank_card_le_lem_22
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have val_fld_2938 : 1 ≤ G := by
    have : (1 : ℝ) ≤ S ^ 50 := one_le_pow₀ hS1
    linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  obtain ⟨y, f, hy, core_arithmetic_eq_zero_lem_46, h_step_hyp_41832, hf⟩ := h
  set ρ₀ : ℝ := 40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 with h_step_hyp_24812
  have h_log_le_hyp_1046 : 0 ≤ Real.log (σ * G ^ 2) := Real.log_nonneg (by nlinarith)
  have h_le_hyp_1488 : 4 ≤ ρ₀ := by nlinarith
  have h_le_hyp_7566 : ρ₀ ≤ 200 * S ^ 2 := AnalyticZeroFree.ConvexMeasureNs1440.val_le_lem_112 h_le_hyp_1344 val_fld_2938 h_log_le_hyp_990 hσ h_log_height_hyp_40
  have ht' : w.ArtinGaloisNs2378 ω S n (fun _ => ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om]) V :=
    ConvexMeasureNs2216.convex_measure_eq_of_galois_measurable_lem w h_step_hyp_26646 hγ he₀ hi₀ hom h_lt_hyp_1790 ht
  obtain ⟨Θ, _, _, D, hD⟩ := core_arithmetic_exists_lem_630 om hom (fun i μ => by linarith [h_lt_hyp_1790 i μ]) val_fld_2332 hlip
  have h_step_hyp_10822 : ∀ P ∈ ω.S, ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), w.CombinatoricsGraphNs150 P n (tau_2 S) E V ∧
      (∑ θ, if (D θ).CoreArithmeticNs3170 P then
          dist ((D θ).IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] E))
            (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] E)
        else 0) / Fintype.card Θ ≤ o := fun P hP => (hD P hP).2
  choose! MatrixLinearNs1772 h_step_hyp_12922 using h_step_hyp_10822
  set K : ℝ := S ^ 3 + ρ₀ + 5 + S ^ 2 with h_step_hyp_26958
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨θ, hθ⟩ := sum_exists_of_prime_card_lem ω (fun θ P => (D θ).CoreArithmeticNs3170 P)
    (fun θ P => dist ((D θ).IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] (MatrixLinearNs1772 P)))
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P))) hK0 (fun P hP => (hD P hP).1)
    (fun P hP => (h_step_hyp_12922 P hP).2)
  set h_eq_hyp_9770 := D θ with h_step_hyp_29374
  have h_le_hyp_14858 : 1 ≤ t₀ := by
    have : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    linarith
  have h_ne_zero_hyp_750 : 0 < t₀ := by linarith
  have h_le_hyp_11608 : 0 < lam := by linarith
  have core_arithmetic_eq_lem_17526 : (h_eq_hyp_9770.k : ℝ) * t₀ = lam := h_eq_hyp_9770.prop_fld_1626
  have core_arithmetic_exists_lem_758 : 0 < (h_eq_hyp_9770.k : ℝ) := by
    by_contra hc
    have : (h_eq_hyp_9770.k : ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg _)
    rw [this, zero_mul] at core_arithmetic_eq_lem_17526
    linarith
  have schemes_curves_mem_lem_272 : 1 ≤ h_eq_hyp_9770.k := by exact_mod_cast core_arithmetic_exists_lem_758
  have h_step_hyp_642 : (h_eq_hyp_9770.k : ℝ) ≤ G := by
    have : (h_eq_hyp_9770.k : ℝ) ≤ lam := by
      calc (h_eq_hyp_9770.k : ℝ) = h_eq_hyp_9770.k * 1 := by ring
        _ ≤ h_eq_hyp_9770.k * t₀ := by gcongr
        _ = lam := core_arithmetic_eq_lem_17526
    linarith
  have h_le_hyp_3378 : 1 ≤ Hn := by
    have matrix_linear_le_lem_662 := h_eq_hyp_9770.read ⟨0, schemes_curves_mem_lem_272⟩
    have hle := h_eq_hyp_9770.inf_place_exp_le_lem_6 ⟨0, schemes_curves_mem_lem_272⟩ 0 1
    by_contra hc
    have h_ne_zero_hyp_280 : Hn = 0 := by omega
    have h_norm_le_hyp_130 : (Hn : ℝ) = 0 := by exact_mod_cast h_ne_zero_hyp_280
    have hz : NumberField.house ((h_eq_hyp_9770.submoduleZmodDef_2 ⟨0, schemes_curves_mem_lem_272⟩ 0 1 : 𝓞 L) : L) = 0 :=
      le_antisymm (by linarith) (NumberField.house_nonneg _)
    have hz' : ((h_eq_hyp_9770.submoduleZmodDef_2 ⟨0, schemes_curves_mem_lem_272⟩ 0 1 : 𝓞 L) : L) = 0 := by
      unfold NumberField.house at hz
      rw [norm_eq_zero] at hz
      exact (map_eq_zero_iff _ (NumberField.canonicalEmbedding_injective L)).mp hz
    exact matrix_linear_le_lem_662 (by exact_mod_cast hz')
  obtain ⟨y', hy', h_step_hyp_37342⟩ := w.log_prop_lem_4 hreg h_step_hyp_642 hσ h_log_height_hyp_40 h_eq_hyp_9770.coreArithmeticDef_2316 h_eq_hyp_9770.val_fld_3394 h_eq_hyp_9770.plus
    h_eq_hyp_9770.abs_le_lem_2132 hy le_rfl hB
  set B' : ℝ := B + 2 * w.artinGaloisDef_1328 * (σ + 1) + 40 * w.artinGaloisDef_1328 * (S ^ 3 + ρ₀ + 1) * Real.log G with h_step_hyp_10286
  have h_eq_hyp_8976 : ((t₀.toNNReal : ℝ≥0) : ℝ) = t₀ := Real.coe_toNNReal _ h_ne_zero_hyp_750.le
  have h_ne_zero_hyp_642 : t₀.toNNReal ≠ 0 := by
    intro h0
    rw [h0] at h_eq_hyp_8976
    simp at h_eq_hyp_8976
    linarith
  set ℓ : Fin h_eq_hyp_9770.k → w.W.M.F := fun v => t₀.toNNReal • y' v with h_step_hyp_52982
  have hℓ : ∀ v, w.IsRat (ℓ v) (t₀ * (S ^ 3 + ρ₀)) (t₀ * B') := by
    intro v
    have := IsRat.convex_measure_prop_lem_1232 (hy' v).1 t₀.toNNReal
    rw [h_eq_hyp_8976] at this
    exact this
  have h_step_hyp_42640 : ∀ v a, y.step (a / t₀ + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) ≤ (ℓ v).step a ∧
      (ℓ v).step a ≤ y.step (a / t₀ - (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3)) := by
    intro v a
    have := (hy' v).2.convex_measure_eq_lem_7182 h_ne_zero_hyp_642 a
    rw [h_eq_hyp_8976] at this
    exact this
  obtain ⟨val_fld_4290, h_le_hyp_576, hδ1, h_log_hyp_540, h_step_hyp_32098, -⟩ := AnalyticZeroFree.ConvexMeasureNs1440.log_le_lem_372 h_le_hyp_1344 h_step_hyp_57512 h_log_le_hyp_990 hσ h_log_height_hyp_40 h_le_hyp_10888 core_arithmetic_exists_lem_758.le h_step_hyp_642
    h_le_hyp_14858 core_arithmetic_eq_lem_17526 val_fld_4140 h_le_hyp_1488 h_le_hyp_7566 hB₀ hB
  have h_le_hyp_13920 : lam * B' ≤ G ^ 3 :=
    ConvexMeasureNs2216.log_le_lem_458 h_le_hyp_1344 h_step_hyp_57512 h_log_le_hyp_990 hσ h_log_height_hyp_40 hc0 h_mem_hyp_1054 h_le_hyp_11608.le val_fld_4140 h_le_hyp_1488 h_le_hyp_7566 hB₀ hB
  have h_le_hyp_10326 : (1 : ℝ) ≤ 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 := by linarith
  have h_sum_hyp_130 : ∑ _v : Fin h_eq_hyp_9770.k, t₀ * B' ≤ G ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, core_arithmetic_eq_lem_17526]
    exact h_le_hyp_13920
  have hΛ : (G ^ 3) ^ 20 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ val_fld_2938 (by norm_num)).trans h_le_hyp_8320
  have h_le_hyp_8096 : w.artinGaloisDef_1328 ≤ G ^ 3 := by
    have : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_step_hyp_57512
    have : G ≤ G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
    linarith
  obtain ⟨w₁, hw₁, h_step_hyp_55080⟩ := artin_galois_prop_of_matrix_det_lem_20 w ω val_fld_4290 hω h_le_hyp_8096 h_le_hyp_576 hδ1 schemes_curves_mem_lem_272 h_eq_hyp_9770.submoduleZmodDef_2 h_eq_hyp_9770.det_eq
    (fun v v' hvv' => sub_ne_zero.mpr (h_eq_hyp_9770.IsMatrixLePred24 hvv')) h_le_hyp_3378 h_eq_hyp_9770.inf_place_exp_le_lem_6 h_log_hyp_540 h_eq_hyp_9770.read hy.fin hy.range h_le_hyp_14858
    h_le_hyp_10326 hℓ h_step_hyp_42640 h_step_hyp_32098 h_sum_hyp_130 hΛ
  have h_log_hyp_438 : ((lam.toNNReal⁻¹ : ℝ≥0) : ℝ) = lam⁻¹ := by rw [NNReal.coe_inv, Real.coe_toNNReal _ h_le_hyp_11608.le]
  have h_step_hyp_22662 : 40 * σ * (1 + Real.log (σ * G ^ 2)) + 3 + 1 = ρ₀ := by rw [h_step_hyp_24812]; ring
  have hk' : (h_eq_hyp_9770.k : ℝ) = lam / t₀ := by rw [eq_div_iff h_ne_zero_hyp_750.ne']; exact core_arithmetic_eq_lem_17526
  set w₂ : w.W.M.F := lam.toNNReal⁻¹ • w₁ with h_step_hyp_39668
  have hw₂ : w.IsRat w₂ (S ^ 3 + ρ₀ + 5)
      (B + S ^ 30 + 4 * w.artinGaloisDef_1328 * lam * ρ₀ ^ 2 * Real.log (2 * Hn)) := by
    have h2 := IsRat.convex_measure_prop_lem_1232 hw₁ lam.toNNReal⁻¹
    rw [h_log_hyp_438, h_step_hyp_22662] at h2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hk'] at h2
    refine ⟨h2.fin, h2.mean, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.convex_measure_le_lem_586 h2.range ?_, h2.ht.trans ?_⟩
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * (S ^ 3 + ρ₀) + 3) + 2 * (lam / t₀)) = S ^ 3 + ρ₀ + 5 / t₀ := by
        field_simp; ring
      rw [heq]
      have : 5 / t₀ ≤ 5 := div_le_self (by norm_num) h_le_hyp_14858
      linarith
    · have heq : lam⁻¹ * (lam / t₀ * (t₀ * B') + 4 * w.artinGaloisDef_1328 * (lam / t₀ * t₀ * ρ₀) ^ 2 * Real.log (2 * Hn) +
          w.artinGaloisDef_1328 * (lam / t₀ * t₀) * (S ^ 3 + 8 * ρ₀) * Real.log (48 * (lam / t₀ * t₀) * ρ₀)) =
          B' + 4 * w.artinGaloisDef_1328 * lam * ρ₀ ^ 2 * Real.log (2 * Hn) +
            w.artinGaloisDef_1328 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) := by
        have : lam / t₀ * t₀ = lam := by field_simp
        rw [this]; field_simp
      rw [heq]
      have := ConvexMeasureNs2216.log_le_lem_1142 h_le_hyp_1344 hc0 h_mem_hyp_1054 val_fld_2938 h_log_le_hyp_990 hσ h_log_height_hyp_40 (by linarith) val_fld_4140 h_le_hyp_1488 h_le_hyp_7566
      rw [h_step_hyp_10286]
      linarith
  have h_le_hyp_8702 : 0 ≤ tau_2 S := by unfold tau_2; positivity
  have val_fld_2596 : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (MatrixLinearNs1772 P) V := fun P hP =>
    ⟨(h_step_hyp_12922 P hP).1.1, fun α => ((h_step_hyp_12922 P hP).1.2 α).trans (by linarith)⟩
  set c : Nat.Primes → ℝ := fun P => if h_eq_hyp_9770.CoreArithmeticNs3170 P then
      dist (h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] (MatrixLinearNs1772 P)))
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P))
    else K with h_step_hyp_53444
  have hc0 : ∀ P, 0 ≤ c P := by
    intro P; simp only [h_step_hyp_53444]; split_ifs
    · exact dist_nonneg
    · exact hK0
  obtain ⟨h_le_hyp_12542, h_step_hyp_34028, h_step_hyp_47216, h_step_hyp_52822⟩ := AnalyticZeroFree.ConvexMeasureNs1440.convex_measure_le_lem_3188 (k := (h_eq_hyp_9770.k : ℝ)) h_le_hyp_1344 h_step_hyp_57512 ho ht₀ h_le_hyp_7642 core_arithmetic_exists_lem_758.le
    h_step_hyp_642 h_le_hyp_1488 h_le_hyp_7566
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact w.W.mass
  have h_mem_hyp_2708 : ∀ P ∈ ω.S, norm_integral_eq_of_measurable_lem (w.zmodZmodDef P w₂) ≤ S ^ 3 + ρ₀ + 5 := fun P hP => by
    rw [(w.artin_galois_eq_lem_10470 (hω hP) w₂).2]
    exact ConvexMeasureNs2096.convex_measure_le_lem_708 h_sum_hyp_258 (by positivity) hw₂.range
  have h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P =>
      dist (w.zmodZmodDef P w₂) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P)) ≤
        (f P + c P) + S⁻¹ ^ 2 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h_step_hyp_37342 h_step_hyp_55080) h_step_hyp_34028 ?_
    rintro P hP ⟨h1, h2⟩
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hω hP
    by_cases h_step_hyp_58940 : h_eq_hyp_9770.CoreArithmeticNs3170 P
    · set nd := h_eq_hyp_9770.coreArithmeticDef_22 P with h_step_hyp_25986
      have hinj : Function.Injective nd := h_step_hyp_58940.1
      have h_step_hyp_31490 : ∀ a, w.galoisPrimeDef P a = w.ι P hSp a := fun a => by simp [CombinatoricsGraphNs232.galoisPrimeDef, hSp]
      have artin_galois_le_lem_3434 : ∀ v, IsMatrixMatrixEqPred14 (w.ι P hSp) (h_eq_hyp_9770.submoduleZmodDef_2 v) (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
        intro v
        simp only [h_step_hyp_25986, ConvexMeasureNs228.coreArithmeticDef_22, h_step_hyp_31490]
        split_ifs with h_step_hyp_49946
        · simp [IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, h_step_hyp_49946]
        · simp [IsMatrixMatrixEqPred14, ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
          field_simp
          ring
      have hs : ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) ∉ Set.range nd := by
        rintro ⟨v, core_arithmetic_eq_lem_15176⟩
        exact h_step_hyp_58940.2 v core_arithmetic_eq_lem_15176
      have matrix_linear_exists_lem_288 : (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))).1 = 0 := by simp [ConvexMeasureNs2026.IsConvexMeasureExistsPred2]
      have witt_subspace_prop_lem_538 : ∀ (SchemesCurvesNs922 : Fin h_eq_hyp_9770.k → (w.A.res P).M.F) v,
          (fun x => if h : ∃ v, nd v = x then SchemesCurvesNs922 h.choose else 0) (nd v) = SchemesCurvesNs922 v := by
        intro SchemesCurvesNs922 v
        have hex : ∃ v', nd v' = nd v := ⟨v, rfl⟩
        simp only [dif_pos hex]
        exact congrArg SchemesCurvesNs922 (hinj hex.choose_spec)
      set mm := w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![om, om] (MatrixLinearNs1772 P) with h_step_hyp_17114
      set L₁ : Fin h_eq_hyp_9770.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((w.zmodZmodDef P y ⊞₂ (w.A.res P).F (h_eq_hyp_9770.coreArithmeticDef_2316 v)) ⊞₂ (w.A.res P).F (h_eq_hyp_9770.val_fld_3394 v)) with h_step_hyp_59858
      set L₂ : Fin h_eq_hyp_9770.k → (w.A.res P).M.F := fun v => t₀.toNNReal •
        ((mm ⊞₂ (w.A.res P).F (h_eq_hyp_9770.coreArithmeticDef_2316 v)) ⊞₂ (w.A.res P).F (h_eq_hyp_9770.val_fld_3394 v)) with h_step_hyp_55722
      set z₁ : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₁ h.choose else 0 with h_step_hyp_49934
      set z₂ : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F :=
        fun x => if h : ∃ v, nd v = x then L₂ h.choose else 0 with h_step_hyp_28122
      have h_step_hyp_20800 : ∀ v, z₁ (nd v) = L₁ v := witt_subspace_prop_lem_538 L₁
      have h_step_hyp_31936 : ∀ v, z₂ (nd v) = L₂ v := witt_subspace_prop_lem_538 L₂
      have h_step_hyp_16288 : h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) mm =
          lam.toNNReal⁻¹ • convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) := rfl
      have h_step_hyp_26934 := h2 hSp nd hinj artin_galois_le_lem_3434 _ hs matrix_linear_exists_lem_288 z₁
      have hA : ∑ v, dist (w.zmodZmodDef P (ℓ v)) (z₁ (nd v)) ≤ ∑ _v : Fin h_eq_hyp_9770.k, t₀ * (4 * G⁻¹ ^ 2) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_step_hyp_20800 v]
        simp only [h_step_hyp_52982, h_step_hyp_59858, CombinatoricsGraphNs232.matrix_linear_eq_lem_886, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_8976]
        exact mul_le_mul_of_nonneg_left (h1 v) h_ne_zero_hyp_750.le
      have hB0 : ∑ v, (z₁ (nd v)).integrable_integral_eq_of_tendsto_lem = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [h_step_hyp_20800 v]
        simp only [h_step_hyp_59858, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.convex_measure_eq_lem_1062, (w.artin_galois_eq_lem_10470 hSp y).1, hy.mean,
          (ConvexMeasureNs210.convex_measure_eq_zero_lem_364 (w.A.res P) (h_eq_hyp_9770.plus v).1).1, (ConvexMeasureNs210.convex_measure_eq_zero_lem_364 (w.A.res P) (h_eq_hyp_9770.plus v).2).1]
        simp
      have hC : dist (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤
          ∑ _v : Fin h_eq_hyp_9770.k, t₀ * f P := by
        refine (sum_eq_zero_lem_60 _ _ z₁ z₂ _).trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [h_step_hyp_20800 v, h_step_hyp_31936 v]
        simp only [h_step_hyp_59858, h_step_hyp_55722]
        refine (CoreArithmeticNs3666.convex_measure_eq_zero_lem t₀.toNNReal _ _).le.trans ?_
        rw [h_eq_hyp_8976]
        refine mul_le_mul_of_nonneg_left ?_ h_ne_zero_hyp_750.le
        refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
        rw [dist_self, add_zero]
        exact hf P hP (MatrixLinearNs1772 P) (h_step_hyp_12922 P hP).1
      have h_step_hyp_44948 : ∑ _v : Fin h_eq_hyp_9770.k, t₀ * (4 * G⁻¹ ^ 2) = lam * (4 * G⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, core_arithmetic_eq_lem_17526]
      have h_eq_hyp_1790 : ∑ _v : Fin h_eq_hyp_9770.k, t₀ * f P = lam * f P := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, core_arithmetic_eq_lem_17526]
      rw [hB0, abs_zero] at h_step_hyp_26934
      have core_arithmetic_eq_lem_3242 : dist (w.zmodZmodDef P w₁)
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤
          lam * (4 * G⁻¹ ^ 2) + 2 * h_eq_hyp_9770.k + S⁻¹ ^ 10 + lam * f P := by
        have := dist_triangle (w.zmodZmodDef P w₁)
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₁ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
          (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)))
        linarith
      have has_deriv_eq_lem_62 : dist (w.zmodZmodDef P w₂) (h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) mm) =
          lam⁻¹ * dist (w.zmodZmodDef P w₁)
            (convexMeasureDef_844 (P : ℕ) (Finset.univ.image nd) z₂ ((0 : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) := by
        rw [h_step_hyp_39668, CombinatoricsGraphNs232.matrix_linear_eq_lem_886, h_step_hyp_16288, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_log_hyp_438]
      have h_poly_hyp_102 : lam⁻¹ * (lam * (4 * G⁻¹ ^ 2) + 2 * h_eq_hyp_9770.k + S⁻¹ ^ 10 + lam * f P) =
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [hk']
        field_simp
      have h_eq_hyp_7690 : dist (w.zmodZmodDef P w₂) (h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) mm) ≤
          4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 + f P := by
        rw [has_deriv_eq_lem_62, ← h_poly_hyp_102]
        exact mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_3242 (inv_nonneg.mpr h_le_hyp_11608.le)
      have h_step_hyp_54798 : c P = dist (h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) mm)
          (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P)) := by
        simp only [h_step_hyp_53444]
        exact if_pos h_step_hyp_58940
      have := dist_triangle (w.zmodZmodDef P w₂) (h_eq_hyp_9770.IsPrimeExistsPred186 P (w.A.res P) mm)
        (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P))
      rw [h_step_hyp_54798]
      linarith
    · have hm := w.convex_measure_le_of_prime_zmod_lem_12 ht' hP (h_step_hyp_12922 P hP).1.1
      have hd : dist (w.zmodZmodDef P w₂) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P)) ≤
          norm_integral_eq_of_measurable_lem (w.zmodZmodDef P w₂) + norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n ![AnalyticZeroFree.convexMeasureDef_308 γ e om, AnalyticZeroFree.convexMeasureDef_146 e om] (MatrixLinearNs1772 P)) := by
        unfold norm_integral_eq_of_measurable_lem
        exact (dist_triangle _ 0 _).trans (le_of_eq (by congr 1; exact dist_comm _ _))
      have h_step_hyp_54798 : c P = K := by simp only [h_step_hyp_53444, h_step_hyp_58940, if_false]
      have := h_mem_hyp_2708 P hP
      have := core_arithmetic_eq_zero_lem_46 P
      have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
      rw [h_step_hyp_54798, h_step_hyp_26958]
      linarith
  have IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * (f P + c P) ≤ e' + 1 / S := by
    have hsplit : ∑ P ∈ ω.S, ω.w P * (f P + c P) =
        ∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * c P := by
      rw [← Finset.sum_add_distrib]; congr 1; ext P; ring
    rw [hsplit]
    have : ∑ P ∈ ω.S, ω.w P * c P ≤ (1 + K) * o := hθ
    have h_step_hyp_8816 : (1 + K) * o ≤ 1 / S := by rw [h_step_hyp_26958]; exact h_le_hyp_12542
    linarith
  have h_le_hyp_5526 : e' + 1 / S ≤ S + 1 := by
    have : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
    linarith
  have hfin := w.convex_measure_prop_of_prime_sum_lem_2 hreg ht' hw₂ h_step_hyp_52822 MatrixLinearNs1772 val_fld_2596 (fun P => add_nonneg (core_arithmetic_eq_zero_lem_46 P) (hc0 P)) h_le_hyp_5526 IsSumExistsPred28 h_eq_hyp_3334
  convert hfin using 1
  ring

end AnalyticZeroFree.Field.Quantitative
