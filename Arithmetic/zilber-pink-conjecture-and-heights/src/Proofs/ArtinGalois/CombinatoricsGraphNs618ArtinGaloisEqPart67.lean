module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs1536
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_362 (w : CombinatoricsGraphNs232 L) {ι : Type} (s : Finset ι) (x : ι → w.W.M.F)
    (hx : ∀ i ∈ s, (x i).integrable_integral_eq_of_tendsto_lem = 0) : (core_arithmetic_prop_lem_1546 s x).integrable_integral_eq_of_tendsto_lem = 0 := by
  unfold core_arithmetic_prop_lem_1546
  have h0 : (0 : w.W.M.F).integrable_integral_eq_of_tendsto_lem = 0 := (Ext.IsRat.mvpoly_poly_eq_lem_20 : w.IsRat 0 0 0).mean
  have key : ∀ l : List ι, (∀ i ∈ l, (x i).integrable_integral_eq_of_tendsto_lem = 0) → ((l.map x).foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hx i (Finset.mem_toList.1 hi)

theorem convex_measure_eq_zero_lem_998 (w : CombinatoricsGraphNs232 L) {R B e : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.ConvexMeasureNs14 (0 : w.W.M.F) R B e :=
  ⟨0, (Ext.IsRat.mvpoly_poly_eq_lem_20 : w.IsRat 0 0 0).mono hR hB, by simpa using he⟩

theorem artin_galois_prop_of_card_lem_8 (w : CombinatoricsGraphNs232 L) {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.W.M.F) (ω : ConvexMeasureNs10) (hω : w.ArtinGaloisNs846 ω) {X β R₀ B₀ e₀ : ℝ} (hX : 100 ≤ X) (hβ : 1 ≤ β)
    (hR₀ : 1 ≤ R₀) (h_le_hyp_8802 : R₀ ≤ X) (hNX : (N : ℝ) ≤ X) (h_step_hyp_19662 : (Fintype.card w.D : ℝ) ≤ X)
    (h_subset_hyp_160 : w.artinGaloisDef_1328 ≤ X) (he₀ : 0 < e₀) (h_le_hyp_3900 : e₀ ≤ 1) (h_le_hyp_5522 : e₀⁻¹ ≤ X) (hB₀ : 0 ≤ B₀)
    (h_le_hyp_13168 : B₀ ≤ β * X ^ 8) (hΛ : β * X ^ 20 ≤ ω.Λ) (hx0 : ∀ i ∈ s, (x i).integrable_integral_eq_of_tendsto_lem = 0)
    (hx : ∀ i ∈ s, w.ConvexMeasureNs14 (x i) R₀ B₀ e₀) :
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 s x) (X ^ 3) (β * X ^ 10) (20 * N * e₀) := by
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have hc0 : 0 ≤ w.artinGaloisDef_1328 := by linarith
  set S : ℝ := N * (R₀ + 2) with h_step_hyp_43226
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ 2 * X ^ 2 := by
    have : S ≤ X * (X + 2) := mul_le_mul hNX (by linarith) (by linarith) h_step_hyp_61424
    nlinarith [mul_nonneg h_step_hyp_61424 (show 0 ≤ X - 2 by linarith)]
  have polynomial_rings_eq_lem_1442 : 0 ≤ 2 * S / e₀ := by positivity
  have hq : 2 * S / e₀ ≤ X ^ 4 := by
    rw [div_eq_mul_inv]
    have : 2 * S * e₀⁻¹ ≤ (4 * X ^ 2) * X := mul_le_mul (by linarith) h_le_hyp_5522 (by positivity) (by positivity)
    have h3 : 0 ≤ X ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h3]
  have h_step_hyp_54720 : Real.log (2 * S / e₀) ≤ X ^ 4 := (Real.log_le_self polynomial_rings_eq_lem_1442).trans hq
  have mvpoly_poly_tot_deg_le_lem_206 : w.artinGaloisDef_1328 * N * S ≤ X * X * (2 * X ^ 2) :=
    mul_le_mul (mul_le_mul h_subset_hyp_160 hNX val_fld_4070 h_step_hyp_61424) hS hS0 (by positivity)
  have h_abs_hyp_36 : w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) ≤ X * X * (2 * X ^ 2) * X ^ 4 :=
    (mul_le_mul_of_nonneg_left h_step_hyp_54720 (by positivity)).trans
      (mul_le_mul_of_nonneg_right mvpoly_poly_tot_deg_le_lem_206 (by positivity))
  have hNB : (N : ℝ) * B₀ ≤ X * (β * X ^ 8) := mul_le_mul hNX h_le_hyp_13168 hB₀ h_step_hyp_61424
  have h_le_hyp_4214 : X ^ 8 ≤ X ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_hyp_12828 : X ^ 9 ≤ β * X ^ 9 := le_mul_of_one_le_left (by positivity) hβ
  have h_log_hyp_226 : N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀) ≤ β * X ^ 10 := by
    have e1 : X * (β * X ^ 8) = β * X ^ 9 := by ring
    have e2 : X * X * (2 * X ^ 2) * X ^ 4 = 2 * X ^ 8 := by ring
    have matrix_linear_eq_lem_9940 : β * X ^ 10 = X * (β * X ^ 9) := by ring
    rw [matrix_linear_eq_lem_9940]
    rw [e1] at hNB
    rw [e2] at h_abs_hyp_36
    have hp : 0 ≤ β * X ^ 9 := by positivity
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_right (show (99 : ℝ) ≤ X - 1 by linarith) hp
    have linear_recurrence_eq_lem_500 : 2 * X ^ 8 ≤ 99 * (β * X ^ 9) := by linarith
    nlinarith
  have hS2 : 2 * S ≤ X ^ 3 := by
    have h2 : 0 ≤ X ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ X by linarith) h2]
  have prop_fld_854 : (N : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ val_fld_4070 hNX 3
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ X ^ 4 := by
    have := le_self_pow₀ (show (1 : ℝ) ≤ X by linarith) (show 4 ≠ 0 by norm_num)
    linarith
  have h_eq_hyp_8132 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀))) /
      1 ^ 3 ≤ ω.Λ := by
    rw [one_pow, div_one]
    have a1 : 8 * S * N ^ 3 * (N * B₀ + w.artinGaloisDef_1328 * N * S * Real.log (2 * S / e₀)) ≤
        8 * S * N ^ 3 * (β * X ^ 10) := mul_le_mul_of_nonneg_left h_log_hyp_226 (by positivity)
    have a2 : 8 * S * N ^ 3 * (β * X ^ 10) ≤ 8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10) := by
      have : 8 * S * (N : ℝ) ^ 3 ≤ 8 * (2 * X ^ 2) * X ^ 3 :=
        mul_le_mul (by linarith) prop_fld_854 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have a3 : (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤
        X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) := mul_le_mul_of_nonneg_right h_step_hyp_19662 (by positivity)
    have polynomial_rings_le_lem_1128 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) ≤ β * X ^ 20 := by
      have matrix_linear_eq_lem_662 : X * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) = β * (16 * X ^ 16) := by ring
      have matrix_linear_eq_lem_8308 : β * X ^ 20 = β * (X ^ 4 * X ^ 16) := by ring
      rw [matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)) (by linarith)
    calc _ ≤ (Fintype.card w.D : ℝ) * (8 * (2 * X ^ 2) * X ^ 3 * (β * X ^ 10)) :=
          mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
      _ ≤ _ := a3.trans polynomial_rings_le_lem_1128
      _ ≤ _ := hΛ
  obtain ⟨h, -⟩ := w.convex_measure_eq_of_log_card_lem_10 s hs hN x (fun _ => 1) ω hω hx0 hx (fun _ _ => le_rfl) hR₀ hB₀ he₀ h_le_hyp_3900
    one_pos h_step_hyp_43226 h_eq_hyp_8132
  simp only [one_smul] at h
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h hS2 h_log_hyp_226 le_rfl

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138.ArtinGaloisNs1536

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_eq_zero_lem_48 (cH c₂ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : CombinatoricsGraphNs232 L) (sc sc₂ : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (cF : ℕ)
    {ι : Type} [Fintype ι] (x : ι → (L ≃ₐ[ℚ] L) → w.W.M.F), w.ArtinGaloisNs1530 c sc g → IsArtinGaloisLePred184 w sc sc₂ g c₂ cF →
    (Fintype.card ι : ℝ) ≤ sc.T ^ 4 →
    (∀ i τ', x i τ' = 0 ∨ (ConvexMeasureConeNs14 (x i τ') ∧
      w.ConvexMeasureNs14 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹)) →
    w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun i => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => x i τ') (sc.T ^ c) (g.β * sc.T ^ c)
      (sc.T ^ 20)⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 30 * cH + 30 * c₂ + 301 := ⟨_, rfl⟩
  refine ⟨60 * M, fun c hc w sc sc₂ g cF ι _ x hR hI hcard hx => ?_⟩
  set T : ℝ := sc.T with h_step_hyp_60652
  have hT : 100 ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have hc1 : 1 ≤ c := by omega
  have val_fld_6406 : sc₂.T = T ^ 30 := hI.1.2.2.2.2
  have h_step_hyp_61750 : T ^ c ≤ g.β := hR.2.1.2.2.1
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_le_hyp_6862 : (g.β * T) ^ c ≤ sc.ω.Λ := hR.2.1.2.2.2.2.1
  have hω : w.ArtinGaloisNs846 sc.ω := CombinatoricsGraphNs232.ArtinGaloisNs718.artin_galois_le_lem_506 w hR.2.2.1
  have h_le_hyp_13716 : w.artinGaloisDef_1328 ^ 10 ≤ T := hR.2.2.2
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have h_closed_hyp_62 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ T := (le_self_pow₀ h_closed_hyp_62 (by norm_num)).trans h_le_hyp_13716
  have h_step_hyp_60940 : (Fintype.card w.D : ℝ) ≤ T := w.finrank_card_le_lem_22.trans h_card_hyp_30
  have h_eq_hyp_6070 : ∀ k ≤ c, g.β * T ^ k ≤ sc.ω.Λ := by
    intro k hk
    have p1 : T ^ k ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hk
    have p2 : g.β ≤ g.β ^ c := le_self_pow₀ hβ (by omega)
    calc g.β * T ^ k ≤ g.β ^ c * T ^ c := mul_le_mul p2 p1 (by positivity) (by positivity)
      _ = (g.β * T) ^ c := (mul_pow _ _ _).symm
      _ ≤ _ := h_le_hyp_6862
  obtain ⟨X₁, h_step_hyp_11030⟩ : ∃ X : ℝ, X = T ^ M := ⟨_, rfl⟩
  have h_le_hyp_8166 : T ≤ X₁ := by rw [h_step_hyp_11030]; exact le_self_pow₀ val_fld_5822 (by omega)
  have hX₁ : 100 ≤ X₁ := hT.trans h_le_hyp_8166
  have h_le_hyp_11194 : ∀ k ≤ M, T ^ k ≤ X₁ := fun k hk => h_step_hyp_11030 ▸ pow_le_pow_right₀ val_fld_5822 hk
  have h_eq_hyp_8870 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank ℚ L, Nat.card_eq_fintype_card]
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, N = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  have h_le_hyp_6004 : (N₁ : ℝ) ≤ T := by rw [hN₁, h_eq_hyp_8870]; exact h_step_hyp_60940
  have h_le_hyp_10548 : 1 ≤ N₁ := by rw [hN₁]; exact Fintype.card_pos
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 30 * (c₂ + 10) := ⟨_, rfl⟩
  have h_eq_hyp_2442 : (sc₂.T ^ (c₂ + 10))⁻¹ = (T ^ K)⁻¹ := by rw [val_fld_6406, ← pow_mul, hK]
  have hTK : (1 : ℝ) ≤ T ^ K := one_le_pow₀ val_fld_5822
  have he₀ : 0 < (sc₂.T ^ (c₂ + 10))⁻¹ := by rw [h_eq_hyp_2442]; positivity
  have h_le_hyp_3900 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by rw [h_eq_hyp_2442]; exact inv_le_one_of_one_le₀ hTK
  have h_le_hyp_5522 : ((sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₁ := by rw [h_eq_hyp_2442, inv_inv]; exact h_le_hyp_11194 K (by omega)
  have h_step_hyp_56572 : sc₂.T ^ cH = T ^ (30 * cH) := by rw [val_fld_6406, ← pow_mul]
  have hR₀ : 1 ≤ sc₂.T ^ cH := by rw [h_step_hyp_56572]; exact one_le_pow₀ val_fld_5822
  have h_le_hyp_8802 : sc₂.T ^ cH ≤ X₁ := by rw [h_step_hyp_56572]; exact h_le_hyp_11194 _ (by omega)
  have h_le_hyp_13168 : g.β * sc₂.T ^ cH ≤ g.β * X₁ ^ 8 :=
    mul_le_mul_of_nonneg_left (h_le_hyp_8802.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
  have h_step_hyp_27026 : g.β * X₁ ^ 20 ≤ sc.ω.Λ := by rw [h_step_hyp_11030, ← pow_mul]; exact h_eq_hyp_6070 _ (by omega)
  have h_le_hyp_8068 : 0 ≤ g.β * sc₂.T ^ cH := mul_nonneg (by linarith) (by linarith)
  have core_arithmetic_prop_lem_2620 : ∀ i, w.ConvexMeasureNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => x i τ') (X₁ ^ 3) (g.β * X₁ ^ 10)
      (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ∧ (core_arithmetic_prop_lem_1546 Finset.univ fun τ' => x i τ').integrable_integral_eq_of_tendsto_lem = 0 := by
    intro i
    have hm : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x i τ').integrable_integral_eq_of_tendsto_lem = 0 := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨hN, -⟩
      · rw [h0]; exact (Ext.IsRat.mvpoly_poly_eq_lem_20 : w.IsRat 0 0 0).mean
      · exact convex_measure_eq_zero_lem_982 hN
    have ha : ∀ τ' ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        w.ConvexMeasureNs14 (x i τ') (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) (sc₂.T ^ (c₂ + 10))⁻¹ := by
      intro τ' _
      rcases hx i τ' with h0 | ⟨-, h⟩
      · rw [h0]; exact ArtinGaloisNs1536.convex_measure_eq_zero_lem_998 w (by linarith) h_le_hyp_8068 he₀.le
      · exact h
    exact ⟨ArtinGaloisNs1536.artin_galois_prop_of_card_lem_8 w Finset.univ (N := N₁) (Finset.card_univ.trans hN₁.symm).le h_le_hyp_10548 (fun τ' => x i τ') sc.ω hω
      hX₁ hβ hR₀ h_le_hyp_8802 (h_le_hyp_6004.trans h_le_hyp_8166) (h_step_hyp_60940.trans h_le_hyp_8166) (h_card_hyp_30.trans h_le_hyp_8166) he₀ h_le_hyp_3900 h_le_hyp_5522 h_le_hyp_8068 h_le_hyp_13168 h_step_hyp_27026 hm ha,
      ArtinGaloisNs1536.artin_galois_eq_zero_lem_362 w _ _ hm⟩
  obtain ⟨X₂, h_step_hyp_1124⟩ : ∃ X : ℝ, X = X₁ ^ 3 := ⟨_, rfl⟩
  have h_le_hyp_3264 : 1 ≤ X₁ := by linarith
  have h_le_hyp_15178 : X₁ ≤ X₂ := by rw [h_step_hyp_1124]; exact le_self_pow₀ h_le_hyp_3264 (by norm_num)
  have hX₂ : 100 ≤ X₂ := hX₁.trans h_le_hyp_15178
  have h_step_hyp_13702 : X₂ = T ^ (M * 3) := by rw [h_step_hyp_1124, h_step_hyp_11030, ← pow_mul]
  obtain ⟨N₂, h_step_hyp_43222⟩ : ∃ N : ℕ, N = Fintype.card ι + 1 := ⟨_, rfl⟩
  have h_le_hyp_3722 : (N₂ : ℝ) ≤ 2 * T ^ 4 := by
    rw [h_step_hyp_43222]; push_cast
    have : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ val_fld_5822
    linarith
  have h_le_hyp_8470 : (N₂ : ℝ) ≤ X₂ := by
    have p1 : 2 * T ^ 4 ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have p2 : T * T ^ 4 = T ^ 5 := by ring
    have core_arithmetic_ne_zero_lem_70 : T ^ 5 ≤ T ^ (M * 3) := pow_le_pow_right₀ val_fld_5822 (by omega)
    rw [h_step_hyp_13702]; linarith
  have h_le_hyp_8592 : 1 ≤ X₁ ^ 3 := one_le_pow₀ h_le_hyp_3264
  have h_le_hyp_11598 : (1 : ℝ) ≤ 20 * N₁ := by
    have : (1 : ℝ) ≤ N₁ := by exact_mod_cast h_le_hyp_10548
    linarith
  have h_ne_zero_hyp_1798 : 0 < 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := by positivity
  have h_step_hyp_23490 : 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 := by
    rw [h_eq_hyp_2442]
    have p1 : (20 : ℝ) * N₁ ≤ T ^ 2 := by nlinarith
    have p2 : T ^ 2 ≤ T ^ K := pow_le_pow_right₀ val_fld_5822 (by omega)
    have core_arithmetic_ne_zero_lem_70 : (0 : ℝ) < T ^ K := by positivity
    rw [← div_eq_mul_inv, div_le_one core_arithmetic_ne_zero_lem_70]
    linarith
  have h_le_hyp_7848 : (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹)⁻¹ ≤ X₂ := by
    have p1 : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹ := le_mul_of_one_le_left he₀.le h_le_hyp_11598
    exact ((inv_anti₀ he₀ p1).trans h_le_hyp_5522).trans h_le_hyp_15178
  have h_ne_zero_hyp_304 : 0 ≤ g.β * X₁ ^ 10 := mul_nonneg (by linarith) (by positivity)
  have h_le_hyp_2800 : g.β * X₁ ^ 10 ≤ g.β * X₂ ^ 8 := by
    rw [h_step_hyp_1124, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_3264 (by norm_num)) (by linarith)
  have h_step_hyp_48482 : g.β * X₂ ^ 20 ≤ sc.ω.Λ := by rw [h_step_hyp_13702, ← pow_mul]; exact h_eq_hyp_6070 _ (by omega)
  have hout := ArtinGaloisNs1536.artin_galois_prop_of_card_lem_8 w Finset.univ (N := N₂) (by rw [Finset.card_univ]; omega) (by omega)
    (fun i => core_arithmetic_prop_lem_1546 Finset.univ fun τ' => x i τ') sc.ω hω hX₂ hβ h_le_hyp_8592 h_step_hyp_1124.ge h_le_hyp_8470
    (h_step_hyp_60940.trans (h_le_hyp_8166.trans h_le_hyp_15178)) (h_card_hyp_30.trans (h_le_hyp_8166.trans h_le_hyp_15178)) h_ne_zero_hyp_1798 h_step_hyp_23490 h_le_hyp_7848 h_ne_zero_hyp_304 h_le_hyp_2800 h_step_hyp_48482
    (fun i _ => (core_arithmetic_prop_lem_2620 i).2) (fun i _ => (core_arithmetic_prop_lem_2620 i).1)
  have h_step_hyp_48066 : X₂ ^ 3 ≤ T ^ c := by rw [h_step_hyp_13702, ← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_50236 : g.β * X₂ ^ 10 ≤ g.β * T ^ c := by
    rw [h_step_hyp_13702, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by linarith)
  have hA : 400 * (N₂ : ℝ) * N₁ * T ^ 20 ≤ T ^ K := by
    have p1 : (N₂ : ℝ) * N₁ ≤ 2 * T ^ 4 * T := mul_le_mul h_le_hyp_3722 h_le_hyp_6004 (by positivity) (by positivity)
    have p2 : (800 : ℝ) ≤ T ^ 2 := by nlinarith
    have core_arithmetic_ne_zero_lem_70 : T ^ 27 ≤ T ^ K := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc 400 * (N₂ : ℝ) * N₁ * T ^ 20 = 400 * ((N₂ : ℝ) * N₁) * T ^ 20 := by ring
      _ ≤ 400 * (2 * T ^ 4 * T) * T ^ 20 := by gcongr
      _ = 800 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := by gcongr
      _ = T ^ 27 := by ring
      _ ≤ T ^ K := core_arithmetic_ne_zero_lem_70
  have h_step_hyp_43784 : 20 * (N₂ : ℝ) * (20 * N₁ * (sc₂.T ^ (c₂ + 10))⁻¹) ≤ (T ^ 20)⁻¹ := by
    rw [h_eq_hyp_2442, show 20 * (N₂ : ℝ) * (20 * N₁ * (T ^ K)⁻¹) = 400 * N₂ * N₁ / T ^ K by ring, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hout h_step_hyp_48066 h_step_hyp_50236 h_step_hyp_43784

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
