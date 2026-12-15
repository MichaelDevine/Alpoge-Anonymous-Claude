module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.CoreArithmetic.FieldDigitsZmodZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure346
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart51
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart11
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

open Classical in
theorem artin_galois_prop_of_prime_zmod_lem_4 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)} {V : ν → towerBound → 𝓞 L} (h : w.IsPrimeZmodPropPred2 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : MatrixLinearNs1134 (E i) :=
  AnalyticZeroFree.convex_measure_prop_of_zmod_lem_218 h.1 i

theorem artin_galois_prop_of_prime_zmod_lem_32 (sc : CoreArithmeticNs3364) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.ArtinGaloisNs814 sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.ArtinGaloisNs814 sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n)), (∀ i, MatrixLinearNs1134 (E i)) →
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P sc.n (a i) (E i)) =
        w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1)) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ)))
    (hω : w.ArtinGaloisNs846 sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_log_hyp_136 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.artinGaloisDef_1328 * sc.T * G₀ ≤ sc.G)
    (Y : towerBound → convexMeasureDef_696 w.D q) (hY : MatrixLinearNs1134 Y) :
    w.ArtinGaloisNs2986 sc a (fun _ => w.artinGaloisDef_1058 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have hep := sc.polynomial_rings_lt_lem_40
  have he1 : sc.e ≤ 1 / 100 := sc.tot_deg_le_lem_36.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_le_hyp_3900 : e₀ ≤ 1 := by linarith
  have h_lt_hyp_460 : (0 : ℝ) < G₀ := by linarith
  have h_card_hyp_30 : (100 : ℝ) ≤ w.artinGaloisDef_1328 * sc.T := by nlinarith
  obtain ⟨X, h_step_hyp_53260⟩ : ∃ X : ℝ, X = w.artinGaloisDef_1328 * sc.T * G₀ := ⟨_, rfl⟩
  have h_eq_hyp_1560 : 100 * G₀ ≤ X := by rw [h_step_hyp_53260]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [h_step_hyp_53260]; linarith [hG]
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_hyp_43226]; positivity
  have h_norm_le_hyp_38 : S ≤ 6 * G₀ := by rw [h_step_hyp_43226]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_hyp_43226]; positivity
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_step_hyp_43226]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_step_hyp_6958 : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos h_step_hyp_6958
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos h_lt_hyp_460 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨MatrixLinearNs1324, h_log_abs_hyp_20⟩ : ∃ MatrixLinearNs1324 : ℝ, MatrixLinearNs1324 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_log_abs_hyp_20] at h_le_hyp_4022 hL
  obtain ⟨AbelianHeightsNs252, h_step_hyp_19364⟩ : ∃ AbelianHeightsNs252 : ℝ, AbelianHeightsNs252 = ((2 : ℕ) : ℝ) * G₀ + w.artinGaloisDef_1328 * ((2 : ℕ) : ℝ) * S * MatrixLinearNs1324 := ⟨_, rfl⟩
  have val_fld_5846 : S * MatrixLinearNs1324 ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul h_norm_le_hyp_38 hL h_le_hyp_4022 (by positivity)
  have h_log_le_hyp_850 : w.artinGaloisDef_1328 * (S * MatrixLinearNs1324) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left val_fld_5846 (by linarith : (0 : ℝ) ≤ w.artinGaloisDef_1328)
    have e : w.artinGaloisDef_1328 * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [h_step_hyp_53260]; ring
    linarith
  have h_le_hyp_11010 : 0 ≤ w.artinGaloisDef_1328 * (S * MatrixLinearNs1324) := mul_nonneg (by linarith) (mul_nonneg hS0 h_le_hyp_4022)
  have h_eq_hyp_8142 : AbelianHeightsNs252 = 2 * G₀ + 2 * (w.artinGaloisDef_1328 * (S * MatrixLinearNs1324)) := by rw [h_step_hyp_19364]; push_cast; ring
  have h_le_hyp_5970 : 0 ≤ AbelianHeightsNs252 := by rw [h_eq_hyp_8142]; linarith
  have h_eq_hyp_7448 : AbelianHeightsNs252 ≤ sc.G := by rw [h_eq_hyp_8142]; linarith
  have h_step_hyp_57512 : 2 * S ≤ sc.G := by linarith
  have h_abs_ne_zero_hyp_2 : S ≤ sc.G := by linarith
  have h_le_hyp_6002 : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := hT.trans h_step_hyp_47444
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * AbelianHeightsNs252) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.prop_fld_1558
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_le_hyp_5776 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_le_hyp_11866 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) h_le_hyp_64 17
    have h_eq_hyp_1224 : S * AbelianHeightsNs252 ≤ sc.G * sc.G := mul_le_mul h_abs_ne_zero_hyp_2 h_eq_hyp_7448 h_le_hyp_5970 (by linarith)
    have h_card_le_hyp_360 : (Fintype.card w.D : ℝ) * (S * AbelianHeightsNs252) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_le_hyp_6002 h_eq_hyp_1224 (mul_nonneg hS0 h_le_hyp_5970) (by linarith)
    have h_dvd_hyp_98 : (Fintype.card w.D : ℝ) * (S * AbelianHeightsNs252) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul h_card_le_hyp_360 h_le_hyp_5776 (by positivity) (by positivity)
    have h_le_hyp_118 := mul_le_mul_of_nonneg_right h_le_hyp_11866 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * AbelianHeightsNs252) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * AbelianHeightsNs252) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have matrix_linear_eq_lem_9940 : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_dvd_hyp_98
    rw [matrix_linear_eq_lem_9940] at h_le_hyp_118
    linarith
  have h_eq_hyp_8132 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.artinGaloisDef_1328 * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_log_abs_hyp_20, ← h_step_hyp_19364]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).integrable_integral_eq_of_tendsto_lem = 0 ∧ w.ConvexMeasureNs14 (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w J₁ hY, J₁.approx Y hY⟩, ⟨CombinatoricsGraphNs232.ArtinGaloisNs814.integrable_integral_eq_of_tendsto_lem w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨h_eq_hyp_6110, h_step_hyp_568⟩ := w.convex_measure_eq_of_log_card_lem_10 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_le_hyp_3900 (by positivity) h_step_hyp_43226 h_eq_hyp_8132
  simp only [one_smul] at h_eq_hyp_6110 h_step_hyp_568
  rw [← h_log_abs_hyp_20, ← h_step_hyp_19364] at h_eq_hyp_6110
  have hx : (core_arithmetic_prop_lem_1546 Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := ConvexMeasureNs878.convex_measure_eq_lem_4176 u
  rw [hx] at h_eq_hyp_6110 h_step_hyp_568
  refine ⟨hx ▸ w.convex_measure_eq_zero_lem_772 Finset.univ u (fun i _ => (hu0 i).1),
    CombinatoricsGraphNs232.ConvexMeasureNs14.mono w h_eq_hyp_6110 h_step_hyp_57512 h_eq_hyp_7448 (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 (ω := sc.ω) hn₁ hn₂) h_step_hyp_568)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have h_eq_hyp_4118 : ∀ i, MatrixLinearNs1134 (E i) := artin_galois_prop_of_prime_zmod_lem_4 w hE
  convert_to dist (w.zmodZmodDef P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1)) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E h_eq_hyp_4118
  have hh₁ : w.ConvexMeasureNs1418 P sc.n sc.τ (E ((), 1)) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (Y o)) :=
    ⟨h_eq_hyp_4118 _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.ConvexMeasureNs1418 P sc.n sc.τ (E ((), σ)) (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem σ) (Y o)) := by
    refine ⟨h_eq_hyp_4118 _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.matrix_linear_exists_lem_470 P sc.n) (w.artin_galois_eq_lem_4820 σ Y o)
  have core_arithmetic_eq_lem_15176 : (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.zmodZmodDef P (u i)) = w.zmodZmodDef P (J₁.Y Y) ⊞₂ w.zmodZmodDef P (J₂.Y Y) :=
    ConvexMeasureNs878.convex_measure_eq_lem_4176 _
  have hlip := sum_le_lem_206 (Finset.univ : Finset (Fin 2)) (fun i => w.zmodZmodDef P (u i))
    ![w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1)), w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ))]
  rw [core_arithmetic_eq_lem_15176, ConvexMeasureNs878.convex_measure_eq_lem_4176, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.zmodZmodDef P (J₁.Y Y)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.zmodZmodDef P (J₂.Y Y)) (w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [core_arithmetic_eq_lem_15176] at hm
  calc dist (w.zmodZmodDef P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1)) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ)))
      ≤ dist (w.zmodZmodDef P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.zmodZmodDef P (J₁.Y Y) ⊞₂ w.zmodZmodDef P (J₂.Y Y)) +
          dist (w.zmodZmodDef P (J₁.Y Y) ⊞₂ w.zmodZmodDef P (J₂.Y Y))
            (w.combinatoricsGraphDef_32.cone_2 P sc.n a₁ (E ((), 1)) ⊞₂ w.combinatoricsGraphDef_32.cone_2 P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem artin_galois_prop_of_card_lem_2 (sc sc₁ sc' : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.artinGaloisDef_1328 ≤ sc.T) (h_step_hyp_26376 : sc.T ≤ sc'.T) (h_step_hyp_25444 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_step_hyp_56588 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (matrix_linear_eq_zero_lem_1192 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_le_hyp_1266 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.artinGaloisDef_1328 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (diff_on_diff_exists_lem_8 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (scheme_eq_lem_284 : TowerConstants g Lp) (iA artinGaloisDef_970 : ℕ) (h_step_hyp_3272 : iA ≤ artinGaloisDef_970) (htA : artinGaloisDef_970 ≤ g.K) {sumDef_204 : ℕ} [NeZero sumDef_204]
    (prod_prop_lem : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * sumDef_204)
    (prop_fld_1008 : w.ConvexMeasureNs1206 sc₁ 1 sumDef_204 (g.sumDef_520 iA artinGaloisDef_970)) (h_step_hyp_10880 : w.ConvexMeasureNs1206 sc σ sumDef_204 (scheme_eq_lem_284.IsSumLtPred4 iA))
    (Y : towerBound → convexMeasureDef_696 w.D sumDef_204) (h_mem_hyp_1758 : MatrixLinearNs1134 Y) :
    w.ArtinGaloisNs2986 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594)
      (fun _ => w.artinGaloisDef_1058 1 Y) (prop_fld_1008.Y Y ⊞₂ h_step_hyp_10880.Y Y) := by
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : (1 : ℝ) ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have h_lt_hyp_2122 : (0 : ℝ) < sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
  have hA1 : ConvexMeasureNs1910 1 (g.sumDef_520 iA artinGaloisDef_970) := h1 ▸ prop_fld_1008.convex_measure_eq_lem_2594
  have hAn : ConvexMeasureNs1910 sc'.n (g.sumDef_520 iA artinGaloisDef_970) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.core_arithmetic_le_lem_838 hm)⟩
  have h_le_hyp_1628 : ConvexMeasureNs1910 sc'.n (scheme_eq_lem_284.IsSumLtPred4 iA) := hn' ▸ h_step_hyp_10880.convex_measure_eq_lem_2594
  have key : ∀ {ω₁ : ConvexMeasureNs10} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.ArtinGaloisNs814 ω₁ 1 sumDef_204 n₁ (g.sumDef_520 iA artinGaloisDef_970) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.ArtinGaloisNs814 sc.ω 1 sumDef_204 1 (g.sumDef_520 iA artinGaloisDef_970) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key prop_fld_1008.toArtinGaloisNs814 hω h1 hG he hτ
  obtain ⟨J₁', h_step_hyp_54542⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.core_arithmetic_prop_lem_18 w hA1 J₀ sc.core_arithmetic_le_lem_838
  obtain ⟨h_step_hyp_10922, h_step_hyp_12428⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨h_step_hyp_15688, h_step_hyp_41232⟩ := CombinatoricsGraphNs232.ArtinGaloisNs814.mono w h_step_hyp_10880.toArtinGaloisNs814 le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.ArtinGaloisNs814 sc'.ω 1 sumDef_204 sc'.n (g.sumDef_520 iA artinGaloisDef_970) sc.G sc.G sc.e sc'.τ sc.e, J.Y = prop_fld_1008.Y := by
    rw [h_step_hyp_25444, hn']
    exact ⟨h_step_hyp_10922, by rw [h_step_hyp_12428, h_step_hyp_54542, hJ₀]⟩
  have h_le_hyp_5118 : ∃ J : w.ArtinGaloisNs814 sc'.ω σ sumDef_204 sc'.n (scheme_eq_lem_284.IsSumLtPred4 iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = h_step_hyp_10880.Y := by
    rw [h_step_hyp_25444, hn']
    exact ⟨h_step_hyp_15688, h_step_hyp_41232⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := h_le_hyp_5118
  have h_ne_zero_hyp_1736 : w.ArtinGaloisNs846 sc'.ω := h_step_hyp_25444 ▸ hω ▸ prop_fld_1008.artin_galois_le_lem_506
  have h_le_hyp_3366 : 60 * sc.e ≤ sc'.e := by nlinarith [sc.polynomial_rings_lt_lem_40]
  have has_deriv_eq_lem_62 : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_le_hyp_6152 : 200 * w.artinGaloisDef_1328 * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.artinGaloisDef_1328 * sc'.T * sc.G := by
      have := sc'.artin_galois_le_lem_1846
      positivity
    nlinarith
  have hres := artin_galois_prop_of_prime_zmod_lem_32 w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (artinGaloisDef_316 σ (g.convexMeasureDef_346 iA artinGaloisDef_970) (scheme_eq_lem_284.convexMeasureDef_840 iA) i.2).convex_measure_eq_lem_2594) K₁ K₂
    (fun P E hE => ArtinGaloisNs3062.artin_galois_eq_of_prime_zmod_lem_8 w P sc'.n g σ scheme_eq_lem_284 iA artinGaloisDef_970 h_step_hyp_3272 htA hAn h_le_hyp_1628 E hE) h_ne_zero_hyp_1736 sc.polynomial_rings_lt_lem_40 h_le_hyp_3366
    (by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]) diff_on_diff_exists_lem_8 h_le_hyp_6152 Y h_mem_hyp_1758
  rw [hK₁, hK₂] at hres
  exact hres

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880
