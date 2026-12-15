import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14
import Proofs.CoreArithmetic.CoreArithmeticNs3332DerivNormLe
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs288CombinatoricsGraphLe
import Proofs.CoreArithmetic.CoreArithmeticNs454NormAbsEq

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

open Filter Topology
open CoreArithmeticNs3332 CombinatoricsGraphNs288 CoreArithmeticNs454

private theorem core_arithmetic_eq_lem_20524 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (i : Fin 3) (t : ℝ) :
    D (Pi.single i t) = t * D (Pi.single i 1) := by
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private theorem core_arithmetic_le_of_norm_abs_lem {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l Q : ℝ}
    (hE : ∀ l' > (0 : ℝ), ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l' →
      |v (l' • x + z) - l' ^ (n + 1) * v x - l' ^ n * D z| ≤ δ * l' ^ n * ‖z‖)
    (hδ : 0 < δ) (hl : 0 < l) (he : ‖e‖ ≤ 1) (hQ : ‖k‖ + ‖q‖ ≤ Q) (h_sum_eq_hyp_28 : 1 + c + Q ≤ r * l)
    (h_step_hyp_28484 : y = l • x + e) {m : ℕ} (hm : 1 ≤ m) :
    v (k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q) ≤
      (m : ℝ) ^ n * m * (l * l ^ n * v x) + (m : ℝ) ^ n * l ^ n * ((m : ℝ) *
        (D e + c * D (Pi.single 0 1)) + (D k - D q)) +
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_ne_zero_hyp_604 : 0 ≤ Q := (by positivity : (0 : ℝ) ≤ ‖k‖ + ‖q‖).trans hQ
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h1 : ‖e + Pi.single 0 (c : ℝ)‖ ≤ 1 + c := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 (c : ℝ) : Fin 3 → ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + c := by rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg hc0]; linarith
  have hz : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ (m : ℝ) * (1 + c + Q) := by
    calc _ ≤ ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ))‖ + ‖k - q‖ := norm_add_le _ _
      _ ≤ (m : ℝ) * (1 + c) + Q * 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        linarith [norm_sub_le k q]
      _ ≤ (m : ℝ) * (1 + c) + Q * m := by gcongr
      _ = (m : ℝ) * (1 + c + Q) := by ring
  have hzr : ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤ r * (m * l) := by
    refine hz.trans ?_
    calc (m : ℝ) * (1 + c + Q) ≤ m * (r * l) := mul_le_mul_of_nonneg_left h_sum_eq_hyp_28 hm0.le
      _ = r * (m * l) := by ring
  have h2 := (abs_le.1 (hE (m * l) (mul_pos hm0 hl) _ hzr)).2
  rw [show ((m : ℝ) * l) • x + ((m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)) =
      k + (m : ℝ) • (y + Pi.single 0 (c : ℝ)) - q by subst h_step_hyp_28484; simp only [mul_smul, smul_add]; abel] at h2
  simp only [map_add, map_sub, map_smul, smul_eq_mul, core_arithmetic_eq_lem_20524 D 0 (c : ℝ)] at h2
  rw [mul_pow, mul_pow, pow_succ, pow_succ] at h2
  have h3 : δ * ((m : ℝ) ^ n * l ^ n) * ‖(m : ℝ) • (e + Pi.single 0 (c : ℝ)) + (k - q)‖ ≤
      δ * ((m : ℝ) ^ n * l ^ n) * ((m : ℝ) * (1 + c + Q)) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  linarith

private theorem core_arithmetic_lt_of_norm_abs_lem {n : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x e y : Fin 3 → ℝ}
    {D : (Fin 3 → ℝ) →L[ℝ] ℝ} {δ r l : ℝ}
    (h_step_hyp_4898 : ∀ z : Fin 3 → ℝ, ‖z‖ ≤ r * l →
      |v (l • x + z) - l ^ (n + 1) * v x - l ^ n * D z| ≤ δ * l ^ n * ‖z‖)
    (hδ1 : δ ≤ 1) (val_fld_1682 : 1 ≤ l) (h_sum_eq_hyp_28 : 2 ≤ r * l) (he : ‖e‖ ≤ 1) (h_step_hyp_28484 : y = l • x + e)
    (h_le_hyp_14946 : 2 * ‖D‖ + 2 < l * v x) :
    0 < v (y - Pi.single 0 l⁻¹) := by
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have hz : ‖e - Pi.single 0 l⁻¹‖ ≤ 2 := by
    calc _ ≤ ‖e‖ + ‖(Pi.single 0 l⁻¹ : Fin 3 → ℝ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h_ne_zero_hyp_608)]
        have : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_1682
        linarith
      _ = 2 := by norm_num
  have h1 := (abs_le.1 (h_step_hyp_4898 _ (hz.trans h_sum_eq_hyp_28))).1
  rw [show l • x + (e - Pi.single 0 l⁻¹) = y - Pi.single 0 l⁻¹ by rw [h_step_hyp_28484]; abel, pow_succ] at h1
  have h2 : |D (e - Pi.single 0 l⁻¹)| ≤ ‖D‖ * ‖e - Pi.single 0 l⁻¹‖ := by
    have h := D.le_opNorm (e - Pi.single 0 l⁻¹)
    rwa [Real.norm_eq_abs] at h
  have h3 : 0 ≤ ‖e - Pi.single 0 l⁻¹‖ := norm_nonneg _
  have hL : 0 < l ^ n := pow_pos h_ne_zero_hyp_608 n
  have hG : 0 ≤ ‖D‖ := norm_nonneg D
  have p1 : 0 ≤ l ^ n * (D (e - Pi.single 0 l⁻¹) + ‖D‖ * ‖e - Pi.single 0 l⁻¹‖) :=
    mul_nonneg hL.le (by linarith [neg_abs_le (D (e - Pi.single 0 l⁻¹))])
  have p2 : δ * ‖e - Pi.single 0 l⁻¹‖ ≤ 1 * 2 := by
    rcases le_or_gt 0 δ with hδ | hδ
    · exact mul_le_mul hδ1 hz h3 zero_le_one
    · have := mul_nonpos_iff.2 (Or.inr ⟨hδ.le, h3⟩); linarith
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ l ^ n * (2 - δ * ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg hL.le (by linarith)
  have matrix_linear_le_lem_512 : 0 ≤ l ^ n * ‖D‖ * (2 - ‖e - Pi.single 0 l⁻¹‖) := mul_nonneg (by positivity) (by linarith)
  have core_arithmetic_iff_lem_736 : 0 < l ^ n * (l * v x - 2 * ‖D‖ - 2) := mul_pos hL (by linarith)
  linarith

private theorem core_arithmetic_prop_lem_2126 {n c m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {F R V l L CoreArithmeticNs578 matrixLinearDef_936 idealDerivDef_2 MatrixLinearNs2350 h A matrix_linear_eq_lem_4104 δ G Q C1 ArtinGaloisNs674 : ℝ}
    (hδ1 : δ ≤ 1) (val_fld_5668 : 1 ≤ L) (h_ne_zero_hyp_1506 : 0 ≤ G) (h_ne_zero_hyp_604 : 0 ≤ Q) (h_eq_hyp_2366 : 0 ≤ C1) (h_le_hyp_9218 : 0 ≤ ArtinGaloisNs674)
    (mvpoly_poly_ideal_exists_lem_42 : F * R ≤ (m : ℝ) ^ n * m * (l * L * V) + (m : ℝ) ^ n * L * ((m : ℝ) * (CoreArithmeticNs578 + c * matrixLinearDef_936) + (idealDerivDef_2 - MatrixLinearNs2350)) +
      δ * ((m : ℝ) ^ n * L) * ((m : ℝ) * (1 + c + Q)) + δ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : (m : ℝ) ^ (n + 1) * h - A * m ^ n * matrix_linear_eq_lem_4104 ≤ F * R)
    (hlo : L * (c * matrixLinearDef_936 - C1 * δ) ≤ h - l * L * V - L * CoreArithmeticNs578)
    (polynomial_rings_eq_lem_496 : |matrix_linear_eq_lem_4104 - L * matrixLinearDef_936| ≤ L * (ArtinGaloisNs674 * δ)) (hg0 : |matrixLinearDef_936| ≤ G) (h_le_hyp_10258 : idealDerivDef_2 - MatrixLinearNs2350 ≤ G * Q) :
    |F * R - (m : ℝ) ^ (n + 1) * h| ≤ L * ((n : ℝ) ^ n * |A| * (G + ArtinGaloisNs674) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) := by
  have h_le_hyp_4530 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hP0 : 0 ≤ (m : ℝ) ^ n := by positivity
  have hP : (m : ℝ) ^ n ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hmn' n
  have h_step_hyp_1450 : (m : ℝ) ^ n * m ≤ (n : ℝ) ^ n * n := mul_le_mul hP hmn' (by linarith) (by positivity)
  rw [pow_succ] at polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [pow_succ (m : ℝ), pow_succ (n : ℝ), abs_le]
  constructor
  · have v2 : |matrix_linear_eq_lem_4104| ≤ L * (G + ArtinGaloisNs674) := by
      have h1 : |L * matrixLinearDef_936| ≤ L * G := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)]
        exact mul_le_mul_of_nonneg_left hg0 (by linarith)
      have h2 : L * (ArtinGaloisNs674 * δ) ≤ L * ArtinGaloisNs674 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h_le_hyp_9218 hδ1) (by linarith)
      have h3 := abs_sub_abs_le_abs_sub matrix_linear_eq_lem_4104 (L * matrixLinearDef_936)
      linarith
    have v1 : |A * (m : ℝ) ^ n * matrix_linear_eq_lem_4104| = |A| * (m : ℝ) ^ n * |matrix_linear_eq_lem_4104| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hP0]
    have v3 : |A| * (m : ℝ) ^ n * |matrix_linear_eq_lem_4104| ≤ |A| * (n : ℝ) ^ n * (L * (G + ArtinGaloisNs674)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg A)) v2 (abs_nonneg _) (by positivity)
    have matrix_linear_le_lem_1238 := le_abs_self (A * (m : ℝ) ^ n * matrix_linear_eq_lem_4104)
    have primeSpectrumIdealPrimeDef_4 : 0 ≤ L * ((n : ℝ) ^ n * G * Q) := by positivity
    have v6 : 0 ≤ L * ((n : ℝ) ^ n * n * C1) := by positivity
    have h_step_hyp_39770 : 0 ≤ L * ((n : ℝ) ^ n * n * (1 + c + Q)) := by positivity
    linarith
  · have u1 : 0 ≤ (m : ℝ) ^ n * m * (h - l * L * V - L * CoreArithmeticNs578 - L * (c * matrixLinearDef_936 - C1 * δ)) :=
      mul_nonneg (by positivity) (by linarith)
    have core_arithmetic_eq_lem_20322 : 0 ≤ (m : ℝ) ^ n * L * (G * Q - (idealDerivDef_2 - MatrixLinearNs2350)) := mul_nonneg (by positivity) (by linarith)
    have wittMvpolyPolyDef_84 : 0 ≤ ((n : ℝ) ^ n - (m : ℝ) ^ n) * L * G * Q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_ne_zero_hyp_1506) h_ne_zero_hyp_604
    have u4 : 0 ≤ (m : ℝ) ^ n * m * L * C1 * (1 - δ) := mul_nonneg (by positivity) (by linarith)
    have h_lt_hyp_1872 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * C1 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h_eq_hyp_2366
    have h_eq_hyp_2792 : 0 ≤ (1 - δ) * ((m : ℝ) ^ n * m) * L * (1 + c + Q) := mul_nonneg (by positivity) (by positivity)
    have h_le_hyp_13770 : 0 ≤ ((n : ℝ) ^ n * n - (m : ℝ) ^ n * m) * L * (1 + c + Q) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h_le_hyp_15110 : 0 ≤ L * ((n : ℝ) ^ n * |A| * (G + ArtinGaloisNs674)) := by positivity
    linarith

private theorem core_arithmetic_prop_lem_1638 {n : ℕ} {CoreArithmeticNs2252 F CoreArithmeticNs782 S MatrixLinearNs898 Pm L K' A' coreArithmeticDef_352 idealDerivDef_2 MatrixLinearNs2350 δ h ArtinGaloisNs1956 l V CoreArithmeticNs578 matrixLinearDef_936 c C1 ArtinGaloisNs674 Q : ℝ}
    (hF : F = (n + 1) * CoreArithmeticNs2252) (hFn : 0 < CoreArithmeticNs2252) (prop_fld_2190 : 0 ≤ CoreArithmeticNs782) (val_fld_5668 : 1 ≤ L) (hδ : 0 < δ) (h_step_hyp_1450 : 0 ≤ Pm)
    (hMp : 0 ≤ MatrixLinearNs898) (hA' : A' = L * K' / F)
    (h_step_hyp_49848 : CoreArithmeticNs782 * ((coreArithmeticDef_352 / (n + 1) - δ) / 2) - 2 ^ n * A' * S ≤ ArtinGaloisNs1956 - Pm * MatrixLinearNs898 * h / F)
    (hR1 : F * ArtinGaloisNs1956 ≤ Pm * MatrixLinearNs898 * (l * L * V) + Pm * L * (MatrixLinearNs898 * (CoreArithmeticNs578 + c * matrixLinearDef_936) + (idealDerivDef_2 - MatrixLinearNs2350)) +
      δ * (Pm * L) * (MatrixLinearNs898 * (1 + c + Q)) + δ)
    (hlo : L * (c * matrixLinearDef_936 - C1 * δ) ≤ h - l * L * V - L * CoreArithmeticNs578)
    (abs_eq_lem_1206 : L * idealDerivDef_2 - L * (3 * Q * ArtinGaloisNs674 * δ) ≤ coreArithmeticDef_352) :
    CoreArithmeticNs2252 / 2 * CoreArithmeticNs782 * idealDerivDef_2 - 2 ^ n * K' * S ≤ Pm * (idealDerivDef_2 - MatrixLinearNs2350) + δ * (Pm * MatrixLinearNs898 * C1 + Pm * (MatrixLinearNs898 * (1 + c + Q)) + 1 +
      CoreArithmeticNs2252 * CoreArithmeticNs782 * (3 * Q * ArtinGaloisNs674) / 2 + F * CoreArithmeticNs782 / 2) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have m1 := mul_le_mul_of_nonneg_left h_step_hyp_49848 hF0.le
  have e1 : F * (CoreArithmeticNs782 * ((coreArithmeticDef_352 / (n + 1) - δ) / 2) - 2 ^ n * A' * S) =
      CoreArithmeticNs2252 * CoreArithmeticNs782 * coreArithmeticDef_352 / 2 - F * CoreArithmeticNs782 * δ / 2 - 2 ^ n * (L * K') * S := by
    rw [hA', hF]; field_simp
  have e2 : F * (ArtinGaloisNs1956 - Pm * MatrixLinearNs898 * h / F) = F * ArtinGaloisNs1956 - Pm * MatrixLinearNs898 * h := by field_simp
  have abelianHeightsDef_260 : 0 ≤ Pm * MatrixLinearNs898 * (h - l * L * V - L * CoreArithmeticNs578 - L * (c * matrixLinearDef_936 - C1 * δ)) :=
    mul_nonneg (mul_nonneg h_step_hyp_1450 hMp) (by linarith)
  have complexAnalyticDef_38 : 0 ≤ CoreArithmeticNs2252 * CoreArithmeticNs782 / 2 * (coreArithmeticDef_352 - (L * idealDerivDef_2 - L * (3 * Q * ArtinGaloisNs674 * δ))) :=
    mul_nonneg (by positivity) (by linarith)
  have complexAnalyticDef_128 : 0 ≤ δ * (L - 1) * (1 + F * CoreArithmeticNs782 / 2) := mul_nonneg (mul_nonneg hδ.le (by linarith)) (by positivity)
  have key : L * (CoreArithmeticNs2252 / 2 * CoreArithmeticNs782 * idealDerivDef_2 - 2 ^ n * K' * S) ≤ L * (Pm * (idealDerivDef_2 - MatrixLinearNs2350) + δ * (Pm * MatrixLinearNs898 * C1 +
      Pm * (MatrixLinearNs898 * (1 + c + Q)) + 1 + CoreArithmeticNs2252 * CoreArithmeticNs782 * (3 * Q * ArtinGaloisNs674) / 2 + F * CoreArithmeticNs782 / 2)) := by
    linarith only [m1, e1, e2, hR1, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128]
  exact le_of_mul_le_mul_left key (by linarith)

private theorem norm_sum_le_of_abs_lem_6 {k b g : Fin 3 → ℝ} {L ε : ℝ} (hb : ∀ i, |b i - L * g i| ≤ ε) :
    L * ∑ i, k i * g i - 3 * ‖k‖ * ε ≤ k ⬝ᵥ b := by
  have h_abs_hyp_36 : ∀ i, L * (k i * g i) - ‖k‖ * ε ≤ k i * b i := by
    intro i
    have h2 : |k i| ≤ ‖k‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm k i
    have h3 : |k i * (b i - L * g i)| ≤ ‖k‖ * ε := by
      rw [abs_mul]; exact mul_le_mul h2 (hb i) (abs_nonneg _) (norm_nonneg _)
    have h4 := neg_abs_le (k i * (b i - L * g i))
    have h5 : k i * (b i - L * g i) = k i * b i - L * (k i * g i) := by ring
    linarith
  simp only [dotProduct, Fin.sum_univ_three]
  linarith [h_abs_hyp_36 0, h_abs_hyp_36 1, h_abs_hyp_36 2]
private theorem sum_eq_lem_1888 (D : (Fin 3 → ℝ) →L[ℝ] ℝ) (k : Fin 3 → ℝ) :
    D k = ∑ i, k i * D (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single k]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => core_arithmetic_eq_lem_20524 D i (k i)

private theorem core_arithmetic_prop_of_diff_lem_2 (hdiff : IsTendstoAbsEqZeroPred) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η)
    {G Q C1 ArtinGaloisNs674 K' : ℝ} (hG : G = ‖fderiv ℝ v x‖) (hQ : Q = ‖k‖ + ‖q‖) (val_fld_5610 : C1 = (1 + c) * (G + 4))
    (val_fld_1540 : ArtinGaloisNs674 = 2 + c + C1) (hK' : K' = (n : ℝ) ^ n * |A| * (G + ArtinGaloisNs674) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1) {M : ℕ} (hM : n ≤ M) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k - 2 ^ n * K' * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤
      ((M : ℝ) + 1) ^ n * (fderiv ℝ v x k - fderiv ℝ v x q) + δ * (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * ArtinGaloisNs674) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by
  set D := fderiv ℝ v x with hD
  have h_ne_zero_hyp_1506 : 0 ≤ G := hG ▸ norm_nonneg _
  have h_ne_zero_hyp_604 : 0 ≤ Q := by rw [hQ]; positivity
  have h_eq_hyp_2366 : 0 ≤ C1 := by rw [val_fld_5610]; positivity
  have h_le_hyp_9218 : 0 ≤ ArtinGaloisNs674 := by rw [val_fld_1540]; positivity
  obtain ⟨r, hr, hE⟩ := deriv_norm_le_of_diff_lem_14 hd hom hδ
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min r 1 / 2 := ⟨_, rfl⟩
  have h_le_hyp_8702 : 0 < τ := by rw [hτ]; exact half_pos (lt_min hr one_pos)
  obtain ⟨l, hl⟩ : ∃ l : ℝ,
      l = max (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)) + 1 := ⟨_, rfl⟩
  have h_le_hyp_6090 := le_max_left (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_eq_hyp_1844 := le_max_right (max 1 (1 / (τ * δ))) (max (2 * (1 + c + Q) / r) ((2 * G + 2) / v x))
  have h_eq_hyp_792 := le_max_left (1 : ℝ) (1 / (τ * δ))
  have h_eq_hyp_9378 := le_max_right (1 : ℝ) (1 / (τ * δ))
  have h_eq_hyp_204 := le_max_left (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have h_eq_hyp_172 := le_max_right (2 * (1 + c + Q) / r) ((2 * G + 2) / v x)
  have val_fld_1682 : 1 ≤ l := by rw [hl]; linarith only [h_le_hyp_6090, h_eq_hyp_792]
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have h_le_hyp_5990 : 1 ≤ min r 1 / 2 * l * δ := by
    rw [← hτ]
    have h1 : 1 / (τ * δ) < l := by rw [hl]; linarith only [h_le_hyp_6090, h_eq_hyp_9378]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith only [h1]
  have h_sum_eq_hyp_28 : 2 * (1 + c + Q) ≤ r * l := by
    have h1 : 2 * (1 + c + Q) / r < l := by rw [hl]; linarith only [h_eq_hyp_1844, h_eq_hyp_204]
    rw [div_lt_iff₀ hr] at h1
    linarith only [h1]
  have h_le_hyp_14946 : 2 * ‖D‖ + 2 < l * v x := by
    have h1 : (2 * G + 2) / v x < l := by rw [hl]; linarith only [h_eq_hyp_1844, h_eq_hyp_172]
    rw [div_lt_iff₀ hx] at h1
    rw [← hG]
    linarith only [h1]
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℤ, w = fun i => ⌈l * x i⌉ := ⟨_, rfl⟩
  have hy : ‖(fun i => (w i : ℝ)) - l • x‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [hw, Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [Int.le_ceil (l * x i), Int.ceil_lt_add_one (l * x i)]
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℝ, e = (fun i => (w i : ℝ)) - l • x := ⟨_, rfl⟩
  have h_step_hyp_28484 : (fun i => (w i : ℝ)) = l • x + e := by rw [he]; abel
  rw [← he] at hy
  have h_le_hyp_10776 : 2 ≤ r * l := by linarith only [h_sum_eq_hyp_28, h_ne_zero_hyp_604, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos := core_arithmetic_lt_of_norm_abs_lem (hE l h_ne_zero_hyp_608) hδ1 val_fld_1682 h_le_hyp_10776 hy h_step_hyp_28484 h_le_hyp_14946
  obtain ⟨h, h', b', b, hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566, h5⟩ := H w l⁻¹ (inv_pos.2 h_ne_zero_hyp_608) hpos
  obtain ⟨hlo, -, matrix_linear_eq_lem_7622⟩ := core_arithmetic_prop_of_norm_abs_lem (n := n) hδ hδ1 hr val_fld_1682 h_le_hyp_5990 (by linarith only [h_sum_eq_hyp_28, h_ne_zero_hyp_604])
    (hE l h_ne_zero_hyp_608) (by rw [← he]; exact hy) hb1 hb2 h_mem_hyp_4052 h_step_hyp_38566
  rw [← he, pow_succ', ← hG, ← val_fld_5610] at hlo
  rw [← hG, ← val_fld_5610, ← val_fld_1540] at matrix_linear_eq_lem_7622
  obtain ⟨R, h_eq_hyp_5188, hRb, h_le_hyp_12520⟩ := h5 (M + 1) δ hδ
  have h_mem_hyp_1032 : ‖k‖ + ‖q‖ ≤ Q := hQ.ge
  have h_le_hyp_7814 : 1 + c + Q ≤ r * l := by linarith only [h_sum_eq_hyp_28, h_ne_zero_hyp_604, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have h_le_hyp_10258 : D k - D q ≤ G * Q := by
    have h1 : |D (k - q)| ≤ ‖D‖ * ‖k - q‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm (k - q)
    have h2 : ‖k - q‖ ≤ Q := (norm_sub_le k q).trans h_mem_hyp_1032
    rw [map_sub, ← hG] at h1
    have := mul_le_mul_of_nonneg_left h2 h_ne_zero_hyp_1506
    linarith [le_abs_self (D k - D q)]
  have hg0 : |D (Pi.single 0 1)| ≤ G := by
    have h1 : |D (Pi.single 0 1)| ≤ ‖D‖ * ‖(Pi.single 0 1 : Fin 3 → ℝ)‖ := by
      simpa [Real.norm_eq_abs] using D.le_opNorm (Pi.single 0 1)
    rw [Pi.norm_single, norm_one, mul_one, ← hG] at h1
    exact h1
  have val_fld_5668 : 1 ≤ l ^ n := one_le_pow₀ val_fld_1682
  have hFn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hF : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by push_cast [Nat.factorial_succ]; ring
  have h_lt_hyp_1550 : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = l ^ n * K' / (n + 1).factorial := ⟨_, rfl⟩
  have h_eq_zero_hyp_48 : ∀ m ∈ Set.Icc 1 n, |R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial| ≤ A' := by
    rintro m ⟨hm1, hmn⟩
    have mvpoly_poly_ideal_exists_lem_42 := (h_le_hyp_12520 m (by omega)).trans (add_le_add (core_arithmetic_le_of_norm_abs_lem (D := D) hE hδ h_ne_zero_hyp_608 hy h_mem_hyp_1032 h_le_hyp_7814 h_step_hyp_28484 hm1) le_rfl)
    have hb := core_arithmetic_prop_lem_2126 hm1 hmn hδ1 val_fld_5668 h_ne_zero_hyp_1506 h_ne_zero_hyp_604 h_eq_hyp_2366 h_le_hyp_9218 mvpoly_poly_ideal_exists_lem_42 (hRb m hm1) hlo (matrix_linear_eq_lem_7622 0) hg0 h_le_hyp_10258
    rw [← hK'] at hb
    rw [hA', show R m - (m : ℝ) ^ (n + 1) * h / (n + 1).factorial =
      ((n + 1).factorial * R m - (m : ℝ) ^ (n + 1) * h) / (n + 1).factorial by field_simp,
      abs_div, abs_of_pos h_lt_hyp_1550]
    exact div_le_div_of_nonneg_right hb h_lt_hyp_1550.le
  have h_step_hyp_49848 := (hdiff n R).2 h (k ⬝ᵥ b / (n + 1) - δ) A' M h_eq_hyp_5188 h_eq_zero_hyp_48
  have hR1 := (h_le_hyp_12520 (M + 1) le_rfl).trans
    (add_le_add (core_arithmetic_le_of_norm_abs_lem (D := D) hE hδ h_ne_zero_hyp_608 hy h_mem_hyp_1032 h_le_hyp_7814 h_step_hyp_28484 (Nat.le_add_left 1 M)) le_rfl)
  push_cast at hR1 h_step_hyp_49848
  rw [pow_succ] at h_step_hyp_49848
  have abs_eq_lem_1206 : l ^ n * D k - l ^ n * (3 * Q * ArtinGaloisNs674 * δ) ≤ k ⬝ᵥ b := by
    have h1 := norm_sum_le_of_abs_lem_6 (k := k) (g := fun i => D (Pi.single i 1)) matrix_linear_eq_lem_7622
    rw [← sum_eq_lem_1888 D k] at h1
    have h2 : 3 * ‖k‖ * (l ^ n * (ArtinGaloisNs674 * δ)) ≤ l ^ n * (3 * Q * ArtinGaloisNs674 * δ) := by
      have : ‖k‖ ≤ Q := by linarith only [h_mem_hyp_1032, norm_nonneg q]
      have h3 : 0 ≤ l ^ n * (ArtinGaloisNs674 * δ) := by positivity
      have := mul_le_mul_of_nonneg_right this h3
      linarith
    linarith
  exact core_arithmetic_prop_lem_1638 hF hFn (Nat.cast_nonneg _) val_fld_5668 hδ (by positivity) (by positivity) hA' h_step_hyp_49848 hR1 hlo abs_eq_lem_1206

private theorem core_arithmetic_prop_of_diff_lem_4 (hdiff : IsTendstoAbsEqZeroPred) {n c : ℕ} {v : (Fin 3 → ℝ) → ℝ} {x k q : Fin 3 → ℝ} {A : ℝ}
    (hx : 0 < v x) (hd : DifferentiableAt ℝ v x) (hom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z)
    (H : ∀ (w : Fin 3 → ℤ) (ε : ℝ), 0 < ε → 0 < v ((fun i => (w i : ℝ)) - Pi.single 0 ε) →
      ∃ (h h' b' : ℝ) (b : Fin 3 → ℝ),
      v ((fun i => (w i : ℝ)) - Pi.single 0 ε) ≤ h' ∧ (∀ t, h' + t * b' ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 t)) ∧
      h' + c * b' ≤ h ∧ (∀ i t, h + t * b i ≤ v ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) + Pi.single i t)) ∧
      ∀ (M : ℕ), ∀ η > (0 : ℝ), ∃ R : ℕ → ℝ,
        (∀ m : ℕ, 1 ≤ m → m * h + (n * h + (k ⬝ᵥ b / (n + 1) - η)) / 2 ≤ (fwdDiff 1)^[n] R m) ∧
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (n + 1) * h - A * m ^ n * b 0 ≤ (n + 1).factorial * R m) ∧
        ∀ m ≤ M, (n + 1).factorial * R m ≤ v (k + (m : ℝ) • ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ)) - q) + η) :
    ∃ K : ℝ, ∀ M : ℕ, n ≤ M → (n.factorial : ℝ) / 2 * M.choose n * fderiv ℝ v x k -
      K * ∑ j ∈ Finset.range n, (M.choose j : ℝ) ≤ ((M : ℝ) + 1) ^ n * fderiv ℝ v x (k - q) := by
  obtain ⟨G, hG⟩ : ∃ G, G = ‖fderiv ℝ v x‖ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ‖k‖ + ‖q‖ := ⟨_, rfl⟩
  obtain ⟨C1, val_fld_5610⟩ : ∃ C1 : ℝ, C1 = (1 + c) * (G + 4) := ⟨_, rfl⟩
  obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ : ∃ ArtinGaloisNs674 : ℝ, ArtinGaloisNs674 = 2 + c + C1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (n : ℝ) ^ n * |A| * (G + ArtinGaloisNs674) + n ^ n * G * Q + n ^ (n + 1) * C1 +
      n ^ (n + 1) * (1 + c + Q) + 1 := ⟨_, rfl⟩
  refine ⟨2 ^ n * K', fun M hM => ?_⟩
  have core_arithmetic_exists_lem_630 := fun (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) =>
    core_arithmetic_prop_of_diff_lem_2 hdiff hx hd hom H hG hQ val_fld_5610 val_fld_1540 hK' hM hδ hδ1
  have h_le_hyp_11320 : 0 ≤ (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * ArtinGaloisNs674) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) := by rw [val_fld_1540, val_fld_5610, hQ, hG]; positivity
  generalize (((M : ℝ) + 1) ^ n * ((M : ℝ) + 1) * C1 +
        ((M : ℝ) + 1) ^ n * (((M : ℝ) + 1) * (1 + c + Q)) + 1 + n.factorial * (M.choose n : ℝ) * (3 * Q * ArtinGaloisNs674) / 2 +
        (n + 1).factorial * (M.choose n : ℝ) / 2) = PolynomialRingsNs308 at core_arithmetic_exists_lem_630 h_le_hyp_11320
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  have hδ : 0 < min 1 (θ / (PolynomialRingsNs308 + 1)) := lt_min one_pos (by positivity)
  have h_eq_hyp_322 := core_arithmetic_exists_lem_630 _ hδ (min_le_left _ _)
  have h_step_hyp_47216 : min 1 (θ / (PolynomialRingsNs308 + 1)) * PolynomialRingsNs308 ≤ θ := by
    calc min 1 (θ / (PolynomialRingsNs308 + 1)) * PolynomialRingsNs308 ≤ θ / (PolynomialRingsNs308 + 1) * (PolynomialRingsNs308 + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) h_le_hyp_11320 (by positivity)
      _ = θ := by field_simp
  rw [map_sub]
  linarith

theorem ConvexMeasureNs1260 : IsCoreArithmeticEqPred1986 := by
  intro hdiff n c v x k q A _ hx hd hom H
  obtain ⟨K, hK⟩ := core_arithmetic_prop_of_diff_lem_4 hdiff hx hd hom H
  have := combinatorics_graph_le_of_sum_lem_10 hK
  simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
  linarith

end Arithmetic2.MilnorWood.CoreArithmeticNs56
