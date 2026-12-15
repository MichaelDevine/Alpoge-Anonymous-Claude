import Mathlib
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs852MvpolyPolySum

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568
open Matrix MvPolynomial
open W hiding ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred IsPolynomialRingsExistsPred436 PolynomialRingsNs234 IsArtinGaloisMemPred48 IsMvpolyPolyIdealExistsPred158 IsExpExistsPred16

section
variable (D : PolynomialRingsNs280)

theorem matrix_linear_eq_lem_11952 (c : ℂ) : D.ComplexAnalyticNs154 (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem matrix_linear_eq_lem_1696 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_2454 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem matrix_linear_eq_lem_11312 {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) : D.ComplexAnalyticNs154 (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem matrix_linear_eq_lem_10762 (M k : ℕ) : D.ArtinGaloisNs1316 M k (fun _ => 0) :=
  ⟨⟨matrix_linear_eq_lem_11952 D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem matrix_linear_eq_lem_1870 {M k : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ArtinGaloisNs1316 M k f) (hg : D.ArtinGaloisNs1316 M k g) :
    D.ArtinGaloisNs1316 M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨matrix_linear_eq_lem_1696 D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have h_ne_zero_hyp_1076 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') h_ne_zero_hyp_1076).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem matrix_linear_eq_lem_6074 {M k : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (c : ℂ) (hf : D.ArtinGaloisNs1316 M k f) :
    D.ArtinGaloisNs1316 M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨matrix_linear_eq_lem_11312 D (matrix_linear_eq_lem_11952 D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem matrix_linear_eq_lem_9914 {M k k' : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ArtinGaloisNs1316 M k f) (hg : D.ArtinGaloisNs1316 M k' g) :
    D.ArtinGaloisNs1316 M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨matrix_linear_eq_lem_11312 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem matrix_linear_eq_lem_13948 {M k : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : D.ArtinGaloisNs1316 M k f) (hg : D.ArtinGaloisNs1316 M k g) :
    D.ArtinGaloisNs1316 M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact matrix_linear_eq_lem_1870 hf (matrix_linear_eq_lem_6074 (-1) hg)

theorem sum_mem_lem_2150 {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (hf : ∀ i, D.ArtinGaloisNs1316 M k (f i)) :
    D.ArtinGaloisNs1316 M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_10762 (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact matrix_linear_eq_lem_1870 (hf i) ih

theorem matrix_linear_eq_lem_12210 {M k r : ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.ArtinGaloisNs1316 M k (u · l)) (x : Fin r → ℂ) :
    D.ArtinGaloisNs1316 M k (fun y => x ⬝ᵥ u y) := by
  show D.ArtinGaloisNs1316 M k (fun y => ∑ l, x l * u y l)
  exact sum_mem_lem_2150 Finset.univ (fun l y => x l * u y l) (fun l => matrix_linear_eq_lem_6074 (x l) (hu l))
end

theorem sum_eq_lem_2176 {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem matrix_linear_mem_lem_2790 (D : PolynomialRingsNs280) {n : ℕ} (H V : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.ComplexAnalyticNs154 (H · j))
    (hV : ∀ j, D.ComplexAnalyticNs154 (V · j)) (coeff_ne_zero_of_val_lem : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, D.ComplexAnalyticNs154 ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ h_step_hyp_38766 using hH
  choose χ hχ h_step_hyp_44558 using hV
  replace h_step_hyp_38766 : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := h_step_hyp_38766
  replace h_step_hyp_44558 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := h_step_hyp_44558
  let Φ : IsPolynomialRingsEqPred490 D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← h_step_hyp_38766 _ y hy, ← h_step_hyp_44558 _ y hy]
    exact sum_eq_lem_2176 (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact coeff_ne_zero_of_val_lem y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← h_step_hyp_38766 j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z IsConvexMeasureExistsPred82 h_le_hyp_12500
      obtain ⟨y', hy', rfl⟩ := h_le_hyp_12500
      have h_ne_zero_hyp_216 : H y' j₀ ≠ 0 := by rw [h_step_hyp_38766 j₀ y' hy']; exact IsConvexMeasureExistsPred82
      rw [key y' hy' j₀ h_ne_zero_hyp_216, div_eq_mul_inv, h_step_hyp_38766 j₀ y' hy', h_step_hyp_44558 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, h_step_hyp_38766 j₀ y hy, h_step_hyp_44558 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem matrix_linear_le_lem_1140 (n₀ N h_step_hyp_5210 Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : h_step_hyp_5210 ≤ n₀)
    (h_step_hyp_60622 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ h_step_hyp_5210) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have matrix_linear_eq_lem_12938 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have val_fld_6406 : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast h_step_hyp_60622) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have h_le_hyp_9770 : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_step_hyp_5210 := by exact_mod_cast hr'
  have h_le_hyp_14456 : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ h_step_hyp_5210 := h1
      _ ≤ T * T ^ N ^ 2 * T ^ h_step_hyp_5210 := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (Nat.pow_le_pow_left hN 2)) val_fld_2864)
            (pow_le_pow_right₀ val_fld_5822 hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn h_le_hyp_14456 (by positivity) val_fld_2864
      _ = T ^ e := by rw [he]; ring
  have h_step_hyp_45116 : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ val_fld_5822 (by rw [he]; omega)
  have h_lt_hyp_894 : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have val_fld_1524 : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_hyp_5862 : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) h_le_hyp_5862
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem matrix_linear_lt_lem_472 : IsPolynomialRingsEqPred1170 := by
  intro h_step_hyp_1230 n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ h_exists_hyp_264 h_step_hyp_60622 hE k r' n u h g k' S B hB0 hS hu hli hg h_eq_hyp_9086 hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : deriv_eq_zero_lem D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (h_step_hyp_1230 D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ deriv_eq_zero_lem D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have constantH : ∀ j, D.ArtinGaloisNs1316 M k' (g · j) := fun j => (hg j).1
  choose matrix_linear_eq_lem_2192 prop_fld_1970 using fun j => (hg j).2
  let H : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ := fun y j => matrix_linear_eq_lem_2192 j ⬝ᵥ u y
  have h_step_hyp_23480 : ∀ j, D.ArtinGaloisNs1316 M k (H · j) := fun j => matrix_linear_eq_lem_12210 hu (matrix_linear_eq_lem_2192 j)
  have discrLogAbsDef_4 : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => prop_fld_1970 j y hy
  have h_step_hyp_39146 : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => discrLogAbsDef_4 y hy ▸ (h_eq_hyp_9086 y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (h_eq_hyp_9086 y hy).2
    exact ⟨t, fun i => by rw [ht, discrLogAbsDef_4 y hy]; rfl⟩
  have artin_galois_eq_lem_9628 : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, CombinatoricsGraphNs186 B (t * u y l) := fun y => (hH y y.2).1.2
  have core_arithmetic_eq_lem_3266 : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, CombinatoricsGraphNs186 B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (MatrixLinearNs852.mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs186 B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose mvpoly_poly_ideal_mem_lem_34 h_le_hyp_5824 artin_galois_eq_lem_9628 using artin_galois_eq_lem_9628
  choose tg h_step_hyp_31186 core_arithmetic_eq_lem_3266 using core_arithmetic_eq_lem_3266
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2)
  have h_norm_le_hyp_36 : ∀ p q, CombinatoricsGraphNs186 (B + B) (R p q) := by
    intro p q
    show CombinatoricsGraphNs186 (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (mvpoly_poly_ideal_mem_lem_34 p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact MatrixLinearNs852.mvpoly_poly_eq_lem_20
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact MatrixLinearNs852.mul (core_arithmetic_eq_lem_3266 _ _) (artin_galois_eq_lem_9628 _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using MatrixLinearNs852.TensorLiouvilleStruct26 (MatrixLinearNs852.mul (core_arithmetic_eq_lem_3266 p.1 p.2.2) (artin_galois_eq_lem_9628 p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact MatrixLinearNs852.mvpoly_poly_eq_lem_20
  let V : ((Fin n × Fin r') → ℂ) → IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have h_step_hyp_14814 : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * mvpoly_poly_ideal_mem_lem_34 p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => matrix_linear_eq_lem_2192 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [h_step_hyp_14814]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * mvpoly_poly_ideal_mem_lem_34 p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have h_mem_hyp_2074 := MatrixLinearNs852.matrix_linear_eq_lem_8390 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) h_norm_le_hyp_36 hrank x₀ hx₀
  obtain ⟨v, ⟨h_mem_hyp_3984, h_step_hyp_30824⟩, y₂, hy₂, j₂, h_ne_zero_hyp_1860⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, CombinatoricsGraphNs186 (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v core_arithmetic_eq_lem_15176 => show v ∈ Z from hc v core_arithmetic_eq_lem_15176) h_mem_hyp_2074
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact h_step_hyp_39146 y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have h_step_hyp_30506 : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := h_mem_hyp_3984 (⟨y, hy⟩, i, j)
      rw [h_step_hyp_14814] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (h_step_hyp_31186 ⟨y, hy⟩ hg0) (h_le_hyp_5824 ⟨y, hy⟩))
      · exact h4
  have h_ne_zero_hyp_324 : ∀ j, D.ArtinGaloisNs1316 M k (V v · j) := fun j => matrix_linear_eq_lem_12210 hu (fun l => v (j, l))
  have h_step_hyp_33446 : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.ArtinGaloisNs1316 M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      matrix_linear_eq_lem_13948 (matrix_linear_eq_lem_9914 (constantH i) (h_ne_zero_hyp_324 j)) (matrix_linear_eq_lem_9914 (constantH j) (h_ne_zero_hyp_324 i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => h_step_hyp_30506 y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have h_norm_le_hyp_160 : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have matrix_linear_exists_lem_1318 : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := h_step_hyp_33446 y hy i j
      rw [ht i, ht j] at h5
      have core_arithmetic_eq_lem_23628 : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 core_arithmetic_eq_lem_23628).resolve_left matrix_linear_exists_lem_1318
    have ideal_iff_lem_88 : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [h_norm_le_hyp_160 y hy hgy]; ring
    have h_log_height_le_hyp_20 : D.ComplexAnalyticNs154 (fun y => 1 + m y) := matrix_linear_eq_lem_1696 D (matrix_linear_eq_lem_11952 D 1)
      (matrix_linear_eq_lem_2454 D (matrix_linear_eq_lem_11312 D (h_step_hyp_23480 i).1.1 (h_ne_zero_hyp_324 j).1.1) (matrix_linear_eq_lem_11312 D (h_step_hyp_23480 j).1.1 (h_ne_zero_hyp_324 i).1.1))
    rcases hE.core_arithmetic_eq_lem_25296 k' (g · l₁) (g · l₁) (fun y => 1 + m y) (constantH l₁) (constantH l₁) h_log_height_le_hyp_20 ideal_iff_lem_88 with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have matrix_linear_eq_lem_9940 : m y₁ = 0 := h_norm_le_hyp_160 y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + matrix_linear_eq_lem_9940
  obtain ⟨ψ, hψ, h_norm_mem_hyp_6⟩ := matrix_linear_mem_lem_2790 D H (V v) (fun j => (h_step_hyp_23480 j).1.1) (fun j => (h_ne_zero_hyp_324 j).1.1) h_step_hyp_39146
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => h_ne_zero_hyp_1860 (by rw [h_norm_mem_hyp_6 y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.core_arithmetic_eq_lem_25296 k (V v · j₂) (H · j₂) ψ (h_ne_zero_hyp_324 j₂) (h_step_hyp_23480 j₂) hψ (fun y hy => h_norm_mem_hyp_6 y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply h_ne_zero_hyp_1860
      rw [h_norm_mem_hyp_6 y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact MatrixLinearNs852.mono (h_step_hyp_30824 (j, l)) (matrix_linear_le_lem_1140 n₀ D.n (deriv_eq_zero_lem D) Δ M k n r' B hB0 h_exists_hyp_264 (hde.trans h_exists_hyp_264) h_step_hyp_60622 hr')
    · intro y hy j
      rw [prop_fld_1970 j y hy, ← hc y hy]
      exact (h_norm_mem_hyp_6 y hy j).symm

end PureShimura.PolynomialRingsNs1568
