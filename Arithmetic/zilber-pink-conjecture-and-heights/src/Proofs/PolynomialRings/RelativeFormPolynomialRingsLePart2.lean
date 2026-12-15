import Proofs.WittSubspace.RelativeFormWittSubspaceLePart2

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize AbelianHeightsStateNs CoreArithmeticNs596 WittSubspaceNs64 WittSubspaceStruct6 CoreArithmeticNs3336)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open Arithmetic2.V.EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2 (IsWittSubspaceLePred62 witt_subspace_prop_of_mvpoly_poly_lem_190 witt_subspace_prop_lem_346 witt_subspace_le_of_mvpoly_poly_lem_22)
open Fintype (card)

private theorem polynomial_rings_le_lem_1822 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem polynomial_rings_le_lem_1268 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem polynomial_rings_le_lem_572 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem polynomial_rings_le_lem_610 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_le_hyp_10960 : 1 ≤ P ^ E * ρ') (h_le_hyp_2484 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_ne_zero_hyp_1314 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have h_step_hyp_50318 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (polynomial_rings_le_lem_572 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have val_fld_2864 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ val_fld_2864, mul_min_of_nonneg _ _ val_fld_2864, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right h_step_hyp_50318 h_lt_hyp_2194.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_le_hyp_10960 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right h_step_hyp_50318 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_ne_zero_hyp_1314 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_le_hyp_2484 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem nat_deg_eq_lem_196 : IsWittSubspaceEqPred126 := by
  intro levels conclusion scale denominator a G G' hS computable_eq_lem_998 merge mvpolyPolyDef_368 input h_step_hyp_53488 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_norm_le_hyp_6 h_step_hyp_44322 h_step_hyp_44314 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have prop_fld_1244 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := polynomial_rings_le_lem_1822 (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_step_hyp_6708, h_step_hyp_32674, h_step_hyp_42096, hpres⟩ :=
    mvpolyPolyDef_368 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (witt_subspace_prop_lem_346 hcover (by omega))
  obtain ⟨h_step_hyp_1028, h_exists_hyp_126⟩ : ∃ h_step_hyp_1028 : ℕ, h_step_hyp_1028 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = IsWittSubspaceLePred62 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, h_dvd_hyp_186, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_step_hyp_1028 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨polynomialRingsDef_390, h_le_hyp_15442⟩ : ∃ polynomialRingsDef_390 : ℕ, polynomialRingsDef_390 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_step_hyp_24042 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ h_dvd_hyp_186)
  rw [← h_exists_hyp_126, ← hk', ← h_le_hyp_15442] at h_step_hyp_24042
  have h_step_hyp_21298 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h_dvd_hyp_98 := polynomial_rings_le_lem_1268 (g + a)
  obtain ⟨ρ', h_eq_hyp_8320, h_step_hyp_3164⟩ := computable_eq_lem_998 (Option γ) (WittSubspaceNs64 (σ ⊕ ν) φ) (WittSubspaceStruct6 ζ φ) (Option σ)
    den num WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) n k' e polynomialRingsDef_390 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have h_le_hyp_6354 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact polynomial_rings_le_lem_610 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_eq_hyp_8320 hδ h_step_hyp_24042
  have h_lt_hyp_2194 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G polynomialRingsDef_390 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_ne_zero_hyp_1938 : (0 : ℝ) < card γ + 3 := by positivity
  have h_lt_hyp_1470 : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_lt_hyp_894 : 0 < ρ := by rw [hρ]; positivity
  have h_le_hyp_10326 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have h_le_hyp_6920 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_ne_zero_hyp_1938).mp h1
    linarith
  have h_le_hyp_186 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ h_lt_hyp_1470).mp h1
    linarith
  have h_step_hyp_53510 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_le_hyp_6670 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 prop_fld_1244.le]
  refine ⟨ρ, h_le_hyp_6354, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_step_hyp_1028) (G polynomialRingsDef_390) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_step_hyp_44314 ?_ hN h_step_hyp_3164 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) h_step_hyp_53510 (by omega) h_le_hyp_6670 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_6920 h_le_hyp_186⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_step_hyp_1028 den cof num hn hW hpres (by omega)
      (witt_subspace_prop_lem_346 hcover (by omega)) (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_6708 (by omega))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 h_step_hyp_32674 (by omega)) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (h_step_hyp_42096 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ matrix_eq_zero_lem_168 hc ht' val_fld_2606
    have hcov := witt_subspace_prop_lem_346 hcover (show g ≤ g + a by omega)
    have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left h_lt_hyp_1466 (by linarith)
    have h_abs_le_hyp_124 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this h_lt_hyp_1466
    rw [hH]
    exact ⟨fun f i => witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcov.2.2.1 f i) hcov.1 hcard matrix_eq_zero_lem_168 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_abs_le_hyp_124) (val_fld_2606.trans h_abs_le_hyp_124),
      fun f => witt_subspace_le_of_mvpoly_poly_lem_22 quot (hcov.2.2.2 f) hcov.1 hcard matrix_eq_zero_lem_168 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_abs_le_hyp_124) (val_fld_2606.trans h_abs_le_hyp_124)⟩

end Arithmetic2.RelativeForm
