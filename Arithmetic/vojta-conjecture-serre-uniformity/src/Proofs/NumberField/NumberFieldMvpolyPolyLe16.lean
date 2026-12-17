import Proofs.WittVector.WittNumberFieldPlace7

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs409 AuxNs1135 aux_sym_311 auxDef_230 AuxNs5676)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_5167.V.aux_sym_7037.AuxNs207.AuxNs3555 (auxDef_3738 aux_sym_6714 aux_lem_11972 le_of_mvpoly_poly_lem_5)
open Fintype (card)

private theorem aux_le_lem_9930 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem aux_le_lem_6877 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem aux_le_lem_3101 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem aux_le_lem_3270 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (h_step_39170 : 1 ≤ P ^ E * ρ') (h_step_9098 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have h_step_36498 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have h_step_44540 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (aux_le_lem_3101 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have aux_sym_4786 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ aux_sym_4786, mul_min_of_nonneg _ _ aux_sym_4786, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right h_step_44540 h_step_53667.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left h_step_39170 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right h_step_44540 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right h_step_36498 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left h_step_9098 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem aux_lem_30363 : auxDef_1293 := by
  intro levels conclusion scale denominator a G G' hS aux_sym_8214 merge aux_sym_2690 input h_step_47351 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn h_step_3186 h_step_39163 h_step_39156 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have aux_sym_6035 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := aux_le_lem_9930 (s := g + a) (by omega)
  obtain ⟨den, cof, num, h_step_5863, h_step_28798, h_step_37129, hpres⟩ :=
    aux_sym_2690 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (aux_lem_11972 hcover (by omega))
  obtain ⟨h_step_857, h_step_13974⟩ : ∃ h_step_857 : ℕ, h_step_857 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = auxDef_3738 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, h_step_41074, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G h_step_857 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨aux_sym_3479, h_step_56129⟩ : ∃ aux_sym_3479 : ℕ, aux_sym_3479 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have h_step_21305 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ h_step_41074)
  rw [← h_step_13974, ← hk', ← h_step_56129] at h_step_21305
  have h_step_18826 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h_step_21241 := aux_le_lem_6877 (g + a)
  obtain ⟨ρ', h_step_47755, h_step_2738⟩ := aux_sym_8214 (Option γ) (aux_sym_311 (σ ⊕ ν) φ) (auxDef_230 ζ φ) (Option σ)
    den num aux_sym_311.aux_sym_167 (.inr (.inr 0)) n k' e aux_sym_3479 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (aux_sym_6714 h_step_5863 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have h_step_22850 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact aux_le_lem_3270 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) h_step_47755 hδ h_step_21305
  have h_step_53667 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G aux_sym_3479 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have h_step_51935 : (0 : ℝ) < card γ + 3 := by positivity
  have h_step_35682 : (0 : ℝ) < 4 * N + 1 := by positivity
  have h_step_22640 : 0 < ρ := by rw [hρ]; positivity
  have h_step_36804 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have h_step_24859 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ h_step_51935).mp h1
    linarith
  have h_step_733 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ h_step_35682).mp h1
    linarith
  have h_step_47369 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have h_step_23905 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 aux_sym_6035.le]
  refine ⟨ρ, h_step_22850, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G h_step_857) (G aux_sym_3479) (G' g) N den
    cof num δ C H r ρ ρ' hpres h_step_39156 ?_ hN h_step_2738 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) h_step_47369 (by omega) h_step_23905 h_step_22640 h_step_36804 h_step_24859 h_step_733⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e h_step_857 den cof num hn hW hpres (by omega)
      (aux_lem_11972 hcover (by omega)) (aux_sym_6714 h_step_5863 (by omega))
      (aux_sym_6714 h_step_28798 (by omega)) (fun l => aux_sym_6714 (h_step_37129 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ aux_sym_5952 hc ht' aux_sym_4395
    have hcov := aux_lem_11972 hcover (show g ≤ g + a by omega)
    have h_step_35628 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left h_step_35628 (by linarith)
    have h_step_23322 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this h_step_35628
    rw [hH]
    exact ⟨fun f i => le_of_mvpoly_poly_lem_5 quot (hcov.2.2.1 f i) hcov.1 hcard aux_sym_5952 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_step_23322) (aux_sym_4395.trans h_step_23322),
      fun f => le_of_mvpoly_poly_lem_5 quot (hcov.2.2.2 f) hcov.1 hcard aux_sym_5952 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans h_step_23322) (aux_sym_4395.trans h_step_23322)⟩

end aux_sym_5167.AuxNs108
