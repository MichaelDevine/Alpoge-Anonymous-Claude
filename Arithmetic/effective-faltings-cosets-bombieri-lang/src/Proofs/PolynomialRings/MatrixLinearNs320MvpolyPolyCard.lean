import Proofs.AbelianHeights.MatrixLinearNs320MvpolyPolyStruct152

noncomputable section

namespace Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320

open MvPolynomial Module Height AmpleCotangent.MatrixLinearNs326

private theorem mvpoly_poly_card_lt_lem_2 {q : ℕ} (hq : 0 < q) (N : ℕ) : 0 < Fintype.card (PolynomialRingsNs1082 q N) := by
  refine Fintype.card_pos_iff.mpr ⟨⟨fun i => if i = ⟨0, hq⟩ then Fin.last N else 0, ?_⟩⟩
  simp [apply_ite (fun x : Fin (N + 1) => (x : ℕ))]

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_960 {K α π : Type} [Field K] {q m a N₀ : ℕ}
    {ω : α → MvPolynomial (Fin q) K} {l : π → MvPolynomial (Fin q) K} (hω : ∀ e, (ω e).IsHomogeneous m)
    (hl : ∀ p, (l p).IsHomogeneous 1) (A : Fin a → α) (B : Fin N₀ → π) :
    (mvpolyPolyMvpolyDef_72 ω l A B).IsHomogeneous (N₀ + a * m) := by
  have h := (IsHomogeneous.prod Finset.univ (fun i => ω (A i)) (fun _ => m) fun i _ => hω (A i)).mul
    (IsHomogeneous.prod Finset.univ (fun j => l (B j)) (fun _ => 1) fun j _ => hl (B j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  rw [add_comm]
  exact h

private theorem log_eq_lem_100 {n q m a N₀ R : ℕ} (hq : 0 < q) :
    Real.log ((((2 * n + 1) ^ (2 * n) * q ^ m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) =
      (q * a * R : ℕ) * Real.log ((2 * n + 1) ^ (2 * n) * q ^ m) + (q * N₀ * R : ℕ) * Real.log (2 * q) := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h₁ : ((2 * n + 1 : ℝ) ^ (2 * n) * (q : ℝ) ^ m) ≠ 0 := by positivity
  have h₂ : (2 * q : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Real.log_mul (pow_ne_zero _ h₁) (pow_ne_zero _ h₂), Real.log_pow, Real.log_pow]
  push_cast
  ring

private theorem polynomial_rings_le_lem_510 {q a k N₀ m R h zmodZmodDef_122 cH d C₁ C₂ : ℝ} (hD : 0 < N₀ + a * m) (hR : 0 < R)
    (hyp : (q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h ≤
      q * a * R * cH + (N₀ + a * m) * R * zmodZmodDef_122 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂)) :
    ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h ≤
      zmodZmodDef_122 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂) := by
  have h_le_hyp_866 : 0 < (N₀ + a * m) * R := mul_pos hD hR
  have e : ((q + 1) + q * (a * k - 2 * N₀) / (N₀ + a * m)) * h -
      (zmodZmodDef_122 + q * a / (N₀ + a * m) * (cH + d * C₁) + q * N₀ / (N₀ + a * m) * (d * C₂)) =
      ((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * zmodZmodDef_122 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R) := by
    field_simp
    ring
  have : (((q * a * R * k + (N₀ + a * m) * R * (q + 1)) * h -
        (q * a * R * cH + (N₀ + a * m) * R * zmodZmodDef_122 + 2 * q * N₀ * R * h + d * (q * a * R * C₁ + q * N₀ * R * C₂))) /
        ((N₀ + a * m) * R)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h_le_hyp_866.le
  linarith

theorem polynomial_rings_ne_zero_lem_208 : IsAbelianHeightsEqPred880 := by
  intro h_step_hyp_44320 h_step_hyp_46282 h_step_hyp_8068 h_eq_hyp_8652 h_step_hyp_38192 h_step_hyp_6928 h_step_hyp_26900 h_step_hyp_6654 F ι τ _ _ _ n Λ ρ s z q y hq hcard hm hW hΛ h_step_hyp_30446
    h_step_hyp_43010 h_step_hyp_26658
  have hz : z ≠ 0 := by simpa using h_step_hyp_26658.ne_zero 0
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hz
  obtain ⟨N₀, hN₀⟩ := h_step_hyp_44320 F q s.m (Fin s.N) (sumDef_378 s z y b₀) (h_step_hyp_46282 F τ Λ s z q y b₀)
    (h_step_hyp_8068 F ι τ Λ ρ s z q y b₀ h_step_hyp_30446 h_step_hyp_43010 h_step_hyp_26658 hb₀)
  refine ⟨N₀, fun a ha => ?_⟩
  obtain ⟨hl, h_step_hyp_11566⟩ := h_eq_hyp_8652 F τ q z y
  have h_mem_hyp_2074 := h_step_hyp_38192 F q (Fin s.N) (τ × τ) (sumDef_378 s z y b₀) (primeDef_102 z y) s.m N₀ s.pos
    (h_step_hyp_46282 F τ Λ s z q y b₀) hl (h_step_hyp_11566 h_step_hyp_26658) hN₀ a
  obtain ⟨IsCoreArithmeticExistsPred526, prop_fld_1984⟩ := h_step_hyp_6928 F q (N₀ + a * s.m) ((Fin a → Fin s.N) × (Fin N₀ → τ × τ))
    (fun AB => mvpolyPolyMvpolyDef_72 (sumDef_378 s z y b₀) (primeDef_102 z y) AB.1 AB.2)
    (fun AB => polynomial_rings_prop_of_mvpoly_poly_lem_960 (h_step_hyp_46282 F τ Λ s z q y b₀) hl AB.1 AB.2) h_mem_hyp_2074
  have hloc := fun v => h_step_hyp_26900 F ι τ v n Λ ρ s z q y b₀ a N₀ IsCoreArithmeticExistsPred526 hq hcard hm hW hΛ h_step_hyp_30446 h_step_hyp_43010 h_step_hyp_26658 hb₀
  set R := Fintype.card (PolynomialRingsNs1082 q (N₀ + a * s.m))
  have hL : (1 : ℝ) ≤ ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have key := h_step_hyp_6654 F _ q (q * a * R * s.k + (N₀ + a * s.m) * R * (q + 1)) (q * a * R * (s.W + s.k)) (q * a * R)
    ((N₀ + a * s.m) * R) (2 * q * N₀ * R) τ (Σ i, (s.σ i).support)
    ((Fin (q + 1) → τ) × (Fin (q + 1) → τ)) τ _ (z b₀) z (fun p => (s.σ p.1).coeff p.2)
    (fun p => abelianHeightsDef_496 Λ z (Fin.cons z y) p.1 p.2) z hL prop_fld_1984 hb₀ hz (fun v _ => (hloc v).1)
    (fun v core_arithmetic_eq_lem_15176 => (hloc v).2 (AdmissibleAbsValues.isNonarchimedean v core_arithmetic_eq_lem_15176))
  rw [log_eq_lem_100 hq] at key
  change _ ≤ _ * coeffHeight s.σ + _ * logHeightDef_8 Λ z y + _ + _ at key
  have hR : (0 : ℝ) < R := Nat.cast_pos.mpr (mvpoly_poly_card_lt_lem_2 hq _)
  have hD : (0 : ℝ) < N₀ + a * s.m := by
    have : (0 : ℝ) < a * s.m := mul_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr s.pos)
    positivity
  push_cast at key
  exact polynomial_rings_le_lem_510 hD hR (by linarith)

end Arithmetic2.AbelianHeightsStateNs.MatrixLinearNs320
