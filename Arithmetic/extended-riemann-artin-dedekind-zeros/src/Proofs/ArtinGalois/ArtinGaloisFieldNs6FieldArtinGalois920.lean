module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisNs2992

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisFieldNs6

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative Real

section ArtinGaloisNs1996

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def artinGaloisDef_920 (f : G → ℝ → ℝ) (h_lt_hyp_930 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = h_lt_hyp_930 then f h_lt_hyp_930 u else 0

theorem artin_galois_eq_lem_7148 {f : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) (h_lt_hyp_930 : G) : ArtinGaloisNs2378 (artinGaloisDef_920 f h_lt_hyp_930) := by
  intro τ
  by_cases h : τ = h_lt_hyp_930
  · have e : artinGaloisDef_920 f h_lt_hyp_930 τ = f h_lt_hyp_930 := by funext u; simp [artinGaloisDef_920, h]
    rw [e]; exact hf h_lt_hyp_930
  · have e : artinGaloisDef_920 f h_lt_hyp_930 τ = fun _ => 0 := by funext u; simp [artinGaloisDef_920, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem card_abs_le_lem_72 {f : G → ℝ → ℝ} (hf : ArtinGaloisNs2378 f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |sumIntegralDef_10 T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |mass_2 T f| ≤ Fintype.card G * (n * w) := by
  have core_arithmetic_le_lem_1142 : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ h_lt_hyp_930 : G, |∫ u in (0 : ℝ)..T, f h_lt_hyp_930 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f h_lt_hyp_930 u| ≤ n * w := by
    intro h_lt_hyp_930
    obtain ⟨h1, h2⟩ := abs_le_lem_1576 (T := T) (artin_galois_eq_lem_7148 hf h_lt_hyp_930) hw
      (fun τ u => by
        by_cases h : τ = h_lt_hyp_930
        · rw [show artinGaloisDef_920 f h_lt_hyp_930 τ u = f h_lt_hyp_930 u by simp [artinGaloisDef_920, h]]; exact hn h_lt_hyp_930 u
        · rw [show artinGaloisDef_920 f h_lt_hyp_930 τ u = 0 by simp [artinGaloisDef_920, h], abs_zero]; exact core_arithmetic_le_lem_1142)
      h_lt_hyp_930 (fun τ h u => by simp [artinGaloisDef_920, h])
      (fun u hu => hs h_lt_hyp_930 u (by simpa [artinGaloisDef_920] using hu))
    have e1 : sumIntegralDef_10 T (artinGaloisDef_920 f h_lt_hyp_930) = ∫ u in (0 : ℝ)..T, f h_lt_hyp_930 u * rexp (-u) := by
      rw [sumIntegralDef_10, Finset.sum_eq_single h_lt_hyp_930 (fun τ _ h => by simp [artinGaloisDef_920, h]) (by simp)]
      simp [artinGaloisDef_920]
    have e2 : mass_2 T (artinGaloisDef_920 f h_lt_hyp_930) = ∫ u in (0 : ℝ)..T, f h_lt_hyp_930 u := by
      rw [mass_2, Finset.sum_eq_single h_lt_hyp_930 (fun τ _ h => by simp [artinGaloisDef_920, h]) (by simp)]
      simp [artinGaloisDef_920]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |sumIntegralDef_10 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_step_hyp_22570 : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |mass_2 T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h_step_hyp_22570 : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem card_sum_eq_lem_30 (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, ArtinGaloisNs2378 (X i u)) :
    ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (sumDef_280 e X matrixLinearDef_184) =
      (Fintype.card F : ℝ) ^ 2 * sumIntegralDef_10 T (∑ i, cardSumDef (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)) =
      Fintype.card F * ∑ u, sumIntegralDef_10 T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, sumIntegralDef_10 T (X i (a * e i + b)) = ∑ u, sumIntegralDef_10 T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => sumIntegralDef_10 T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, ArtinGaloisNs2378 (cardSumDef (X i)) := fun i =>
    ArtinGaloisNs2378.smul _ (sum_mem_lem_1078 _ _ fun u _ => hX i u)
  have rhs : sumIntegralDef_10 T (∑ i, cardSumDef (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, sumIntegralDef_10 T (X i u) := by
    rw [sum_mem_of_measurable_abs_lem T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cardSumDef, convex_measure_eq_lem_3338, sum_mem_of_measurable_abs_lem T _ _ fun u _ => hX i u]
  calc ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (sumDef_280 e X matrixLinearDef_184)
      = ∑ matrixLinearDef_184 : F × F, ∑ i, sumIntegralDef_10 T (X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)) :=
        Finset.sum_congr rfl fun matrixLinearDef_184 _ => sum_mem_of_measurable_abs_lem T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ matrixLinearDef_184 : F × F, sumIntegralDef_10 T (X i (matrixLinearDef_184.1 * e i + matrixLinearDef_184.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, sumIntegralDef_10 T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem card_sum_eq_lem_6 (Φ : F × F → ℝ) :
    ∑ matrixLinearDef_184, Φ matrixLinearDef_184 = (Fintype.card F : ℝ) ^ 2 * IsInjCardSumEqPred Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [IsInjCardSumEqPred, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end ArtinGaloisNs1996

section Heights

theorem artin_galois_eq_zero_lem_944 {h_step_hyp_10282 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (matrixLinearDef_60 h_step_hyp_10282 f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((h_step_hyp_10282 : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [matrixLinearDef_60, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ h_step_hyp_10282 := by exact_mod_cast (by omega : j + 1 ≤ h_step_hyp_10282)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem measurable_abs_ne_zero_lem {h_step_hyp_10282 m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 f j : ℝ)) s) ∧
      (∀ u, |coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 f j : ℝ)) s u) ∧
      ∀ u, coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurable_abs_sum_le_lem _ _ _, fun u => abs_sum_le_lem_120 (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => convex_measure_le_lem_3610 hη (fun j hj => artin_galois_eq_zero_lem_944 hη hβ hf j hj) hu⟩
  · show |(matrixLinearDef_60 h_step_hyp_10282 f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((h_step_hyp_10282 : ℤ) - 1 - j)
  · unfold coreArithmeticDef_2130
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem log_exp_integral_eq_lem {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s h_step_hyp_10282 m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + h_step_hyp_10282 ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < h_step_hyp_10282) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - h_step_hyp_10282 : ℤ) : ℝ) * η) * AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 d) η m 0 h_step_hyp_10282 =
      x * ∫ u in (0 : ℝ)..Real.log x, coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := log_exp_integral_eq_lem_2 hx hη hK (s := s) (m := m) (ψ := matrixLinearDef_60 h_step_hyp_10282 d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((h_step_hyp_10282 : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : IsArtinGaloisLePred98 K s (matrixLinearDef_60 h_step_hyp_10282 d) = fun i => d (i - ((K : ℤ) - s - h_step_hyp_10282)) :=
    convex_measure_eq_lem_2908 K s h_step_hyp_10282 d hd hs
  rw [h2]
  show _ = AbelianHeightsNs136.wt (fun j k => AbelianHeightsNs136.IsCoreArithmeticLtPred22 d j (k - ((K : ℤ) - s - h_step_hyp_10282))) η m 0 K
  rw [convex_measure_eq_lem_322 (fun j k => AbelianHeightsNs136.IsCoreArithmeticLtPred22 d j (k - ((K : ℤ) - s - h_step_hyp_10282))) η m
    (k₀' := 0 + ((K : ℤ) - s - h_step_hyp_10282)) (k₁' := (h_step_hyp_10282 : ℤ) + ((K : ℤ) - s - h_step_hyp_10282)) (fun j k hjk => ?_),
    abs_sum_le_lem_122]
  have core_arithmetic_exists_lem_828 : d (k - ((K : ℤ) - s - h_step_hyp_10282)) ≠ 0 := by
    intro h0
    apply hjk
    simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]
  obtain ⟨h3, h4⟩ := hd _ core_arithmetic_exists_lem_828
  constructor <;> constructor <;> omega

end Heights

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem artin_galois_ne_zero_lem_30 (D : ArtinGaloisNs2992 F) {h_step_hyp_10282 : ℕ}
    (h_le_hyp_272 : ∀ n t k, D.g n t k ≤ n) (h_le_hyp_42 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.MatrixLinearNs650 n) ⊕ Fin (D.MatrixLinearNs2072 n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, IsAbsPropPred20 L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282 := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : IsAbsPropPred20 L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [IsAbsPropPred20, h]
      rw [e]; exact ⟨h_le_hyp_272 n t, hg n t⟩
    · have e : IsAbsPropPred20 L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [IsAbsPropPred20, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨h_le_hyp_42 n t _, hg' n t _⟩

open Classical in
theorem artin_galois_eq_lem_1298 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (h_step_hyp_10282 : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, ν⟩ τ' =
      matrixLinearDef_60 h_step_hyp_10282 (IsAbsPropPred20 L (D.g (num k)) (D.g' (num k)) (convexMeasureDef_462 k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = convexMeasureDef_462 k
    · simp [absDef_286, IsAbsPropPred20, matrixLinearDef_60, h]
    · simp [absDef_286, IsAbsPropPred20, matrixLinearDef_60, h]
  · rfl

theorem measurable_abs_eq_lem_10 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_step_hyp_10282 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀)
    (h_le_hyp_272 : ∀ n t k, D.g n t k ≤ n) (h_le_hyp_42 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (n : ArtinGaloisStruct242 D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := artin_galois_ne_zero_lem_30 L D h_le_hyp_272 h_le_hyp_42 hg hg' (num k) (convexMeasureDef_462 k) ν τ
  rw [artin_galois_eq_lem_1298]
  exact measurable_abs_ne_zero_lem hη hβ hsupp hle (start k)

theorem artin_galois_eq_lem_4272 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {h_step_hyp_10282 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀)
    (h_le_hyp_272 : ∀ n t k, D.g n t k ≤ n) (h_le_hyp_42 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (n : ArtinGaloisStruct242 D num) :
    ArtinGaloisNs2378 (fun τ u => coreArithmeticDef_2130 η (fun j => (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := measurable_abs_eq_lem_10 L D num convexMeasureDef_462 start hη hβ h_le_hyp_272 h_le_hyp_42 hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem sum_eq_lem_1896 {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (core_arithmetic_eq_lem_17920 : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, ArtinGaloisNs2378 (fun τ u => coreArithmeticDef_2130 η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, sumIntegralDef_10 T (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b) =
      ∑ n, sumIntegralDef_10 T (fun τ u => coreArithmeticDef_2130 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, sumIntegralDef_10 T (artinGaloisDef_1608 L η core_arithmetic_eq_lem_17920 start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => core_arithmetic_eq_lem_17920 n = b),
          sumIntegralDef_10 T (fun τ u => coreArithmeticDef_2130 η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← sum_mem_of_measurable_abs_lem T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [artinGaloisDef_1608, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem abs_le_lem_214 (D : ArtinGaloisNs2992 F) (e : ι → F) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {h_step_hyp_10282 : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀)
    (h_le_hyp_42 : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k))) :
    (0 ≤ T → 0 ≤ sumIntegralDef_10 T
        (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x))) ∧
      |sumIntegralDef_10 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |mass_2 T (artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [artin_galois_eq_lem_2436]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => measurable_abs_ne_zero_lem hη hβ (hg' (num k) t (decide (τ = convexMeasureDef_462 k)))
    (h_le_hyp_42 (num k) t (decide (τ = convexMeasureDef_462 k))) (start k)
  have hf : ArtinGaloisNs2378 (fun τ u => coreArithmeticDef_2130 η
      (fun j => (matrixLinearDef_60 h_step_hyp_10282 (D.g' (num k) t (decide (τ = convexMeasureDef_462 k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := card_abs_le_lem_72 (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem artin_galois_le_lem_3042 (D : ArtinGaloisNs2992 F) {h_step_hyp_10282 : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (h_step_hyp_10282 : ℝ) * η ≤ β₀) (h_le_hyp_272 : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_step_hyp_10282) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, ArtinGaloisNs2378 (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start i u)) ∧
      (∀ u τ v, 0 ≤ absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start i u τ v) ∧
      ∑ u, sumIntegralDef_10 T (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start i u) *
          mass_2 T (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start i u) ≤
        (D.MatrixLinearNs650 (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start i with h_step_hyp_53260
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have h_step_hyp_51478 : ∀ o : Option (Fin (D.MatrixLinearNs650 (num i))), (∀ j, |absDef_406 (injDef_18 D h_step_hyp_10282 (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ absDef_406 (injDef_18 D h_step_hyp_10282 (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → absDef_406 (injDef_18 D h_step_hyp_10282 (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [absDef_406], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => artin_galois_eq_zero_lem_944 hη hβ (hg _ t) j hj⟩
      show |(matrixLinearDef_60 h_step_hyp_10282 (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_le_hyp_272 (num i) t ((h_step_hyp_10282 : ℤ) - 1 - j)
  have hX : ∀ u, ArtinGaloisNs2378 (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [h_step_hyp_53260]; unfold absDef_236
      split_ifs
      · exact measurable_abs_sum_le_lem _ _ _
      · exact measurable_const
    · rw [h_step_hyp_53260]; unfold absDef_236
      split_ifs
      · exact abs_sum_le_lem_120 (Nat.cast_nonneg _) (h_step_hyp_51478 _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [h_step_hyp_53260]; unfold absDef_236
    split_ifs
    · unfold coreArithmeticDef_2130
      split_ifs
      · exact (h_step_hyp_51478 _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by positivity
  have hP : ∀ u, sumIntegralDef_10 T (X u) * mass_2 T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := abs_le_lem_1576 (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [h_step_hyp_53260]; unfold absDef_236
          split_ifs
          · exact abs_sum_le_lem_120 (Nat.cast_nonneg _) (h_step_hyp_51478 _).1 _ _
          · simp)
        (convexMeasureDef_462 i) (fun τ hτ v => by rw [h_step_hyp_53260]; simp [absDef_236, Ne.symm hτ])
        (fun v core_arithmetic_eq_lem_15176 => by
          rw [h_step_hyp_53260] at core_arithmetic_eq_lem_15176; unfold absDef_236 at core_arithmetic_eq_lem_15176
          split_ifs at core_arithmetic_eq_lem_15176
          · exact convex_measure_le_lem_3610 hη (h_step_hyp_51478 _).2.2 core_arithmetic_eq_lem_15176
          · exact absurd rfl core_arithmetic_eq_lem_15176)
      calc sumIntegralDef_10 T (X u) * mass_2 T (X u) ≤ |sumIntegralDef_10 T (X u) * mass_2 T (X u)| := le_abs_self _
        _ = |sumIntegralDef_10 T (X u)| * |mass_2 T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [h_step_hyp_53260]
        simp [absDef_236, ArtinGaloisNs2992.ρ, hu, absDef_406, coreArithmeticDef_2130]
      simp [h0, sumIntegralDef_10, mass_2]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.MatrixLinearNs650 (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, sumIntegralDef_10 T (X u) * mass_2 T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) polynomial_rings_eq_lem_496

end Field

end ArtinDedekindLSeries.CoreArithmeticNs202.ArtinGaloisFieldNs6
