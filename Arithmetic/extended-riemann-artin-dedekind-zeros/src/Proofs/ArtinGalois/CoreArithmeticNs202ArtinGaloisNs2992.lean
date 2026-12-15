module

public import Proofs.ArtinGalois.CoreArithmeticNs202ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs202Abs406
public import Proofs.ConvexMeasure.CoreArithmeticNs202ExpEq48

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs202

open AnalyticZeroFree AnalyticZeroFree.Field.Quantitative

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

structure ArtinGaloisNs2992 (F : Type) where
  MatrixLinearNs650 : ℕ → ℕ
  MatrixLinearNs2072 : ℕ → ℕ
  Q : ℕ → ℕ
  g : ∀ n, Fin (MatrixLinearNs650 n) → ℤ → ℕ
  g' : ∀ n, Fin (MatrixLinearNs2072 n) → Bool → ℤ → ℕ
  y : ∀ n, Fin (MatrixLinearNs650 n) × Fin (Q n) → F
  inj_fld_2 : ∀ n, Function.Injective (y n)

def matrixLinearDef_60 (h_step_hyp_10282 : ℕ) (f : ℤ → ℕ) : ℕ → ℕ := fun j => f ((h_step_hyp_10282 : ℤ) - 1 - j)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def ArtinGaloisNs2992.ρ (D : ArtinGaloisNs2992 F) (n : ℕ) (u : F) : Option (Fin (D.MatrixLinearNs650 n)) :=
  if h : ∃ p, D.y n p = u then some (Classical.choose h).1 else none

abbrev ArtinGaloisStruct242 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) : Type :=
  Σ k : ι, F × Fin (D.Q (num k)) × (Fin (D.MatrixLinearNs650 (num k)) ⊕ Fin (D.MatrixLinearNs2072 (num k)))

abbrev AbsStruct66 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) : Type :=
  (F × F) ⊕ (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.MatrixLinearNs2072 (num k)))

def absAbsDef_2 (D : ArtinGaloisNs2992 F) (e : ι → F) (num : ι → ℕ) : ArtinGaloisStruct242 D num → AbsStruct66 D num
  | ⟨k, a, r, .inl t⟩ => .inl (a, D.y (num k) (t, r) - a * e k)
  | ⟨k, a, r, .inr t⟩ => .inr ⟨k, a, r, t⟩

open Classical in
noncomputable def absDef_286 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (h_step_hyp_10282 : ℕ) :
    ArtinGaloisStruct242 D num → (L ≃ₐ[ℚ] L) → ℕ → ℕ
  | ⟨k, _, _, .inl t⟩ => fun τ => if τ = convexMeasureDef_462 k then matrixLinearDef_60 h_step_hyp_10282 (D.g (num k) t) else fun _ => 0
  | ⟨k, _, _, .inr t⟩ => fun τ => matrixLinearDef_60 h_step_hyp_10282 (D.g' (num k) t (decide (τ = convexMeasureDef_462 k)))

def injDef_18 (D : ArtinGaloisNs2992 F) (h_step_hyp_10282 : ℕ) (n : ℕ) (t : Fin (D.MatrixLinearNs650 n)) (j : ℕ) : ℝ :=
  (matrixLinearDef_60 h_step_hyp_10282 (D.g n t) j : ℝ)

theorem artin_galois_eq_of_inj_lem_46 (D : ArtinGaloisNs2992 F) (e : ι → F) (he : Function.Injective e) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (h_step_hyp_10282 : ℕ) (η : ℝ) (a b : F) :
    artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inl (a, b)) =
      sumDef_280 e (absDef_236 η (fun n => Fin (D.MatrixLinearNs650 n)) (injDef_18 D h_step_hyp_10282) D.ρ convexMeasureDef_462 num start) (a, b) := by
  classical
  funext τ u
  simp only [artinGaloisDef_1608, sumDef_280, absDef_236, Finset.sum_apply]
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hex : ∃ p, D.y (num k) p = a * e k + b
  · obtain ⟨p₀, hp₀⟩ := hex
    have hρ : D.ρ (num k) (a * e k + b) = some p₀.1 := by
      unfold ArtinGaloisNs2992.ρ
      rw [dif_pos ⟨p₀, hp₀⟩]
      have hc := Classical.choose_spec (⟨p₀, hp₀⟩ : ∃ p, D.y (num k) p = a * e k + b)
      rw [D.inj_fld_2 (num k) (hc.trans hp₀.symm)]
    rw [Finset.sum_eq_single (a, p₀.2, .inl p₀.1)]
    · have h_eq_hyp_4536 : absAbsDef_2 D e num ⟨k, a, p₀.2, .inl p₀.1⟩ = .inl (a, b) := by
        simp [absAbsDef_2, hp₀]
      rw [if_pos h_eq_hyp_4536, hρ]
      by_cases hτ : τ = convexMeasureDef_462 k
      · subst hτ
        simp [absDef_286, absDef_406]
        try rfl
      · have hτ' : ¬convexMeasureDef_462 k = τ := fun h => hτ h.symm
        simp [absDef_286, hτ, hτ', coreArithmeticDef_2130]
    · rintro ⟨a', r, x⟩ _ coeff_ne_zero_of_val_lem
      split_ifs with hb
      · exfalso
        apply coeff_ne_zero_of_val_lem
        rcases x with t | t
        · simp only [absAbsDef_2, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          have hy : D.y (num k) (t, r) = D.y (num k) p₀ := by
            rw [hp₀]; linear_combination hb2
          have := D.inj_fld_2 _ hy
          subst this
          rfl
        · simp [absAbsDef_2] at hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hρ : D.ρ (num k) (a * e k + b) = none := by
      unfold ArtinGaloisNs2992.ρ
      rw [dif_neg hex]
    rw [hρ, Finset.sum_eq_zero]
    · simp [absDef_406, coreArithmeticDef_2130]
    · rintro ⟨a', r, x⟩ _
      split_ifs with hb
      · exfalso
        rcases x with t | t
        · simp only [absAbsDef_2, Sum.inl.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, hb2⟩ := hb
          exact hex ⟨(t, r), by linear_combination hb2⟩
        · simp [absAbsDef_2] at hb
      · rfl

open Classical in
theorem artin_galois_eq_lem_2436 (D : ArtinGaloisNs2992 F) (e : ι → F) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    (h_step_hyp_10282 : ℕ) (η : ℝ) (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.MatrixLinearNs2072 (num k))) :
    artinGaloisDef_1608 L η (absAbsDef_2 D e num) (fun n => start n.1) (absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282) (.inr ⟨k, a, r, t⟩) =
      fun τ u => coreArithmeticDef_2130 η (fun j => (matrixLinearDef_60 h_step_hyp_10282 (D.g' (num k) t (decide (τ = convexMeasureDef_462 k))) j : ℝ))
        (start k) u := by
  funext τ u
  simp only [artinGaloisDef_1608]
  rw [Finset.sum_eq_single_of_mem (⟨k, a, r, .inr t⟩ : ArtinGaloisStruct242 D num)]
  · rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try rfl
  · intro n hn coeff_ne_zero_of_val_lem
    exfalso
    apply coeff_ne_zero_of_val_lem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
    have hn' := hn
    obtain ⟨k', a', r', x⟩ := n
    rcases x with t' | t'
    · simp [absAbsDef_2] at hn'
    · simp only [absAbsDef_2, Sum.inr.injEq] at hn'
      cases hn'
      rfl

theorem card_sum_eq_lem_54 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) :
    Fintype.card (ArtinGaloisStruct242 D num) =
      ∑ k, Fintype.card F * (D.Q (num k) * (D.MatrixLinearNs650 (num k) + D.MatrixLinearNs2072 (num k))) := by
  simp [ArtinGaloisStruct242, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum]

theorem card_sum_eq_lem_20 (D : ArtinGaloisNs2992 F) (num : ι → ℕ) :
    Fintype.card (AbsStruct66 D num) =
      Fintype.card F ^ 2 + ∑ k, Fintype.card F * (D.Q (num k) * D.MatrixLinearNs2072 (num k)) := by
  simp [AbsStruct66, Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, sq]

theorem card_le_lem_1034 (D : ArtinGaloisNs2992 F) (e : ι → F) (num : ι → ℕ) (b : AbsStruct66 D num) :
    (Finset.univ.filter fun n : ArtinGaloisStruct242 D num => absAbsDef_2 D e num n = b).card ≤ Fintype.card ι := by
  calc _ ≤ (Finset.univ : Finset ι).card := by
        have key : ∀ n n' : ArtinGaloisStruct242 D num, absAbsDef_2 D e num n = absAbsDef_2 D e num n' → n.1 = n'.1 → n = n' := by
          intro n n' hb hk
          obtain ⟨k, a, r, x⟩ := n
          obtain ⟨k', a', r', x'⟩ := n'
          simp only at hk
          subst hk
          rcases x with t | t <;> rcases x' with t' | t'
          · simp only [absAbsDef_2, Sum.inl.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, hb2⟩ := hb
            have := D.inj_fld_2 _ (sub_left_injective hb2)
            simp only [Prod.mk.injEq] at this
            obtain ⟨rfl, rfl⟩ := this
            rfl
          · simp [absAbsDef_2] at hb
          · simp [absAbsDef_2] at hb
          · simp only [absAbsDef_2, Sum.inr.injEq] at hb
            cases hb
            rfl
        refine Finset.card_le_card_of_injOn (fun n => n.1) (fun _ _ => Finset.mem_univ _) ?_
        intro n hn n' hn' hk
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hn hn'
        exact key n n' (hn.trans hn'.symm) hk
    _ = Fintype.card ι := Finset.card_univ

theorem artin_galois_ne_lem_120 (D : ArtinGaloisNs2992 F) (e : ι → F) (num : ι → ℕ) (convexMeasureDef_462 : ι → (L ≃ₐ[ℚ] L)) (h_step_hyp_10282 : ℕ)
    (n n' : ArtinGaloisStruct242 D num) (coeff_ne_zero_of_val_lem : n ≠ n') (hb : absAbsDef_2 D e num n = absAbsDef_2 D e num n') (τ : L ≃ₐ[ℚ] L)
    (h1 : ∃ j, absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n τ j ≠ 0) (h2 : ∃ j, absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 n' τ j ≠ 0) :
    n.1 ≠ n'.1 ∧ convexMeasureDef_462 n.1 = τ ∧ convexMeasureDef_462 n'.1 = τ := by
  have hl : ∀ (k : ι) (a : F) (r : Fin (D.Q (num k))) (t : Fin (D.MatrixLinearNs650 (num k))),
      (∃ j, absDef_286 L D num convexMeasureDef_462 h_step_hyp_10282 ⟨k, a, r, .inl t⟩ τ j ≠ 0) → convexMeasureDef_462 k = τ := by
    rintro k a r t ⟨j, hj⟩
    by_contra coeff_ne_zero_of_val_lem
    have : τ ≠ convexMeasureDef_462 k := fun h => coeff_ne_zero_of_val_lem h.symm
    simp [absDef_286, this] at hj
  obtain ⟨k, a, r, x⟩ := n
  obtain ⟨k', a', r', x'⟩ := n'
  rcases x with t | t <;> rcases x' with t' | t'
  · refine ⟨?_, hl k a r t h1, hl k' a' r' t' h2⟩
    intro hk
    simp only at hk
    subst hk
    apply coeff_ne_zero_of_val_lem
    simp only [absAbsDef_2, Sum.inl.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, hb2⟩ := hb
    have := D.inj_fld_2 _ (sub_left_injective hb2)
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · simp [absAbsDef_2] at hb
  · simp [absAbsDef_2] at hb
  · simp only [absAbsDef_2, Sum.inr.injEq] at hb
    cases hb
    exact absurd rfl coeff_ne_zero_of_val_lem

end ArtinDedekindLSeries.CoreArithmeticNs202
