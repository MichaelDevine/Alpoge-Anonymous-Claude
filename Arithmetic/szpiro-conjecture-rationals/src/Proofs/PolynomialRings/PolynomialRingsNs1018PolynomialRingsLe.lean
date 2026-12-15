import Proofs.PolynomialRings.PolynomialRingsNs1018LogEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018
open PlacedTensorLiouville MvPolynomial PolynomialRingsNs798
open Arithmetic2.E Arithmetic2.E.WittSubspaceNs908

variable [PolynomialRingsNs10]

theorem polynomial_rings_le_lem_770 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (matrix_eq_zero_lem_168 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

theorem polynomial_rings_le_lem_1736 : IsMvpolyPolyCardLePred24 := by
  intro h_step_hyp_55094 ι κ φ _ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 combinatoricsGraphDef_290 h_step_hyp_54720 Q J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ hw h_dvd_hyp_212 h_step_hyp_28484 hρ h_step_hyp_18680 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_hyp_9078, matrix_linear_eq_lem_6442, h_le_hyp_2690, hL⟩ := IsValIffPred12 h_step_hyp_54720 hk
  have h_lt_hyp_346 : (0:ℝ) < PolynomialRingsNs10.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (PolynomialRingsNs10.sz k : ℝ) ≤ J := by exact_mod_cast matrix_eq_zero_lem_168
  have h_ne_zero_hyp_604 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_le_hyp_8764 : (PolynomialRingsNs10.sz k : ℝ) ≤ J := by nlinarith
  have h_lt_hyp_600 : (0:ℝ) < J := by linarith
  have h_lt_hyp_1466 : (0:ℝ) ≤ J := h_lt_hyp_600.le
  have he1 : 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ polynomialRingsDef_244 k / k := by
    have : 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ 2 / (PolynomialRingsNs10.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_le_hyp_4880 : ((Q:ℝ) + 1) * (PolynomialRingsNs10.sz k : ℝ) ≤ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) := by nlinarith
  have h_lt_hyp_742 : 0 < (Q + 1) * PolynomialRingsNs10.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := PolynomialRingsNs10.matrix_linear_mem_of_mvpoly_poly_lem_134 k; omega)
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_le_hyp_4090 : ∀ m, 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ (absDef_454 x m : ℝ) := fun m => by linarith [(hA2 m).1, h_le_hyp_8702 m]
  have htT : ∀ l, 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ (absDef_50 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (PolynomialRingsNs10.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_lt_hyp_346]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_le_hyp_4090 m
    · exact h1
    · exact h1
    · exact h_le_hyp_4090 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (matrixLinearDef_164 ι n s k + 1)) m, ((gp m : ℕ)) ≤ matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have log_height_finrank_log_le_lem_8 : ∀ l, (Q:ℝ) * (artinGaloisDef (y l) - e l * Real.log q) ≤ J := fun l =>
    polynomial_rings_le_lem_770 h_ne_zero_hyp_604 hQQ' h_lt_hyp_1466 (h_step_hyp_28484 l).2
  have h_step_hyp_21172 : ∀ l : CombinatoricsGraphNs618 ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((absDef_50 (κ := κ) x l : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_lt_hyp_1466
  have hs0 : ∀ a : ℤ, (Q:ℝ) * artinGaloisDef a ≤ J → (Q:ℝ) * (artinGaloisDef a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have matrix_linear_eq_lem_8968 : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (h_step_hyp_28484 (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 h_lt_hyp_1466
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((IsAbsPropPred30 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((absDef_50 (κ := κ) x l : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J ∧
      (Q : ℝ) * (artinGaloisDef (IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl v l) -
        ((IsAbsPropPred30 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨polynomial_rings_le_lem_12 h_lt_hyp_1466 (h_step_hyp_28484 m).1 (hA2 m).1 he1, log_height_finrank_log_le_lem_8 m⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · refine ⟨polynomial_rings_le_lem_2 NNReal.coe_one h_lt_hyp_1466 (matrix_linear_eq_lem_8968 j f) h_step_hyp_9078, ?_⟩
      have h := log_height_finrank_log_le_lem_8 (pl j f)
      rw [h_step_hyp_18680 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : IsAbsPropPred30 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ⟨polynomial_rings_le_lem_12 h_lt_hyp_1466 (h_step_hyp_28484 m).1 (hA2 m).1 he1, log_height_finrank_log_le_lem_8 m⟩
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : IsAbsPropPred30 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (idealDef_4 h_ne_zero_hyp_604 (log_le_lem_918 k (hgp gp m)) hL h_le_hyp_2690 h_lt_hyp_346 hJ')⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (polynomial_rings_le_lem_6 h_ne_zero_hyp_604 (h_step_hyp_55094 ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        h_lt_hyp_742 (hgp gp) (hρ c)) h_le_hyp_4880 h_step_hyp_9078 hL h_le_hyp_2690 hJ')⟩
    · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [core_arithmetic_eq_lem_15176]
      exact ⟨h_step_hyp_21172 _, hs0 _ (idealDef_4 h_ne_zero_hyp_604 (log_le_lem_918 k (hgp gp _)) hL h_le_hyp_2690 h_lt_hyp_346 hJ')⟩
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [core_arithmetic_eq_lem_15176]; exact ⟨h_step_hyp_21172 _, hs0 _ (idealDef_4 h_ne_zero_hyp_604 (log_le_lem_918 k (hgp gp m)) hL h_le_hyp_2690 h_lt_hyp_346 hJ')⟩
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [core_arithmetic_eq_lem_15176]; exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (coreArithmeticDef_32 h_lt_hyp_1466)⟩
  · intro v core_arithmetic_eq_lem_15176
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (core_arithmetic_eq_lem_15176 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change polynomialRingsDef_1220 κ x i l = absDef_50 (κ := κ) x l ∨
      (polynomialRingsDef_1220 κ x i l = 0 ∧ IsAbsMvpolyPolyLePred2 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold polynomialRingsDef_1220
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [IsAbsLePred118, h])
        exact if_neg hji
      · exact absurd (by simp [IsAbsLePred118]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, h_mem_hyp_3364, h_ideal_hyp_148⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * artinGaloisDef (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J
      exact ⟨hw0, fun hq => h_dvd_hyp_212 (hq.trans h_mem_hyp_3364), polynomial_rings_le_lem_128 NNReal.coe_one h_lt_hyp_1466 h_ideal_hyp_148 h_step_hyp_9078⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
