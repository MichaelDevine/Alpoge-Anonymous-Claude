import Proofs.PolynomialRings.OverWittSubspaceGen
import Proofs.PolynomialRings.PolynomialRingsNs1018LogEqZero

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs32 PolynomialRingsNs798 WittSubspaceNs70
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)
variable [PolynomialRingsNs10]

namespace PolynomialRingsNs690

variable {F : Type} [Field F] [NumberField F]

theorem combinatorics_graph_eq_lem_2140 (a : ℤ) : logHeightFinrankDef_2 (a : 𝓞 F) = artinGaloisDef a := by
  unfold logHeightFinrankDef_2 artinGaloisDef
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h := combinatorics_graph_eq_lem_2140 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, log_eq_zero_lem_44]

theorem log_le_lem_164 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    logHeightFinrankDef_2 (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : logHeightFinrankDef_2 (a : 𝓞 F) = artinGaloisDef (a : ℤ) := by rw [← combinatorics_graph_eq_lem_2140 (F := F), Int.cast_natCast]
  rw [e]; exact log_le_lem_918 k h

theorem polynomial_rings_le_lem_770 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (matrix_eq_zero_lem_168 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end PolynomialRingsNs690

open PolynomialRingsNs690 in
theorem polynomial_rings_le_lem_96 : PolynomialRingsNs690 := by
  intro h_step_hyp_55094 F _ _ ι κ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 h_step_hyp_54720 Q J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ hw h_step_hyp_28484 hρ h_step_hyp_18680 hA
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
  have log_height_finrank_log_le_lem_8 : ∀ l, (Q:ℝ) * (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J := fun l =>
    polynomial_rings_le_lem_770 h_ne_zero_hyp_604 hQQ' h_lt_hyp_1466 (h_step_hyp_28484 l).2
  have h_step_hyp_21172 : ∀ l : CombinatoricsGraphNs618 ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((absDef_50 (κ := κ) x l : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_lt_hyp_1466
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * logHeightFinrankDef_2 a ≤ J → (Q:ℝ) * (logHeightFinrankDef_2 a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_log_norm_hyp_2 : (Q:ℝ) * logHeightFinrankDef_2 (0 : 𝓞 F) ≤ J := by rw [log_height_eq_zero_lem_14, mul_zero]; exact h_lt_hyp_1466
  have log_height_abs_le_lem : ∀ a : ℕ, a ≤ matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s → (Q:ℝ) * logHeightFinrankDef_2 (a : 𝓞 F) ≤ J := fun a ha =>
    idealDef_4 h_ne_zero_hyp_604 (log_le_lem_164 k ha) hL h_le_hyp_2690 h_lt_hyp_346 hJ'
  have matrix_linear_eq_lem_8968 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_step_hyp_28484 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 h_lt_hyp_1466
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((IsAbsLePred42 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((absDef_50 (κ := κ) x l : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J ∧
      (Q : ℝ) * (logHeightFinrankDef_2 (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l) -
        ((IsAbsLePred42 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨polynomial_rings_le_lem_12 h_lt_hyp_1466 (h_step_hyp_28484 m).1 (hA2 m).1 he1, log_height_finrank_log_le_lem_8 m⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨polynomial_rings_le_lem_2 NNReal.coe_one h_lt_hyp_1466 (matrix_linear_eq_lem_8968 j) h_step_hyp_9078, log_height_finrank_log_le_lem_8 (pl j)⟩
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : IsAbsLePred42 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ⟨polynomial_rings_le_lem_12 h_lt_hyp_1466 (h_step_hyp_28484 m).1 (hA2 m).1 he1, log_height_finrank_log_le_lem_8 m⟩
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : IsAbsLePred42 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [core_arithmetic_eq_lem_15176, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (log_height_abs_le_lem _ (hgp gp m))⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (polynomial_rings_le_lem_6 h_ne_zero_hyp_604 (h_step_hyp_55094 F ι k _ (matrix_linear_eq_of_cont_lem_18 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        h_lt_hyp_742 (hgp gp) (hρ c)) h_le_hyp_4880 h_step_hyp_9078 hL h_le_hyp_2690 hJ')⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ (log_height_abs_le_lem _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [core_arithmetic_eq_lem_15176]; exact ⟨h_step_hyp_21172 _, hs0 _ (log_height_abs_le_lem _ (hgp gp m))⟩
      · have core_arithmetic_eq_lem_15176 : IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [core_arithmetic_eq_lem_15176]; exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
    · exact ⟨h_step_hyp_21172 _, hs0 _ h_log_norm_hyp_2⟩
  · intro v core_arithmetic_eq_lem_15176
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (core_arithmetic_eq_lem_15176 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change polynomialRingsDef_1220 κ x i l = absDef_50 (κ := κ) x l ∨
      (polynomialRingsDef_1220 κ x i l = 0 ∧ IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold polynomialRingsDef_1220
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · exact absurd (by simp [IsAbsLePred118]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [IsAbsLePred118, h])
        exact ite_eq_right hji
      · exact absurd (by simp [IsAbsLePred118]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * logNorm (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (PolynomialRingsNs10.sz k : ℝ)) * J
    obtain ⟨-, h_mem_hyp_3364, h_ideal_hyp_148⟩ := hw i i.2
    rw [h_step_hyp_18680 i i.2]
    exact ⟨h_mem_hyp_3364, polynomial_rings_le_lem_128 NNReal.coe_one h_lt_hyp_1466 h_ideal_hyp_148 h_step_hyp_9078⟩

theorem core_arithmetic_eq_lem_8072 : PolynomialRingsStruct136 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
