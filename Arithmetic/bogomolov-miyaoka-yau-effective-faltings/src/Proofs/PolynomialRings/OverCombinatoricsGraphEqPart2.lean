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

def IsMvpolyPolyCardLePred2 : Prop := AbelianHeightsStruct108 → PolynomialRingsNs1564 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → ConvexMeasureConeNs24 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CoreArithmeticNs30 ι Unit s k),
    (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * PolynomialRingsNs10.sz k : ℕ) : ℝ) * (logHeightFinrankDef_2 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, IsMvpolyPolySubmoduleLePred6 k ((Q + 1) * PolynomialRingsNs10.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → IsPolynomialRingsLePred62 x (fun j _ => g j) τ γ →
    idealFinrankLogDef_2 n F ≤ J → (∀ l, idealFinrankLogDef_2 n F ≤ τ l * J ∧ SumStruct134 n (y l)) →
    (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    LogStruct30 (polynomialRingsDef_1060 ι κ Unit n s k x) Q J q M (IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl)
      (IsAbsLePred42 (s := s) (k := k) n e pl)

open PolynomialRingsNs690 in
theorem polynomial_rings_le_lem_1134 : IsMvpolyPolyCardLePred2 := by
  intro flat h_step_hyp_55094 F _ _ ι κ _ _ n s k c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 h_step_hyp_54720 Q J pl w g τ γ M q y e ρ x matrix_eq_zero_lem_168 hτ hw h_step_hyp_28484 hρ h_step_hyp_18680 hA hF hy hint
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
  have h_step_hyp_47216 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, IsAbsMvpolyPolyLePred6 (s := s) (k := k) n y ρ pl v l = c := by
    intro v core_arithmetic_eq_lem_15176 l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (core_arithmetic_eq_lem_15176 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, h_step_hyp_47216⟩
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
  · have main : ∀ m, idealFinrankLogDef_2 n F ≤ (absDef_454 x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 h_lt_hyp_346]) h_lt_hyp_1466)
    have one : idealFinrankLogDef_2 n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : SumStruct134 n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases core_arithmetic_eq_lem_15176 : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := h_step_hyp_47216 v core_arithmetic_eq_lem_15176 l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using core_arithmetic_eq_lem_15176
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change SumStruct134 n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero

theorem core_arithmetic_eq_lem_8072 : PolynomialRingsStruct136 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018.Over
