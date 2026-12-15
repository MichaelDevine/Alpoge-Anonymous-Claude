module
public import Proofs.ArtinGalois.LocTensorLiouvilleUltra

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open NumberField IsDedekindDomain Arithmetic2.WittSubspaceWeightNs10.Core

variable {L : Type} [Field L] [NumberField L]

theorem CombinatoricsGraphDenseNs.core_arithmetic_le_lem_3860 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) {x y : L} {s : Γ} (hx : v x ≤ s) (hy : ¬ v y ≤ s) : ¬ v (x + y) ≤ s := by
  intro h
  apply hy
  have hxy : x + y - x = y := by ring
  calc v y = v (x + y - x) := by rw [hxy]
    _ ≤ max (v (x + y)) (v x) := v.map_sub _ _
    _ ≤ s := max_le h hx

theorem core_arithmetic_le_lem_2800 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (a : Γ) {b c : Γ}
    (h : b ≤ c) : a * b ≤ a * c := by
  gcongr

theorem val_iff_lem_380 (w : CoreArithmeticInjNs2 L) (q n : ℕ) (y : L) :
    ArtinGaloisNs3068 w q (n : ℤ) y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ n := by
  unfold ArtinGaloisNs3068
  rw [zpow_natCast, map_pow]

theorem IsConvexMeasureLePred18 : IsPrimePrimeEqPred := by
  intro L _ _ G _ w q C r f g₀ C₀ hq hint hC
  set v := w.valuation L
  set t := v (q : L) with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rw [ht, Valuation.ne_zero_iff]
    exact Nat.cast_ne_zero.mpr hq.1.ne_zero
  have core_arithmetic_eq_lem_1284 : t ≤ 1 := by
    have h : w.valuation L (algebraMap (𝓞 L) L (q : 𝓞 L)) ≤ 1 := w.valuation_le_one _
    simpa using h
  have h0 : ∀ j g, v (f j g) ≤ 1 := fun j g => by
    have h := hint j g
    unfold ArtinGaloisNs3068 at h
    simpa using h
  have hC' : ∀ j, ∃ g, ¬ v (f j g) ≤ t ^ C := fun j => by
    obtain ⟨g, hg⟩ := hC j
    exact ⟨g, fun h => hg ((val_iff_lem_380 w q C _).mpr h)⟩
  have zmodDef_48 : ∀ j h (n : ℕ) (g : G), f j (g₀ + q ^ C₀ • (h + q ^ n • g)) =
      f j (g₀ + q ^ C₀ • h) + (q : L) ^ (C₀ + n) * f j g := by
    intro j h n g
    rw [smul_add, smul_smul, ← pow_add, ← add_assoc, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    ring
  have step : ∀ m, m ≤ r → ∃ h : G, ∀ j : Fin r, j.val < m →
      ¬ v (f j (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + m * C) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨h, hh⟩ := ih (Nat.le_of_succ_le hm)
      have matrix_linear_eq_lem_5150 : C₀ + (m + 1) * C = C₀ + m * C + C := by ring
      have hmono : t ^ (C₀ + (m + 1) * C) ≤ t ^ (C₀ + m * C) :=
        pow_le_pow_right_of_le_one' core_arithmetic_eq_lem_1284 (by rw [matrix_linear_eq_lem_5150]; exact Nat.le_add_right _ _)
      let matrix_linear_ne_zero_lem_760 : Fin r := ⟨m, hm⟩
      by_cases h_mem_hyp_2336 : v (f matrix_linear_ne_zero_lem_760 (g₀ + q ^ C₀ • h)) ≤ t ^ (C₀ + (m + 1) * C)
      · obtain ⟨g, hg⟩ := hC' matrix_linear_ne_zero_lem_760
        refine ⟨h + q ^ (m * C) • g, fun j hj => ?_⟩
        rw [zmodDef_48]
        have h_abs_hyp_36 : v ((q : L) ^ (C₀ + m * C) * f j g) = t ^ (C₀ + m * C) * v (f j g) := by
          rw [map_mul, map_pow]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · intro hle
          have h_step_hyp_47216 : v ((q : L) ^ (C₀ + m * C) * f j g) ≤ t ^ (C₀ + m * C) := by
            rw [h_abs_hyp_36]
            calc t ^ (C₀ + m * C) * v (f j g) ≤ t ^ (C₀ + m * C) * 1 := 
                core_arithmetic_le_lem_2800 _ (h0 j g)
              _ = t ^ (C₀ + m * C) := mul_one _
          have h1 := CombinatoricsGraphDenseNs.core_arithmetic_le_lem_3860 v h_step_hyp_47216 (hh j hlt)
          rw [add_comm] at h1
          exact h1 (hle.trans hmono)
        · have hj' : j = matrix_linear_ne_zero_lem_760 := Fin.ext heq
          subst hj'
          have h_eq_hyp_6070 : ¬ v ((q : L) ^ (C₀ + m * C) * f matrix_linear_ne_zero_lem_760 g) ≤ t ^ (C₀ + (m + 1) * C) := by
            rw [h_abs_hyp_36, matrix_linear_eq_lem_5150, pow_add t (C₀ + m * C) C]
            intro hle
            apply hg
            have hinv : (t ^ (C₀ + m * C))⁻¹ * t ^ (C₀ + m * C) = 1 :=
              inv_mul_cancel₀ (pow_ne_zero _ matrix_linear_exists_lem_1318)
            calc v (f matrix_linear_ne_zero_lem_760 g) = (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * v (f matrix_linear_ne_zero_lem_760 g)) := by
                  rw [← mul_assoc, hinv, one_mul]
              _ ≤ (t ^ (C₀ + m * C))⁻¹ * (t ^ (C₀ + m * C) * t ^ C) := 
                  core_arithmetic_le_lem_2800 _ hle
              _ = t ^ C := by rw [← mul_assoc, hinv, one_mul]
          exact CombinatoricsGraphDenseNs.core_arithmetic_le_lem_3860 v h_mem_hyp_2336 h_eq_hyp_6070
      · refine ⟨h, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact fun hle => hh j hlt (hle.trans hmono)
        · have hj' : j = matrix_linear_ne_zero_lem_760 := Fin.ext heq
          subst hj'
          exact h_mem_hyp_2336
  obtain ⟨h, hh⟩ := step r le_rfl
  refine ⟨h, fun j => ?_⟩
  have hcast : ((C₀ : ℤ) + (r : ℤ) * (C : ℤ)) = ((C₀ + r * C : ℕ) : ℤ) := by push_cast; ring
  rw [hcast, val_iff_lem_380]
  exact hh j j.isLt

end Arithmetic2.WittSubspaceWeightNs10.Loc
