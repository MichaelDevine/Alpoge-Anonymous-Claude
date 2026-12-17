module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFilterDistLe20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs2631

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter


private theorem aux_le_lem_6309 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (aux_sym_5944 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |aux_sym_8814 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have h_step_12338 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (aux_sym_5944 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : aux_sym_8814 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [aux_sym_8814, matrixDef_314, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_step_12338 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem aux_le_lem_7099 {Φ : Type} {m : ℕ} (v : AuxNs269) (aux_sym_6589 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) (F₀ : ℤ) (hF₀ : 0 ≤ F₀) (hx : ∀ α, |x α| ≤ F₀)
    (p : Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) :
    |auxDef_10052 v i x p| ≤ (m + 1) * 4 ^ m * F₀ := by
  rcases aux_sym_6589 with rfl | rfl | rfl
  · exact aux_le_lem_6309 (-1) (by norm_num) _ F₀ (fun j => hx _) _
  · exact aux_le_lem_6309 (-2) (by norm_num) _ F₀ (fun j => hx _) _
  · have h1 : F₀ ≤ (m + 1) * 4 ^ m * F₀ := by
      have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    exact (hx _).trans h1

private theorem log_le_lem_660 {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)} {aux_sym_2776 : ℝ} (h1 : 1 ≤ aux_sym_2776)
    (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (v : AuxNs269) (aux_sym_6589 : v = some (-1) ∨ v = some (-2) ∨ v = none)
    (i : ℕ) (X : aux_sym_1797 → aux_sym_8954 𝓔 N) (hX : AuxNs2909 X) :
    H (fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o))) ≤
      Real.log 2 + κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * aux_sym_2776)) := by
  classical
  set F₀ : ℤ := ⌊aux_sym_2776⌋ with h_step_5906
  have h_step_7140 : 1 ≤ F₀ := Int.le_floor.mpr (by simpa using h1)
  have h_step_1976 : (F₀ : ℝ) ≤ aux_sym_2776 := Int.floor_le aux_sym_2776
  have hx : ∀ x α, |finsetDef_400 𝓔 N x α| ≤ F₀ := fun x α =>
    Int.le_floor.mpr (by rw [Int.cast_abs]; exact hR x α)
  set F : ℤ := (m + 1) * 4 ^ m * F₀ with h_step_29193
  have hmem : ∀ x p, auxDef_10052 v i (finsetDef_400 𝓔 N x) p ∈ Finset.Icc (-F) F := by
    intro x p
    have h := aux_le_lem_7099 v aux_sym_6589 i (finsetDef_400 𝓔 N x) F₀ (by omega) (hx x) p
    rw [abs_le] at h
    exact Finset.mem_Icc.mpr h
  let g : aux_sym_8954 𝓔 N → (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) :=
    fun x p => ⟨auxDef_10052 v i (finsetDef_400 𝓔 N x) p, hmem x p⟩
  have h_step_46249 : Loc (fun o => g (X o)) := Loc.comp hX.1 g
  have h_step_55675 : H (fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o))) ≤ H (fun o => g (X o)) := by
    refine aux_le_lem_9674 h_step_46249 fun ω ω' h => ?_
    funext p
    have := congrArg Subtype.val (congrFun h p)
    simpa [g] using this
  have aux_sym_2568 : 1 ≤ F := by
    have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have h_step_32804 : (((Finset.Icc (-F) F).card : ℕ) : ℤ) = 2 * F + 1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    ring
  have h_step_9558 : (((Finset.Icc (-F) F).card : ℕ) : ℝ) = 2 * (F : ℝ) + 1 := by exact_mod_cast h_step_32804
  have hdom : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) ≤ κ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) =
      (Finset.Icc (-F) F).card ^ Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have h_step_41516 : (F : ℝ) ≤ (m + 1) * 4 ^ m * aux_sym_2776 := by
    rw [h_step_29193]; push_cast
    exact mul_le_mul_of_nonneg_left h_step_1976 (by positivity)
  have h_step_41330 : (1 : ℝ) ≤ F := by exact_mod_cast aux_sym_2568
  have hle : 2 * (F : ℝ) + 1 ≤ 3 * ((m + 1) * 4 ^ m * aux_sym_2776) := by linarith
  have h_step_17229 : 0 ≤ Real.log (2 * (F : ℝ) + 1) := Real.log_nonneg (by linarith)
  have aux_sym_5417 := Real.log_le_log (by linarith) hle
  have h_step_17677 : (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) ≤ κ * (m + 1) := by
    exact_mod_cast hdom
  have hlc : Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) ≤
      κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * aux_sym_2776)) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_step_9558]
    calc (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i}) : ℝ) * Real.log (2 * (F : ℝ) + 1)
        ≤ (κ * (m + 1)) * Real.log (2 * (F : ℝ) + 1) := mul_le_mul_of_nonneg_right h_step_17677 h_step_17229
      _ ≤ κ * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * aux_sym_2776)) :=
          mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)
  have hc0 : 0 ≤ Real.log (Fintype.card (Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ↥(Finset.Icc (-F) F)) : ℝ) := by
    rw [hcard, Nat.cast_pow, Real.log_pow, h_step_9558]
    positivity
  have h_step_26612 := log_card_le_lem_33 h_step_46249 (fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have aux_sym_2439 := aux_sym_1069.aux_sym_9130 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have aux_sym_1386 := aux_sym_1069.aux_sym_607 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  have hb := Real.binEntropy_le_log_two (p := aux_sym_297 (fun ω => g (X ω) ≠ fun _ => ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩))
  have hqc := mul_le_of_le_one_left hc0 aux_sym_1386
  linarith

theorem log_lem_22 : ∃ C : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) {κ m N : ℕ} [NeZero N] (𝓔 : Finset (AuxStruct196 κ m → ℤ)) (Θ aux_sym_2776 : ℝ),
    100 ≤ Θ → (κ : ℝ) ≤ Θ → (m : ℝ) ≤ Θ → (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ o : ℝ, 0 < o → o ≤ 1 → ∀ R : ℝ, Θ ^ C * (1 + Real.log o⁻¹) ≤ R →
    ∀ v : AuxNs269, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) R o := by
  refine ⟨8, ?_⟩
  intro w κ m N _ 𝓔 Θ aux_sym_2776 hΘ h_step_14765 h_step_22233 h_step_15686 h_step_33487 o ho h_step_6791 R hR v aux_sym_6589
  set h_step_51032 : ℝ := max aux_sym_2776 1 with h_step_37462
  have h1 : 1 ≤ h_step_51032 := le_max_right _ _
  have hR' : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ h_step_51032 := fun x α => (h_step_15686 x α).trans (le_max_left _ _)
  have h_step_22923 : Real.log h_step_51032 ≤ Θ ^ 2 := by
    rcases le_total aux_sym_2776 1 with h | h
    · rw [h_step_37462, max_eq_right h, Real.log_one]; positivity
    · rw [h_step_37462, max_eq_left h]; exact h_step_33487
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_18868 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  set σ : ℝ := 3 * Θ ^ 2 with h_step_55035
  have hσ : 1 ≤ σ := by nlinarith
  have hL : Real.log (3 * ((m + 1) * 4 ^ m * h_step_51032)) ≤ 2 * Θ ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have a1 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log ((m : ℝ) + 1) ≤ (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have a3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have aux_sym_6438 : (m : ℝ) * Real.log 4 ≤ m * 3 := mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  have h_step_14704 : 0 ≤ Real.log (3 * ((m + 1) * 4 ^ m * h_step_51032)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
    nlinarith
  have hH : ∀ X : aux_sym_1797 → aux_sym_8954 𝓔 N, AuxNs2909 X → ∀ i < m,
      H (fun o => auxDef_10052 v i (finsetDef_400 𝓔 N (X o))) ≤ σ ^ 2 := by
    intro X hX i _
    refine (log_le_lem_660 h1 hR' v aux_sym_6589 i X hX).trans ?_
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by linarith)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * ((m + 1) * 4 ^ m * h_step_51032)) ≤ Θ * (Θ + 1) * (2 * Θ ^ 2) :=
      mul_le_mul e1 hL h_step_14704 (by positivity)
    have aux_sym_1247 : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have aux_sym_7858 : Θ * (Θ + 1) * (2 * Θ ^ 2) + 1 ≤ σ ^ 2 := by
      rw [h_step_55035]; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]
    linarith
  set δ : ℝ := o / (4 * (m + 1)) with h_step_52427
  have hδ : 0 < δ := by positivity
  have h_step_13172 : δ * (4 * (m + 1)) = o := by rw [h_step_52427]; field_simp
  have hδ₁ : δ ≤ 1 := by nlinarith
  have h := aux_sym_10207.AuxNs1162.log_lem_22 (w := w) v (finsetDef_400 𝓔 N) (aux_sym_4323 v) hσ hδ hδ₁ hH
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
  have h_step_1806 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ o := by
    have : (m : ℝ) * δ ≤ o / 4 := by nlinarith
    have h0 : 0 ≤ (m : ℝ) * δ := by positivity
    nlinarith
  have h_step_34181 : 0 ≤ Real.log o⁻¹ := Real.log_nonneg (one_le_inv₀ ho |>.mpr h_step_6791)
  have h_step_26607 : Real.log (σ / δ) = Real.log σ + Real.log (4 * (m + 1)) + Real.log o⁻¹ := by
    have : σ / δ = σ * (4 * (m + 1)) * o⁻¹ := by rw [h_step_52427]; field_simp
    rw [this, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have h_step_20021 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_2231 : Real.log (4 * ((m : ℝ) + 1)) ≤ 4 * (m + 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_step_8590 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_step_40054 : 0 ≤ Real.log (4 * ((m : ℝ) + 1)) := Real.log_nonneg (by linarith)
  have h_step_37854 : 0 ≤ 1 + Real.log (σ / δ) := by rw [h_step_26607]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 4 * Θ ^ 2 * (1 + Real.log o⁻¹) := by
    rw [h_step_26607]; rw [h_step_55035] at h_step_20021
    have : (1 : ℝ) ≤ 4 * Θ ^ 2 := by nlinarith
    nlinarith
  have hrange : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ R := by
    have aux_sym_5336 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹))) :=
      mul_le_mul h_step_22233 aux_sym_5336 (by positivity) (by linarith)
    have aux_sym_3657 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) :=
      mul_le_mul h_step_19795 aux_sym_5555 (by positivity) (by norm_num)
    have aux_sym_9236 : 4 * (Θ * (20 * σ * (4 * Θ ^ 2 * (1 + Real.log o⁻¹)))) = 960 * Θ ^ 5 * (1 + Real.log o⁻¹) := by
      rw [h_step_55035]; ring
    have aux_sym_4183 : 960 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (960 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 960 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have aux_sym_7150 : 960 * Θ ^ 5 * (1 + Real.log o⁻¹) ≤ Θ ^ 8 * (1 + Real.log o⁻¹) :=
      mul_le_mul_of_nonneg_right aux_sym_4183 (by positivity)
    linarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hrange, hd.trans h_step_1806⟩

end aux_sym_10207.Filter.AuxNs2631
