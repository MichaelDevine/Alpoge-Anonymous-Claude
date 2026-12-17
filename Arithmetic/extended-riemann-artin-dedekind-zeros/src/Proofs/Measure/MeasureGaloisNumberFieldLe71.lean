module

public import Proofs.Measure.MeasureGaloisNumberFieldLe17
import Proofs.Galois.GaloisNumberFieldDistLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs18

def wt {M : ℕ} (j : Fin M) (a b : ℝ≥0) : Fin M → ℝ≥0 := fun i => if i = j then a else b

theorem le_of_nnreal_lem_150 {M : ℕ} (j : Fin M) {a b : ℝ≥0} (ha : a ≤ 1) (hb : b ≤ 1) : wt j a b ≤ 1 := by
  intro i
  unfold wt
  split_ifs
  · exact ha
  · exact hb

theorem aux_sym_7558 {M : ℕ} (j : Fin M) : wt j 1 1 = 1 := by
  funext i
  simp [wt]

theorem aux_eq_lem_7716 {M : ℕ} (j : Fin M) : wt j 1 0 = Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [wt]
  · simp [wt, h]

theorem sum_eq_of_nnreal_lem_12 {M : ℕ} (j : Fin M) (a b a' b' : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) * wt j a' b' i = M * ((b : ℝ) * b') + ((a : ℝ) * a' - (b : ℝ) * b') := by
  have h : ∀ i, (wt j a b i : ℝ) * wt j a' b' i =
      (b : ℝ) * b' + if i = j then (a : ℝ) * a' - (b : ℝ) * b' else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem sum_eq_of_nnreal_lem_9 {M : ℕ} (j : Fin M) (a b : ℝ≥0) :
    ∑ i, (wt j a b i : ℝ) ^ 2 = M * (b : ℝ) ^ 2 + ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) := by
  have h : ∀ i, (wt j a b i : ℝ) ^ 2 = (b : ℝ) ^ 2 + if i = j then (a : ℝ) ^ 2 - (b : ℝ) ^ 2 else 0 := by
    intro i
    unfold wt
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]

theorem aux_le_lem_10585 {d a : ℝ} (ha : 0 ≤ a) (h : d ^ 2 ≤ a ^ 2) : d ≤ a := by
  nlinarith

theorem aux_le_lem_6070 {Z x : ℝ} (aux_sym_5944 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ (κ + 2)) (k : ℕ) :
    x * (Z ^ (k + κ + 2))⁻¹ ≤ (Z ^ k)⁻¹ := by
  have h_step_1054 : 0 < Z := lt_of_lt_of_le one_pos aux_sym_5944
  have h_step_17429 : Z ≠ 0 := h_step_1054.ne'
  calc x * (Z ^ (k + κ + 2))⁻¹ ≤ Z ^ (κ + 2) * (Z ^ (k + κ + 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_step_1054 _).le)
    _ = (Z ^ k)⁻¹ := by
        rw [show Z ^ (k + κ + 2) = Z ^ k * Z ^ (κ + 2) by ring]
        field_simp

theorem aux_le_lem_5461 {Z : ℝ} (aux_sym_5944 : 100 ≤ Z) (κ : ℕ) : 6 * Z ^ κ ≤ Z ^ (κ + 2) := by
  have h_step_1054 : 0 ≤ Z := by linarith
  have h_step_29256 : 6 ≤ Z * Z := by nlinarith
  calc 6 * Z ^ κ ≤ (Z * Z) * Z ^ κ := mul_le_mul_of_nonneg_right h_step_29256 (pow_nonneg h_step_1054 κ)
    _ = Z ^ (κ + 2) := by ring

end MeasureGaloisNs18

theorem aux_le_lem_888 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ j : Fin F.M, aux_sym_6129 (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.aux_sym_3549 j)) ≤ F.aux_decl_458 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_eq_zero_lem_19 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := nnreal_sum_le_lem_6 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := nnreal_sum_le_lem_5 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := aux_eq_lem_11342 (L := L)
  obtain ⟨h_step_17870, h₅⟩ := nnreal_eq_zero_lem_7 (L := L) κ
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_step_17870, fun E hE F hM j => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (by omega)
  have aux_sym_3652 : E.AuxNs149 c₃ := hE.mono (by omega)
  have aux_sym_4384 : E.AuxNs149 c₄ := hE.mono (by omega)
  have aux_sym_6491 : E.AuxNs149 h_step_17870 := hE.mono (by omega)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have hC : F.C = F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 1) := by rw [MeasureGaloisNs18.aux_sym_7558, F.aux_eq_lem_15903]
  have hx : F.aux_sym_3549 j = F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 0) := by rw [MeasureGaloisNs18.aux_eq_lem_7716, F.aux_eq_lem_11723]
  have h_step_21789 : MeasureGaloisNs18.wt j 1 1 ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j le_rfl le_rfl
  have h_step_6489 : MeasureGaloisNs18.wt j 1 0 ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j le_rfl zero_le_one
  have hw01 : MeasureGaloisNs18.wt j 0 1 ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j zero_le_one le_rfl
  have hnx : aux_sym_2804 (F.aux_sym_3549 j) = F.aux_decl_458 := h₄ E aux_sym_4384 F j
  have h_step_47034 : 0 ≤ F.aux_decl_458 := by rw [← hnx]; exact dist_nonneg
  have aux_sym_7077 : F.aux_decl_458 ≤ E.Z ^ (κ + 1) := by
    have := (h₅ E aux_sym_6491 F hM _ h_step_6489).2.2
    rwa [← hx, hnx] at this
  have aux_sym_10309 : aux_sym_2804 F.C ^ 2 ≤ F.M * F.aux_decl_458 ^ 2 + r ^ 2 := by
    have := h₃ E aux_sym_3652 F hM _ h_step_21789
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_9, he, ← hC] at this
    push_cast at this
    linarith
  have hny : aux_sym_2804 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)) ^ 2 ≤ (F.M - 1) * F.aux_decl_458 ^ 2 + r ^ 2 := by
    have := h₃ E aux_sym_3652 F hM _ hw01
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_9, he] at this
    push_cast at this
    linarith
  have aux_sym_4939 : F.aux_decl_458 ^ 2 - r ^ 2 ≤ aux_sym_6129 F.C (F.aux_sym_3549 j) := by
    have := h₂ E aux_sym_2947 F hM _ _ h_step_21789 h_step_6489
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_12, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  have aux_sym_7803 : (F.M - 1) * F.aux_decl_458 ^ 2 - r ^ 2 ≤ aux_sym_6129 F.C (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)) := by
    have := h₂ E aux_sym_2947 F hM _ _ h_step_21789 hw01
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_12, he, ← hC] at this
    push_cast at this
    linarith
  have hO := h₁ E aux_sym_4735 F hM (MeasureGaloisNs18.wt j 0 1) j hw01 (by simp [MeasureGaloisNs18.wt])
  rw [he] at hO
  have hxy : aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)) ≤ r ^ 2 :=
    (AuxNs6675.aux_le_lem_9866 E.S _ _).trans hO.1
  have aux_sym_1538 : dist F.C (F.aux_sym_3549 j ⊞₂ F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)) ≤ 3 * r := by
    apply MeasureGaloisNs18.aux_le_lem_10585 (by linarith)
    have hsq := dist_lem F.C (F.aux_sym_3549 j ⊞₂ F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))
    have aux_sym_903 := aux_eq_lem_15214 (F.aux_sym_3549 j) (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))
    have h_step_35817 := aux_lem_27896 F.C (F.aux_sym_3549 j) (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))
    rw [hsq, aux_sym_903, hnx]
    linarith
  have aux_sym_5488 : dist (E.S.aux_sym_27 (F.aux_sym_3549 j ⊞₂ F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)))
      (E.S.aux_sym_27 (F.aux_sym_3549 j) ⊞₂ E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))) ≤ 2 * r := by
    apply MeasureGaloisNs18.aux_le_lem_10585 (by linarith)
    have hsq := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S (F.aux_sym_3549 j) (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))
    linarith [hO.1, hO.2]
  have hD : dist (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.aux_sym_3549 j) ⊞₂ E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))) ≤ 5 * r := by
    have h1 := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S F.C (F.aux_sym_3549 j ⊞₂ F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1))
    have h2 := dist_triangle (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.aux_sym_3549 j ⊞₂ F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)))
      (E.S.aux_sym_27 (F.aux_sym_3549 j) ⊞₂ E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)))
    linarith
  have hL := aux_sym_4249.aux_sym_10020.dist_le_lem_5 (E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 F.C)
    (E.S.aux_sym_27 (F.aux_sym_3549 j) ⊞₂ E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 0 1)))
  rw [aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_5545, AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442, hnx] at hL
  have h_step_36264 := mul_le_mul_of_nonneg_left hD h_step_47034
  have hnum : (5 * F.aux_decl_458 + 1) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply MeasureGaloisNs18.aux_le_lem_6070 (by linarith)
    have hp1 : (1 : ℝ) ≤ E.Z ^ (κ + 1) := one_le_pow₀ (by linarith)
    have aux_sym_7858 : E.Z ^ (κ + 2) = E.Z ^ (κ + 1) * E.Z := by ring
    rw [aux_sym_7858]
    nlinarith
  have h_step_12771 : r ^ 2 ≤ r := by nlinarith
  rw [aux_sym_876]
  linarith [hO.1]

theorem dist_nnreal_le_lem_29 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (j : Fin F.M) (t : ℝ≥0), 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.aux_sym_27 F.C ⊞₂ t • E.S.aux_sym_27 (F.aux_sym_3549 j))
          ((1 + t) • E.S.aux_sym_27 (F.aux_sym_4159 fun i => if i = j then 1 else (1 + t)⁻¹)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := aux_le_lem_888 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₂, h₂⟩ := nnreal_sum_le_lem_6 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₃, h₃⟩ := nnreal_sum_le_lem_5 hH κ ((k + κ + 2) * 2)
  obtain ⟨c₄, h₄⟩ := aux_eq_lem_11342 (L := L)
  refine ⟨c₀ + c₂ + c₃ + c₄, fun E hE F hM j t aux_sym_799 h_step_22590 => ?_⟩
  have h_step_4308 : E.AuxNs149 c₀ := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (by omega)
  have aux_sym_3652 : E.AuxNs149 c₃ := hE.mono (by omega)
  have aux_sym_4384 : E.AuxNs149 c₄ := hE.mono (by omega)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E.Z ^ (k + κ + 2))⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have he : (E.Z ^ ((k + κ + 2) * 2))⁻¹ = r ^ 2 := by rw [hr, pow_mul, inv_pow]
  have h_step_46994 : (1 : ℝ) ≤ t := by exact_mod_cast aux_sym_799
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have hsle : ((1 + t)⁻¹ : ℝ≥0) ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hs1 : (1 + (t : ℝ)) * (((1 + t)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    have h1t : (0 : ℝ) < 1 + t := by positivity
    push_cast
    field_simp
  have hs0 : (0 : ℝ) ≤ (((1 + t)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  change dist _ ((1 + t) • E.S.aux_sym_27 (F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 (1 + t)⁻¹))) ≤ _
  have hC : F.C = F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 1) := by rw [MeasureGaloisNs18.aux_sym_7558, F.aux_eq_lem_15903]
  have hx : F.aux_sym_3549 j = F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 0) := by rw [MeasureGaloisNs18.aux_eq_lem_7716, F.aux_eq_lem_11723]
  have h_step_21789 : MeasureGaloisNs18.wt j 1 1 ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j le_rfl le_rfl
  have h_step_6489 : MeasureGaloisNs18.wt j 1 0 ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j le_rfl zero_le_one
  have h_step_34583 : MeasureGaloisNs18.wt j 1 (1 + t)⁻¹ ≤ 1 := MeasureGaloisNs18.le_of_nnreal_lem_150 j le_rfl hsle
  have hnx : aux_sym_2804 (F.aux_sym_3549 j) = F.aux_decl_458 := h₄ E aux_sym_4384 F j
  have h_step_42568 : aux_sym_6129 (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.aux_sym_3549 j)) ≤ F.aux_decl_458 ^ 2 + r ^ 2 := by
    have := h₀ E h_step_4308 F hM j
    rwa [he] at this
  have h_step_52395 : aux_sym_6129 F.C (F.aux_sym_3549 j) ≤ F.aux_decl_458 ^ 2 + r ^ 2 := (AuxNs6675.aux_le_lem_9866 E.S _ _).trans h_step_42568
  have aux_sym_10309 : aux_sym_2804 F.C ^ 2 ≤ F.M * F.aux_decl_458 ^ 2 + r ^ 2 := by
    have := h₃ E aux_sym_3652 F hM _ h_step_21789
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_9, he, ← hC] at this
    push_cast at this
    linarith
  have aux_sym_4939 : F.aux_decl_458 ^ 2 - r ^ 2 ≤ aux_sym_6129 F.C (F.aux_sym_3549 j) := by
    have := h₂ E aux_sym_2947 F hM _ _ h_step_21789 h_step_6489
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_12, he, ← hC, ← hx] at this
    push_cast at this
    linarith
  generalize hY : F.aux_sym_4159 (MeasureGaloisNs18.wt j 1 (1 + t)⁻¹) = Y
  have h_step_55190 : aux_sym_2804 Y ^ 2 ≤ (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2 + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ) ^ 2)) * F.aux_decl_458 ^ 2 + r ^ 2 := by
    have := h₃ E aux_sym_3652 F hM _ h_step_34583
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_9, he, hY] at this
    simpa using this
  have h_step_4300 : (F.M * (((1 + t)⁻¹ : ℝ≥0) : ℝ) + (1 - (((1 + t)⁻¹ : ℝ≥0) : ℝ))) * F.aux_decl_458 ^ 2 - r ^ 2 ≤ aux_sym_6129 Y F.C := by
    have := h₂ E aux_sym_2947 F hM _ _ h_step_34583 h_step_21789
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_12, he, ← hC, hY] at this
    simpa using this
  have h_step_54806 : F.aux_decl_458 ^ 2 - r ^ 2 ≤ aux_sym_6129 Y (F.aux_sym_3549 j) := by
    have := h₂ E aux_sym_2947 F hM _ _ h_step_34583 h_step_6489
    rw [MeasureGaloisNs18.sum_eq_of_nnreal_lem_12, he, ← hx, hY] at this
    simpa using this
  generalize hs : (((1 + t)⁻¹ : ℝ≥0) : ℝ) = s at hs1 hs0 h_step_55190 h_step_4300
  have aux_sym_1538 : dist (E.S.aux_sym_27 F.C ⊞₂ t • E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 (F.C ⊞₂ t • F.aux_sym_3549 j)) ≤ 2 * t * r := by
    rw [dist_comm]
    apply MeasureGaloisNs18.aux_le_lem_10585 (mul_nonneg (by positivity) hr0)
    have hsq := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S F.C (t • F.aux_sym_3549 j)
    rw [AuxNs2966.GaloisNumberFieldNs95.aux_sym_925, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359] at hsq
    have h2 : (t : ℝ) * aux_sym_6129 (E.S.aux_sym_27 F.C) (E.S.aux_sym_27 (F.aux_sym_3549 j)) - t * aux_sym_6129 F.C (F.aux_sym_3549 j) ≤ t * (2 * r ^ 2) := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_9449
    have h3 : (t : ℝ) * (2 * r ^ 2) ≤ t * t * (2 * r ^ 2) := by
      have : (t : ℝ) ≤ t * t := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have aux_sym_5488 : dist (F.C ⊞₂ t • F.aux_sym_3549 j) ((1 + t) • Y) ≤ 2 * (1 + t) * r := by
    apply MeasureGaloisNs18.aux_le_lem_10585 (mul_nonneg (by positivity) hr0)
    have hsq := dist_lem (F.C ⊞₂ t • F.aux_sym_3549 j) ((1 + t) • Y)
    have aux_sym_903 := aux_eq_lem_15214 F.C (t • F.aux_sym_3549 j)
    rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876 (F.C ⊞₂ t • F.aux_sym_3549 j) Y] at hsq
    rw [aux_eq_lem_14871, eq_of_nnreal_lem_359, hnx] at aux_sym_903
    have h_step_35817 := aux_lem_27896 Y F.C (t • F.aux_sym_3549 j)
    rw [eq_of_nnreal_lem_359] at h_step_35817
    rw [hsq, aux_sym_903]
    push_cast at h_step_35817 ⊢
    have hA : (1 + (t : ℝ)) ^ 2 * aux_sym_2804 Y ^ 2 ≤
        (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.aux_decl_458 ^ 2 + r ^ 2) :=
      mul_le_mul_of_nonneg_left h_step_55190 (by positivity)
    have hB0 : (F.M * s + (1 - s)) * F.aux_decl_458 ^ 2 - r ^ 2 + t * (F.aux_decl_458 ^ 2 - r ^ 2) ≤ aux_sym_6129 Y (F.C ⊞₂ t • F.aux_sym_3549 j) := by
      have := mul_le_mul_of_nonneg_left h_step_54806 aux_sym_9449
      linarith
    have hB : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.aux_decl_458 ^ 2 - r ^ 2 + t * (F.aux_decl_458 ^ 2 - r ^ 2)) ≤
        (1 + t) * aux_sym_6129 Y (F.C ⊞₂ t • F.aux_sym_3549 j) :=
      mul_le_mul_of_nonneg_left hB0 (by positivity)
    have h_step_37224 : (t : ℝ) * aux_sym_6129 F.C (F.aux_sym_3549 j) ≤ t * (F.aux_decl_458 ^ 2 + r ^ 2) := mul_le_mul_of_nonneg_left h_step_52395 aux_sym_9449
    have aux_sym_8671 : (1 + (t : ℝ)) ^ 2 * ((F.M * s ^ 2 + (1 - s ^ 2)) * F.aux_decl_458 ^ 2 + r ^ 2) =
        (F.M + (1 + t) ^ 2 - 1) * F.aux_decl_458 ^ 2 + (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * ((1 + t) * s + 1) * F.aux_decl_458 ^ 2 * hs1
    have aux_sym_10340 : (1 + (t : ℝ)) * ((F.M * s + (1 - s)) * F.aux_decl_458 ^ 2 - r ^ 2 + t * (F.aux_decl_458 ^ 2 - r ^ 2)) =
        (F.M + t) * F.aux_decl_458 ^ 2 + t * (1 + t) * F.aux_decl_458 ^ 2 - (1 + t) ^ 2 * r ^ 2 := by
      linear_combination (F.M - 1) * F.aux_decl_458 ^ 2 * hs1
    have aux_sym_6778 : 0 ≤ (t : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith only [hA, hB, h_step_37224, aux_sym_8671, aux_sym_10340, aux_sym_10309, aux_sym_6778]
  have h_step_56180 : dist (E.S.aux_sym_27 (F.C ⊞₂ t • F.aux_sym_3549 j)) ((1 + t) • E.S.aux_sym_27 Y) ≤ 2 * (1 + t) * r := by
    rw [← AuxNs2966.GaloisNumberFieldNs95.aux_sym_925]
    exact (AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _).trans aux_sym_5488
  have hnum : (2 + 4 * (t : ℝ)) * r ≤ (E.Z ^ k)⁻¹ := by
    rw [hr]
    apply MeasureGaloisNs18.aux_le_lem_6070 (by linarith)
    have aux_sym_10106 := MeasureGaloisNs18.aux_le_lem_5461 aux_sym_5944 κ
    linarith
  have h_step_35581 := dist_triangle (E.S.aux_sym_27 F.C ⊞₂ t • E.S.aux_sym_27 (F.aux_sym_3549 j)) (E.S.aux_sym_27 (F.C ⊞₂ t • F.aux_sym_3549 j))
    ((1 + t) • E.S.aux_sym_27 Y)
  linarith


end aux_sym_10207.AuxNs3964

end
