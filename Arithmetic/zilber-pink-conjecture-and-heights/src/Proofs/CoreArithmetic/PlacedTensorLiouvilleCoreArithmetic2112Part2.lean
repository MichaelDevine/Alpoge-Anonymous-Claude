module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleNormIffPart2

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

namespace CoreArithmeticNs2652

variable {g κ h s : ℕ}

def coreArithmeticDef_2112 (e : ConvexMeasureIndexNs2 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def ArtinGaloisStruct12 (e : TensorLiouvilleTellNs κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def card_le_lem_4 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem core_arithmetic_iff_lem {p : ℤ × ℤ} :
    p ∈ card_le_lem_4 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem core_arithmetic_le_lem_4936 {p q : ℤ × ℤ} (hp : p ∈ card_le_lem_4 κ) (hq : q ∈ card_le_lem_4 κ) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ 4 * κ := by
  rw [core_arithmetic_iff_lem] at hp hq
  exact (tensor_liouville_le_of_abs_lem_2 (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem core_arithmetic_mem_lem_1252 (e : TensorLiouvilleTellNs κ) : ArtinGaloisStruct12 e ∈ card_le_lem_4 κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [core_arithmetic_iff_lem]
  simp only [ArtinGaloisStruct12]
  split_ifs <;> omega

theorem core_arithmetic_lt_lem_640 (i : Fin 2) (j : Fin κ) :
    dist (norm_iff_lem (ArtinGaloisStruct12 (i, true, j))) (norm_iff_lem (ArtinGaloisStruct12 (i, false, j))) = κ := by
  have := j.isLt
  refine tensor_liouville_eq_of_abs_lem_4 ?_ ?_ <;> simp only [ArtinGaloisStruct12, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem core_arithmetic_lt_lem_796 (hs : s < h) (e : ConvexMeasureIndexNs2 (κ * h)) : box h s (coreArithmeticDef_2112 e) ∈ card_le_lem_4 κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have matrix_linear_eq_lem_4104 := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ artinGaloisDef_450 h s t := fun t ht =>
    tensor_liouville_le_lem_244 (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → artinGaloisDef_450 h s t ≤ 2 * κ := fun t ht =>
    tensor_liouville_le_lem_154 hs (by linarith)
  rw [core_arithmetic_iff_lem]
  simp only [box, coreArithmeticDef_2112]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem abs_le_lem_1238 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |artinGaloisDef_450 h s t - m| ≤ 1 := by
  have := tensor_liouville_le_lem_244 (s := s) (by omega) h₁
  have := tensor_liouville_le_lem_154 hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem core_arithmetic_le_lem_4748 (hs : s < h) (e : TensorLiouvilleTellNs (κ * h)) :
    dist (norm_iff_lem (box h s (coreArithmeticDef_2112 (coreArithmeticDef_58 e)))) (norm_iff_lem (ArtinGaloisStruct12 (matrix_linear_exists_lem_612 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (tensor_liouville_le_of_abs_lem_2 (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, coreArithmeticDef_2112, coreArithmeticDef_58, ArtinGaloisStruct12, matrix_linear_exists_lem_612, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply abs_le_lem_1238 hs <;> push_cast <;>
    linarith

end CoreArithmeticNs2652

end CoreArithmeticNs552

end PlacedTensorLiouville
