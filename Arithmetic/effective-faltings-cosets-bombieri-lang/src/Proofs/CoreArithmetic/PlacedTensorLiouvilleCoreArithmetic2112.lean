module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleNormIff

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

namespace CoreArithmeticNs2652

variable {g κ h s : ℕ}

def coreArithmeticDef_2112 (e : ConvexMeasureIndexNs2 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def ArtinGaloisStruct12 (e : TensorLiouvilleTellNs κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def card_le_lem_4 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem core_arithmetic_iff_lem {p : ℤ × ℤ} :
    p ∈ card_le_lem_4 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [card_le_lem_4, mem_Icc, Prod.le_def]

theorem core_arithmetic_le_lem_4936 {p q : ℤ × ℤ} (hp : p ∈ card_le_lem_4 κ) (hq : q ∈ card_le_lem_4 κ) :
    dist (norm_iff_lem p) (norm_iff_lem q) ≤ 4 * κ := by
  rw [core_arithmetic_iff_lem] at hp hq
  have := tensor_liouville_le_of_abs_lem_2 (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem core_arithmetic_mem_lem_1252 (e : TensorLiouvilleTellNs κ) : ArtinGaloisStruct12 e ∈ card_le_lem_4 κ := by
  have := e.2.2.2
  simp only [core_arithmetic_iff_lem, ArtinGaloisStruct12]
  split_ifs <;> omega

theorem core_arithmetic_lt_lem_640 (i : Fin 2) (j : Fin κ) : dist (norm_iff_lem (ArtinGaloisStruct12 (i, true, j))) (norm_iff_lem (ArtinGaloisStruct12 (i, false, j))) = κ := by
  refine tensor_liouville_eq_of_abs_lem_4 ?_ ?_
  · simp [ArtinGaloisStruct12]
  · simp only [ArtinGaloisStruct12, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem core_arithmetic_lt_lem_796 (hs : s < h) (e : ConvexMeasureIndexNs2 (κ * h)) : box h s (coreArithmeticDef_2112 e) ∈ card_le_lem_4 κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [core_arithmetic_iff_lem]
  refine ⟨⟨tensor_liouville_le_lem_244 hh ?_, tensor_liouville_le_lem_244 hh ?_⟩, tensor_liouville_le_lem_154 hs ?_, tensor_liouville_le_lem_154 hs ?_⟩ <;> simp only [coreArithmeticDef_2112, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem abs_le_lem_1238 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |artinGaloisDef_450 h s t - m| ≤ 1 := by
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : m ≤ artinGaloisDef_450 h s t := tensor_liouville_le_lem_244 (by omega) h₁
  have mvpoly_poly_ideal_exists_lem_42 : artinGaloisDef_450 h s t ≤ m + 1 := tensor_liouville_le_lem_154 hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem core_arithmetic_le_lem_4748 (hs : s < h) (e : TensorLiouvilleTellNs (κ * h)) :
    dist (norm_iff_lem (box h s (coreArithmeticDef_2112 (coreArithmeticDef_58 e)))) (norm_iff_lem (ArtinGaloisStruct12 (matrix_linear_exists_lem_612 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have mvpoly_poly_ideal_exists_lem_42 : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, h_step_hyp_31850, hbase⟩ : ∃ a : ℤ,
      coreArithmeticDef_2112 (coreArithmeticDef_58 (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      ArtinGaloisStruct12 (matrix_linear_exists_lem_612 (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [coreArithmeticDef_2112, coreArithmeticDef_58], rfl⟩
  have := tensor_liouville_le_of_abs_lem_2 (p := box h s (coreArithmeticDef_2112 (coreArithmeticDef_58 (i, c, j)))) (q := ArtinGaloisStruct12 (matrix_linear_exists_lem_612 (i, c, j))) (m := 1)
    (abs_le_lem_1238 hs ?_ ?_) (abs_le_lem_1238 hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [h_step_hyp_31850, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end CoreArithmeticNs2652

end CoreArithmeticNs552

end PlacedTensorLiouville
