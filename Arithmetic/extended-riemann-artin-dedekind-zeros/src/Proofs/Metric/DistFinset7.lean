module

public import Proofs.Matrix.MatrixEuclideanDist3

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

namespace AuxNs4540

variable {g κ h s : ℕ}

def aux_sym_7863 (e : AuxNs4045 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def aux_sym_363 (e : aux_sym_340 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def aux_decl_89 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem aux_iff_lem_15 {p : ℤ × ℤ} :
    p ∈ aux_decl_89 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem dist_le_lem_275 {p q : ℤ × ℤ} (hp : p ∈ aux_decl_89 κ) (hq : q ∈ aux_decl_89 κ) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ 4 * κ := by
  rw [aux_iff_lem_15] at hp hq
  exact (dist_le_lem_224 (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem aux_sym_10392 (e : aux_sym_340 κ) : aux_sym_363 e ∈ aux_decl_89 κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [aux_iff_lem_15]
  simp only [aux_sym_363]
  split_ifs <;> omega

theorem dist_eq_lem_109 (i : Fin 2) (j : Fin κ) :
    dist (aux_sym_195 (aux_sym_363 (i, true, j))) (aux_sym_195 (aux_sym_363 (i, false, j))) = κ := by
  have := j.isLt
  refine dist_eq_lem_75 ?_ ?_ <;> simp only [aux_sym_363, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem aux_mem_lem_2442 (hs : s < h) (e : AuxNs4045 (κ * h)) : box h s (aux_sym_7863 e) ∈ aux_decl_89 κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have aux_sym_3389 := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ aux_sym_2944 h s t := fun t ht =>
    aux_le_lem_9299 (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → aux_sym_2944 h s t ≤ 2 * κ := fun t ht =>
    aux_le_lem_5688 hs (by linarith)
  rw [aux_iff_lem_15]
  simp only [box, aux_sym_7863]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem aux_le_lem_5430 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |aux_sym_2944 h s t - m| ≤ 1 := by
  have := aux_le_lem_9299 (s := s) (by omega) h₁
  have := aux_le_lem_5688 hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem dist_le_lem_266 (hs : s < h) (e : aux_sym_340 (κ * h)) :
    dist (aux_sym_195 (box h s (aux_sym_7863 (auxDef_172 e)))) (aux_sym_195 (aux_sym_363 (aux_decl_670 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (dist_le_lem_224 (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, aux_sym_7863, auxDef_172, aux_sym_363, aux_decl_670, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply aux_le_lem_5430 hs <;> push_cast <;>
    linarith

end AuxNs4540

end AuxNs1051

end aux_sym_4249
