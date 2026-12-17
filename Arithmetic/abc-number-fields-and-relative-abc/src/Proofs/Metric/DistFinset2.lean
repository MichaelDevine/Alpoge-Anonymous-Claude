module

public import Proofs.Matrix.MatrixEuclideanDist

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

namespace AuxNs4540

variable {g κ h s : ℕ}

def aux_sym_7863 (e : AuxNs4045 g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def aux_sym_363 (e : aux_sym_340 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def aux_decl_89 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem aux_iff_lem_15 {p : ℤ × ℤ} :
    p ∈ aux_decl_89 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [aux_decl_89, mem_Icc, Prod.le_def]

theorem dist_le_lem_275 {p q : ℤ × ℤ} (hp : p ∈ aux_decl_89 κ) (hq : q ∈ aux_decl_89 κ) :
    dist (aux_sym_195 p) (aux_sym_195 q) ≤ 4 * κ := by
  rw [aux_iff_lem_15] at hp hq
  have := dist_le_lem_224 (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem aux_sym_10392 (e : aux_sym_340 κ) : aux_sym_363 e ∈ aux_decl_89 κ := by
  have := e.2.2.2
  simp only [aux_iff_lem_15, aux_sym_363]
  split_ifs <;> omega

theorem dist_eq_lem_109 (i : Fin 2) (j : Fin κ) : dist (aux_sym_195 (aux_sym_363 (i, true, j))) (aux_sym_195 (aux_sym_363 (i, false, j))) = κ := by
  refine dist_eq_lem_75 ?_ ?_
  · simp [aux_sym_363]
  · simp only [aux_sym_363, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem aux_mem_lem_2442 (hs : s < h) (e : AuxNs4045 (κ * h)) : box h s (aux_sym_7863 e) ∈ aux_decl_89 κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [aux_iff_lem_15]
  refine ⟨⟨aux_le_lem_9299 hh ?_, aux_le_lem_9299 hh ?_⟩, aux_le_lem_5688 hs ?_, aux_le_lem_5688 hs ?_⟩ <;> simp only [aux_sym_7863, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem aux_le_lem_5430 (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |aux_sym_2944 h s t - m| ≤ 1 := by
  have aux_sym_8976 : m ≤ aux_sym_2944 h s t := aux_le_lem_9299 (by omega) h₁
  have aux_sym_10764 : aux_sym_2944 h s t ≤ m + 1 := aux_le_lem_5688 hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_le_lem_266 (hs : s < h) (e : aux_sym_340 (κ * h)) :
    dist (aux_sym_195 (box h s (aux_sym_7863 (auxDef_172 e)))) (aux_sym_195 (aux_sym_363 (aux_decl_670 e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have aux_sym_8976 : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have aux_sym_10764 : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, h_step_28093, hbase⟩ : ∃ a : ℤ,
      aux_sym_7863 (auxDef_172 (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      aux_sym_363 (aux_decl_670 (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [aux_sym_7863, auxDef_172], rfl⟩
  have := dist_le_lem_224 (p := box h s (aux_sym_7863 (auxDef_172 (i, c, j)))) (q := aux_sym_363 (aux_decl_670 (i, c, j))) (m := 1)
    (aux_le_lem_5430 hs ?_ ?_) (aux_le_lem_5430 hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [h_step_28093, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end AuxNs4540

end AuxNs1051

end aux_sym_4249
