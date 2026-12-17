module
public import Proofs.NumberField.NumberFieldFinrankAlgHom8

@[expose] public section

namespace AuxNs3019.AuxNs1893

open aux_sym_5167.V.aux_sym_7037 AuxNs3904

private theorem aux_eq_lem_9534 {x y : ℝ} {a b c d e f : ℚ} (aux_sym_6395 : a * d - b * c ≠ 0)
    (h₁ : (a : ℝ) * x + b * y = e) (h₂ : (c : ℝ) * x + d * y = f) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  have hdet' : (a : ℝ) * d - b * c ≠ 0 := by exact_mod_cast aux_sym_6395
  refine ⟨(e * d - b * f) / (a * d - b * c), (a * f - c * e) / (a * d - b * c), ?_, ?_⟩
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination d * h₁ - b * h₂
  · push_cast
    rw [eq_div_iff hdet']
    linear_combination a * h₂ - c * h₁

private theorem aux_eq_lem_7571 {P : Fin 4 → ℚ × ℚ} {i j k : Fin 4}
    (hc : ((P j).1 - (P i).1) * ((P k).2 - (P i).2) - ((P j).2 - (P i).2) * ((P k).1 - (P i).1) ≠ 0)
    {x y : ℝ} (h : ∀ l, ∃ t : ℚ, (x - (P l).1) ^ 2 + (y - (P l).2) ^ 2 = (t : ℝ) ^ 2) :
    ∃ x₀ y₀ : ℚ, x = x₀ ∧ y = y₀ := by
  obtain ⟨aux_sym_1530, hi⟩ := h i
  obtain ⟨aux_sym_2646, hj⟩ := h j
  obtain ⟨aux_sym_4982, hk⟩ := h k
  refine aux_eq_lem_9534 (a := 2 * ((P j).1 - (P i).1)) (b := 2 * ((P j).2 - (P i).2))
    (c := 2 * ((P k).1 - (P i).1)) (d := 2 * ((P k).2 - (P i).2))
    (e := aux_sym_1530 ^ 2 - aux_sym_2646 ^ 2 + (P j).1 ^ 2 + (P j).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (f := aux_sym_1530 ^ 2 - aux_sym_4982 ^ 2 + (P k).1 ^ 2 + (P k).2 ^ 2 - (P i).1 ^ 2 - (P i).2 ^ 2)
    (by contrapose! hc; linear_combination hc / 4) ?_ ?_
  · push_cast
    linear_combination hi - hj
  · push_cast
    linear_combination hi - hk

private theorem aux_lem_6161 {e : ℕ} {x y : ℚ} (h : aux_sym_6190 e ![x, y]) :
    aux_sym_6190 e ![(x : ℝ), (y : ℝ)] := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have aux_sym_6589 : ![(x : ℝ), (y : ℝ)] = algebraMap ℚ ℝ ∘ ![x, y] := by
    ext i; fin_cases i <;> simp
  rw [aux_sym_6589, MvPolynomial.aeval_algebraMap_apply, hz, map_zero]

private def aux_sym_2166 : Fin 4 → ℚ × ℚ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

theorem aux_lem_31974 : auxDef_8579 := by
  intro B hB
  have hR : AuxNs5135 B := by
    intro g P hP ⟨i, j, k, hc⟩ hg x y h
    obtain ⟨x₀, y₀, rfl, rfl⟩ := aux_eq_lem_7571 hc h
    refine aux_lem_6161 (hB g P hP hg x₀ y₀ fun l ↦ ?_)
    obtain ⟨t, ht⟩ := h l
    exact ⟨t, by exact_mod_cast ht⟩
  refine ⟨hR, fun x y h₀ h₁ h₂ h₃ ↦ hR 1 aux_sym_2166 ?_ ⟨0, 1, 2, by simp [aux_sym_2166]⟩
    ?_ x y fun i ↦ ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [aux_sym_2166]
  · intro i
    fin_cases i <;> simp [aux_sym_2166, AuxNs4904]
  · fin_cases i <;> simpa [aux_sym_2166]

end AuxNs3019.AuxNs1893
