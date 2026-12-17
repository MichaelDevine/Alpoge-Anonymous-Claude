import Proofs.Derivation.DerivationAlgHomEq

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem aux_eq_lem_12637 (a : Fin 4 → F) (ζ : F) (hc : D ζ = 0) (i j : Fin 4) :
    aux_sym_68 D ![a 0, ζ * a 3, a 2, ζ * a 1] i j = ![1, ζ, 1, ζ] i * ![1, ζ, 1, ζ] j * aux_sym_68 D a (![0, 3, 2, 1] i) (![0, 3, 2, 1] j) := by
  fin_cases i <;> fin_cases j <;> simp [aux_sym_68, Derivation.leibniz, hc] <;> ring

theorem aux_lem_12452 {a : Fin 4 → F} (s : aux_sym_4461.aux_sym_9970 D a) : aux_sym_4461.aux_sym_9970 D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨e, n, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, m⟩ := s
  refine ⟨?_, fun k => ?_, ⟨aux_sym_6212, aux_sym_9003, ?_⟩, fun k l aux_sym_8910 => ?_⟩
  · simp; linear_combination e
  · fin_cases k <;> simp [n]
  · simpa using aux_sym_2337
  · have : aux_sym_68 D ![a 0, a 2, a 1, a 3] k l = aux_sym_68 D a (![0, 2, 1, 3] k) (![0, 2, 1, 3] l) := by
      fin_cases k <;> fin_cases l <;> simp [aux_sym_68]
    rw [this]; apply m
    fin_cases k <;> fin_cases l <;> simp_all

theorem aux_lem_28956 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : aux_sym_4461.aux_sym_9970 D a) :
    aux_sym_4461.aux_sym_9970 D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨e, n, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, m⟩ := s
  have h_step_18726 : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have aux_sym_8291 : ∀ x : F, (ζ * x) ^ 8 = -x ^ 8 := fun x => by rw [mul_pow, hz]; ring
  refine ⟨?_, fun k => ?_, ⟨?_, by simpa using aux_sym_6212, ?_⟩, fun k l aux_sym_8910 => ?_⟩
  · simp [aux_sym_8291]; linear_combination e
  · fin_cases k <;> simp [n, h_step_18726]
  · simp [aux_sym_8291]; intro h; exact aux_sym_2337 (by linear_combination h)
  · simp [aux_sym_8291]; intro h; exact aux_sym_9003 (by linear_combination h)
  · rw [aux_eq_lem_12637 a ζ hc]
    have aux_sym_6589 : ∀ k : Fin 4, ![1, ζ, 1, ζ] k ≠ 0 := fun k => by fin_cases k <;> simp [h_step_18726]
    refine mul_ne_zero (mul_ne_zero (aux_sym_6589 k) (aux_sym_6589 l)) (m _ _ ?_)
    fin_cases k <;> fin_cases l <;> simp_all

theorem aux_lem_11627 {a : Fin 4 → F} {ζ : F} (hz : ζ ^ 8 = -1) (hc : D ζ = 0) (s : aux_sym_4461.aux_sym_9970 D a) (i : Fin 3) :
    aux_sym_4461.aux_sym_9970 D (aux_sym_4461.aux_sym_425 ζ i a) := by
  fin_cases i
  · exact s
  · exact aux_lem_12452 s
  · exact aux_lem_28956 hz hc s

theorem aux_lem_8216 [CharZero K] {a : Fin 4 → F} (hf : aux_decl_37 D) (w : aux_sym_4461.AuxNs1902) (s : aux_sym_4461.aux_sym_9970 D a) :
    aux_sym_4461.auxDef_1794 K a := by
  obtain ⟨e, n, ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩, m⟩ := s
  have h := w K F D ![1, -1, -1, 1] a hf (fun i => ⟨by fin_cases i <;> simp, n i⟩)
    (by simp [Fin.sum_univ_four]; linear_combination e)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first
        | exact fun h => aux_sym_9003 (by linear_combination h)
        | exact fun h => aux_sym_6212 (by linear_combination h)
        | exact fun h => aux_sym_2337 (by linear_combination h)
        | exact fun h => aux_sym_9003 (by linear_combination -h)
        | exact fun h => aux_sym_6212 (by linear_combination -h)
        | exact fun h => aux_sym_2337 (by linear_combination -h)
        | exact fun h => aux_sym_9003 (by linear_combination e + h)
        | exact fun h => aux_sym_6212 (by linear_combination e + h)
        | exact fun h => aux_sym_2337 (by linear_combination e + h)
        | exact fun h => aux_sym_9003 (by linear_combination h - e)
        | exact fun h => aux_sym_6212 (by linear_combination h - e)
        | exact fun h => aux_sym_2337 (by linear_combination h - e)
        | exact fun h => aux_sym_9003 (by linear_combination -h - e)
        | exact fun h => aux_sym_6212 (by linear_combination -h - e)
        | exact fun h => aux_sym_2337 (by linear_combination -h - e)
        | exact fun h => aux_sym_9003 (by linear_combination e - h)
        | exact fun h => aux_sym_6212 (by linear_combination e - h)
        | exact fun h => aux_sym_2337 (by linear_combination e - h))
    ⟨0, 1, m 0 1 (by decide)⟩
  exact h.2.1

end
end aux_sym_5167.AuxNs1900
