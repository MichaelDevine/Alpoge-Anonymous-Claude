import Proofs.Valuation.ValuationLe

noncomputable section
namespace aux_sym_5167.AuxNs1900
open Classical aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem aux_eq_lem_13274 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * aux_sym_68 D c k l = c k * aux_sym_68 D c m l + c l * aux_sym_68 D c k m := by
  simp only [aux_sym_68]; ring

theorem aux_eq_lem_12672 (c : Fin 4 → F) (k l : Fin 4) : v (aux_sym_68 D c k l) = v (aux_sym_68 D c l k) := by
  have : aux_sym_68 D c k l = -aux_sym_68 D c l k := by simp only [aux_sym_68]; ring
  rw [this, Valuation.map_neg]

theorem aux_eq_lem_11890 [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * aux_sym_68 D c 2 3 = c 0 ^ 7 * aux_sym_68 D c 0 3 - c 1 ^ 7 * aux_sym_68 D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have h_step_21241 : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ h_step_21241
    linear_combination hD
  simp only [aux_sym_68]
  linear_combination -(D (c 3)) * e + c 3 * h'

def finsetDef_442 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)

theorem aux_le_lem_10495 (c : Fin 4 → F) (k l : Fin 4) : v (aux_sym_68 D c k l) ≤ finsetDef_442 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem aux_eq_lem_2391 (c : Fin 4 → F) : ∃ k l, v (aux_sym_68 D c k l) = finsetDef_442 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (aux_sym_68 D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem aux_eq_lem_9454 (c : Fin 4 → F) : aux_sym_2 D v c = finsetDef_442 D v c / aux_sym_4 v c ^ 2 := rfl

end
end aux_sym_5167.AuxNs1900
