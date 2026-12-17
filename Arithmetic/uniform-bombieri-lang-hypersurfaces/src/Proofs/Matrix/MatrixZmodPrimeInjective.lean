module
public import Proofs.MvPolynomial.MvpolyMatrixSubring2

@[expose] public section
namespace AuxNs3019

open UpperHalfPlane

private theorem injective_of_prime_lem_2 {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 aux_sym_2101
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem matrix_zmod_exists_of_prime_lem (hW : matrixZmodDef_19) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (aux_sym_2101 : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      zmodComplexDef_17 k p (((aux_sym_9933 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (aux_sym_10341 l (some b) τ) =
        zmodComplexDef_17 k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (injective_of_prime_lem_2 hp hl aux_sym_2101)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have h_step_17731 : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have aux_sym_2075 : p * (j : ℕ) = l * m + b := by rw [← h_step_17731]; exact (Nat.div_add_mod _ _).symm
  have h_step_2030 : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) aux_sym_2075
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have h_step_17229 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have aux_sym_6739 : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos h_step_17229
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [aux_sym_9933, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at h_step_2030
      linear_combination (-a 1) * h_step_2030
    · simp [aux_sym_9933, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have h_step_48710 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos h_step_17229
    have h_step_33298 : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast aux_sym_2075
    have h_step_25284 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, aux_sym_10341]
    simp only [ofComplex_apply_of_im_pos aux_sym_6739, ofComplex_apply_of_im_pos h_step_48710, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -h_step_33298

end AuxNs3019
