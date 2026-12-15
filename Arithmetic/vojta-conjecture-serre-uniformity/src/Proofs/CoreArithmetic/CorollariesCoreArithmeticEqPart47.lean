module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries

open UpperHalfPlane

private theorem core_arithmetic_eq_of_prime_inj_lem {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 combinatorics_graph_ne_zero_lem_98
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem zmod_eq_of_prime_lem_32 (hW : IsPrimeZmodEqPred4) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (combinatorics_graph_ne_zero_lem_98 : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      absZmodDef_24 k p (((matrixAbsDef_12 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (mvpolyPolyAbsDef_84 l (some b) τ) =
        absZmodDef_24 k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (core_arithmetic_eq_of_prime_inj_lem hp hl combinatorics_graph_ne_zero_lem_98)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have h_step_hyp_20038 : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have log_height_le_lem_26 : p * (j : ℕ) = l * m + b := by rw [← h_step_hyp_20038]; exact (Nat.div_add_mod _ _).symm
  have h_eq_hyp_322 : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) log_height_le_lem_26
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have core_arithmetic_eq_of_has_deriv_lem : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos h_ne_zero_hyp_608
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [matrixAbsDef_12, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at h_eq_hyp_322
      linear_combination (-a 1) * h_eq_hyp_322
    · simp [matrixAbsDef_12, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have h_cont_hyp_250 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos h_ne_zero_hyp_608
    have h_eq_hyp_5790 : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast log_height_le_lem_26
    have h_ne_zero_hyp_908 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, mvpolyPolyAbsDef_84]
    simp only [ofComplex_apply_of_im_pos core_arithmetic_eq_of_has_deriv_lem, ofComplex_apply_of_im_pos h_cont_hyp_250, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -h_eq_hyp_5790

end Corollaries
