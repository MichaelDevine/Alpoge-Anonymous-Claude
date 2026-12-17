import Mathlib
import Proofs.Galois.GaloisIntermediateFieldMatrix
set_option autoImplicit false

namespace aux_sym_2859
open Matrix Complex

private lemma aux_eq_lem_4171 (a b : ℝ) : aux_sym_2758 (a + b) = aux_sym_2758 a * aux_sym_2758 b := by
  simp only [aux_sym_2758, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma eq_of_matrix_lem_564 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E (x + y) z = aux_sym_165 E x z + aux_sym_165 E y z := by
  simp [aux_sym_165, add_dotProduct]

private lemma eq_of_matrix_lem_855 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    aux_sym_165 E x (y + z) = aux_sym_165 E x y + aux_sym_165 E x z := by
  simp [aux_sym_165, mulVec_add, dotProduct_add]

private lemma continuous_of_matrix_lem_5 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y : ι → ℝ) :
    Continuous fun p : ι → ℝ => aux_sym_165 E y p := by
  unfold aux_sym_165
  fun_prop

private lemma continuous_lem_102 : Continuous aux_sym_2758 := by
  unfold aux_sym_2758
  fun_prop

private lemma eq_of_complex_lem_1000 {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (y z : ι → ℝ)
    (f : (ι → ℝ) → ℂ) : aux_sym_1065 E y (aux_sym_1065 E z f) = aux_sym_2758 (aux_sym_165 E z y / 2) • aux_sym_1065 E (y + z) f := by
  funext p
  simp only [aux_sym_1065, Pi.smul_apply, smul_eq_mul, eq_of_matrix_lem_855, eq_of_matrix_lem_564]
  rw [show p + y + z = p + (y + z) by abel, ← mul_assoc, ← mul_assoc, ← aux_eq_lem_4171, ← aux_eq_lem_4171]
  congr 2
  ring

private lemma of_matrix_complex_lem_48 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) (hf : aux_sym_8435 E J f) : aux_sym_8435 E J (aux_sym_1065 E y f) where
  cont := by
    have h1 := (continuous_lem_102.comp ((continuous_of_matrix_lem_5 E y).div_const 2))
    have h2 := hf.cont.comp (continuous_id.add continuous_const : Continuous fun p : ι → ℝ => p + y)
    exact h1.mul h2
  aux_sym_6188 q w := by
    rw [eq_of_complex_lem_1000]
    have h := (hf.aux_sym_6188 (q + y) w).const_mul (aux_sym_2758 (aux_sym_165 E y q / 2))
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using h

private lemma of_complex_lem_818 {ι : Type} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ)
    (J : Matrix ι ι ℝ) (r : ℕ) (ξ : Fin r → ℂ) (f : Fin r → (ι → ℝ) → ℂ)
    (hf : ∀ i, aux_sym_8435 E J (f i)) : aux_sym_8435 E J fun p => ∑ i, ξ i * f i p where
  cont := continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).cont
  aux_sym_6188 q w := by
    have h : (fun t : ℂ => aux_sym_1065 E q (fun p => ∑ i, ξ i * f i p) (aux_sym_13 J t w) *
        exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ)) = fun t : ℂ => ∑ i, ξ i *
          (aux_sym_1065 E q (f i) (aux_sym_13 J t w) * exp ((Real.pi * ‖t‖ ^ 2 * aux_sym_1914 E J w / 2 : ℝ) : ℂ)) := by
      funext t
      simp only [aux_sym_1065, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    exact Differentiable.fun_sum fun i _ => ((hf i).aux_sym_6188 q w).const_mul _

theorem aux_lem_1878 : AuxNs76 := by
  intro ι _ _ E J
  exact ⟨eq_of_complex_lem_1000 E, fun y f hf => of_matrix_complex_lem_48 E J y f hf, fun r ξ f hf => of_complex_lem_818 E J r ξ f hf⟩

end aux_sym_2859
