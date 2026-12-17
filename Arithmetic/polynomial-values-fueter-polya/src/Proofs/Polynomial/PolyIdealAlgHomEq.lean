module

public import Proofs.Polynomial.PolyMatrixDetEq17
public import Proofs.Polynomial.PolyRingHomPrimeIff2
public import Proofs.Polynomial.PolyPowerSeriesIdeal3
public import Proofs.Polynomial.PolyIdealPrime
public import Proofs.Polynomial.PolyIdealAlgHomLe
public import Proofs.Complex.AlgHomComplexExp

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

variable {l : ℕ}

theorem poly_eq_of_prime_lem_2 (hl : l.Prime) :
    (polyFinsetCardDef_5 l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := complex_prod_eq_of_prime_lem hl
  obtain ⟨aux_sym_8921, hcoeff⟩ := poly_coeff_le_of_complex_lem_4
    (P := (polyFinsetCardDef_5 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (aux_sym_2636 l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm aux_sym_8921 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem eq_of_prime_lem_70 (hl : l.Prime) :
    (polyFinsetCardDef_5 l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := complex_prod_eq_of_prime_lem hl
  obtain ⟨-, hcoeff⟩ := poly_coeff_le_of_complex_lem_4
    (P := (polyFinsetCardDef_5 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (aux_sym_2636 l τ).symm) he
  rw [Polynomial.leadingCoeff, poly_eq_of_prime_lem_2 hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem zmod_eq_of_prime_lem_10 (hl : l.Prime) :
    (polyFinsetCardDef_5 l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := ideal_complex_eq_of_prime_lem hl
  set E : ℤ[X] := polyFinsetCardDef_5 l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))) +
      (aux_sym_7873 τ ^ l - aux_sym_7873 τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (aux_sym_7873 τ) := by
    intro τ
    rw [← aux_sym_2636]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))) +
        (aux_sym_7873 τ ^ l - aux_sym_7873 τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))) +
        (aux_sym_7873 τ ^ l - aux_sym_7873 τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, aux_sym_3420]
  have hd := ModularForm.AuxNs5314.aux_sym_188 hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, h_step_50880, hP⟩ := poly_coeff_le_of_ideal_lem (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have h_step_36498 : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    eq_of_poly_complex_lem_7 fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply of_ideal_prime_lem_5 hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) h_step_36498
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact h_step_50880 n
  have aux_sym_6647 : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (polyFinsetCardDef_5 l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using aux_sym_6647
  exact eq_neg_of_add_eq_zero_left hsum

end aux_sym_3002
