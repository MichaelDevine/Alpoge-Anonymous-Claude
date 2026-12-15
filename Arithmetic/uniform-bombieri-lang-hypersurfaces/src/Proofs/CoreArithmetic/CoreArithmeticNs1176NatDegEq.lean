module

public import Proofs.MatrixLinear.CoreArithmeticNs1176CoeffEq756
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176Sum8
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1176AlgebraProd118
public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticDvd
public import Proofs.CombinatoricsGraph.ModularFormPolyCoeffLe
public import Proofs.CoreArithmetic.ModularFormCoreArithmetic28

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace CoreArithmeticNs1176

variable {l : ℕ}

theorem nat_deg_eq_of_prime_lem_2 (hl : l.Prime) :
    (cardSumProdDef l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := prod_mem_of_prime_lem_30 hl
  obtain ⟨IsPolyCoeffNatDegLePred6, hcoeff⟩ := coeff_nat_deg_le_lem_126
    (P := (cardSumProdDef l).map (Int.castRingHom ℂ))
    (fun τ ↦ (prod_mem_lem_66 l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm IsPolyCoeffNatDegLePred6 (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem core_arithmetic_eq_of_prime_lem_72 (hl : l.Prime) :
    (cardSumProdDef l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := prod_mem_of_prime_lem_30 hl
  obtain ⟨-, hcoeff⟩ := coeff_nat_deg_le_lem_126
    (P := (cardSumProdDef l).map (Int.castRingHom ℂ))
    (fun τ ↦ (prod_mem_lem_66 l τ).symm) he
  rw [Polynomial.leadingCoeff, nat_deg_eq_of_prime_lem_2 hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem zmod_eq_of_prime_lem_94 (hl : l.Prime) :
    (cardSumProdDef l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := ideal_prod_mem_of_prime_lem hl
  set E : ℤ[X] := cardSumProdDef l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ coreArithmeticDef_1772 l, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))) +
      (discrDef_10 τ ^ l - discrDef_10 τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (discrDef_10 τ) := by
    intro τ
    rw [← prod_mem_lem_66]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ coreArithmeticDef_1772 l, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))) +
        (discrDef_10 τ ^ l - discrDef_10 τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ coreArithmeticDef_1772 l, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))) +
        (discrDef_10 τ ^ l - discrDef_10 τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, matrix_mem_lem_76]
  have hd := ModularForm.CombinatoricsGraphNs836.core_arithmetic_prop_lem_28 hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, h_mem_hyp_3946, hP⟩ := poly_coeff_le_of_ideal_lem_2 (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have h_ne_zero_hyp_1314 : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    core_arithmetic_eq_lem_9590 fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply core_arithmetic_dvd_of_ideal_prime_lem hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) h_ne_zero_hyp_1314
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact h_mem_hyp_3946 n
  have witt_subspace_eq_zero_lem_174 : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (cardSumProdDef l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using witt_subspace_eq_zero_lem_174
  exact eq_neg_of_add_eq_zero_left hsum

end CoreArithmeticNs1176
