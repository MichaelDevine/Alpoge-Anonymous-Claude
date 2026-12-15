import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.ArtinGalois.ArtinGaloisNs1034Hom
import Proofs.PolynomialRings.ArtinGaloisNs2964LinearRecurrence
import Proofs.PolynomialRings.BSubmoduleMem284
import Proofs.CoreArithmetic.CoreArithmeticUnitPart49
set_option autoImplicit false
open MvPolynomial IntermediateField ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open Fintype (card)
noncomputable section
namespace MatrixLinearNs2212.K

theorem artin_galois_eq_lem_3714 (ids : IsArtinGaloisMemPred30) : IsInfPlaceExistsPred6 := by
  intro K σ κ _ _ _ _ g hc a b hs core_arithmetic_eq_lem_15176
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := ArtinGaloisNs1034.MatrixLinearStruct10 (k := ArtinGaloisStruct462) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 (U c g)) (U c g) := fun c _ => .coreArithmeticDef_56 (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 _)
  have matrixLinearDef_936 := core_arithmetic_le_lem_1462 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := core_arithmetic_le_lem_5758 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := core_arithmetic_le_lem_1444
  have coreArithmeticDef_2204 : g + 65536 ≤ U 41 g := core_arithmetic_le_lem_4548 40 g
  have artin_galois_eq_lem_10278 := PolynomialRingsNs1172.core_arithmetic_le_lem_3080 20 (U 41 g)
  have sz : ∀ l, MatrixLinearNs466 y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (core_arithmetic_le_lem_1462 1 g)) sub l (ArtinGaloisNs2964.artin_galois_iff_lem_194.2 (al l))
    rwa [core_arithmetic_le_lem_4544] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, Bounded2 (PolynomialRingsNs1172.T 20 (PolynomialRingsNs1172.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    PolynomialRingsNs1172.B.polynomial_rings_eq_lem_776 K τ κ (PolynomialRingsNs1172.T 20 (U 41 g)) y (fun l => b l / a i) ⟨ArtinGaloisNs1034.absDef_76 ind, by omega, fun l =>
      ((ArtinGaloisNs2964.mvpoly_poly_exists_of_ideal_prime_lem K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), ArtinGaloisNs1034.mvpoly_poly_eq_lem_126 (by omega) _,
        ArtinGaloisNs1034.mvpoly_poly_eq_lem_126 (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => ArtinGaloisNs1034.log_eventually_lem_8 O (core_arithmetic_eq_lem_15176 O (ArtinGaloisNs1034.matrix_linear_mem_lem_1994 (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have artin_galois_eq_lem_1364 : PolynomialRingsNs1172.T 20 (PolynomialRingsNs1172.T 20 (U 41 g)) ≤ U 43 g := core_arithmetic_le_lem_3872 (c := 42) (core_arithmetic_le_lem_3872 (c := 41) le_rfl)
  have artin_galois_eq_lem_4184 : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := core_arithmetic_le_lem_5758 43 5 (.mul .abelian_heights_le_lem_14 (.core_arithmetic_eq_lem_178 (.pow (j := 0) .abelian_heights_le_lem_14 (x 43))))
  have matrix_linear_eq_lem_266 : U 44 g ≤ U 90 g := core_arithmetic_le_lem_1444
  have matrix_linear_eq_lem_11610 : U 44 g ≤ U 91 g := core_arithmetic_le_lem_1444
  have MatrixLinearNs996 := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, MatrixLinearNs996, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := ArtinGaloisNs1034.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := ArtinGaloisNs1034.spec (k := ArtinGaloisStruct462) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos artin_galois_eq_lem_1364), q R r2, matrix_linear_le_lem_238⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := abs_exists_of_inf_place_lem (b := β) ha witt_subspace_ne_zero_lem_70 0 0 _ MatrixLinearNs996 (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m artin_galois_eq_lem_4184
  have l1 := Real.log_natCast_nonneg N
  have sqrtNormIntegralDef := Real.log_le_self (Nat.cast_nonneg N)
  have core_arithmetic_le_lem_1308 : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast artin_galois_eq_lem_4184.trans matrix_linear_eq_lem_11610
  have core_arithmetic_le_lem_2090 := witt_subspace_le_lem_930 β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end MatrixLinearNs2212.K
