import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmetic2116
import Proofs.WittSubspace.AllDegreesFormValuesMatrix172Part2
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2768
import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2322Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part4

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open E WittSubspaceNs82 WittSubspaceNs82.CoreArithmeticNs156
def polynomialRingsDef_530 (n : ℕ) : ℕ := 12000 * n * (E.CoreArithmeticNs3914.coreArithmeticDef_50 n * 530) ^ 2
def polynomialRingsDef_912 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ polynomialRingsDef_530 n
def polynomialRingsDef_330 (n a k : ℕ) : ℕ := polynomialRingsDef_912 n (2 * k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * k ^ 4))
def polynomialRingsDef_60 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (MatrixLinearNs1664.coreArithmeticDef_2322 a a n k) + 1) * MatrixLinearNs1664.coreArithmeticDef_2322 a a n k
def polynomialRingsDef_786 (n a : ℕ) : ℕ → ℕ := wittSubspaceDef_166
    (TowerConstants.coreArithmeticDef_2768 (polynomialRingsDef_60 n (polynomialRingsDef_330 n)) (3 * a))
def polynomialRingsDef_1236 (q t : ℕ) : ℕ := wittSubspaceDef_748 q (wittSubspaceDef_312 (wittSubspaceDef_768 q) q t) + 1
def polynomialRingsDef_356 (q t : ℕ) : ℕ := max (wittSubspaceDef_336 q t ^ 2 + 11) (polynomialRingsDef_1236 q t)
def polynomialRingsDef_850 (q t : ℕ) : ℕ := PolynomialRingsNs232.coreArithmeticDef_2116
    (polynomialRingsDef_786 (polynomialRingsDef_1236 q t) (polynomialRingsDef_356 q t)) q t
def polynomialRingsDef_456 (t : ℕ) : ℕ := polynomialRingsDef_850 3 (t + 1)
def polynomialRingsDef_1242 (t : ℕ) : ℕ := polynomialRingsDef_530 (polynomialRingsDef_1236 3 (t + 1))
def polynomialRingsDef_964 (t : ℕ) : ℕ := 9 * polynomialRingsDef_456 t * (polynomialRingsDef_1242 t).factorial
end Arithmetic2.AllDegreesForm.CoreArithmeticNs6

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs6
open NumberField Module
def artinGaloisDef_40 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + discrFinrankLogDef_4 F)
def PolynomialRingsStruct104 (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement.ht x ≤ (1 + ε) * AbcStatement.logarithmicRadical x + artinGaloisDef_40 E C F
def MvpolyPolyExpStruct2 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + artinGaloisDef_40 E C F ≤
        AbcStatement.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * AbcStatement.ht ((a : F) / b) ≤ IsMvpolyPolyPrimeSpectrumLtPred q G a b
def IsPolynomialRingsPropPred16 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → artinGaloisDef_40 E (B k) F ≤ J → P F ι κ n s k (B k) J
def IsCardLePred94 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : WittSubspaceNs848) (J : ℝ), T.MatrixLinearNs126 → IsWittSubspaceLePred48 T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → artinGaloisDef_40 E (B T.k) F ≤ J → IsWittPrimeExistsPred6 F T (B T.k) J

theorem polynomial_rings_le_of_finrank_log_lem (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ discrFinrankLogDef_4 F ∧
    (∀ C C' : ℕ, C ≤ C' → artinGaloisDef_40 E C F ≤ artinGaloisDef_40 E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ artinGaloisDef_40 E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + discrFinrankLogDef_4 F) ≤ artinGaloisDef_40 E C F) ∧
    ∀ C : ℕ, 0 ≤ artinGaloisDef_40 E C F := by
  have hD : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + discrFinrankLogDef_4 F) ≤
      artinGaloisDef_40 E C F := fun C c h => by
    rw [artinGaloisDef_40]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold artinGaloisDef_40
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold artinGaloisDef_40
    positivity

end Arithmetic2.AllDegreesForm.CoreArithmeticNs6
