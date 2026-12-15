module
public import Proofs.AbelianHeights.CombinatoricsGraphNs610DataMvpolyPolyNat

@[expose] public section

noncomputable section
namespace Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
open NumberField Height Real Module Polynomial IntermediateField Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeightsRootsNs Corollaries.Curves

def IsMatrixLinearEqPred1534 (P : ℚ[X][X]) (J : ℝ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J ∧ P.evalEval z.1 z.2 = 0

def IsCardLePred62 (Q : ℚ[X][X] → Prop) (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (K : Type) [Field K] [Algebra ℚ K]
  (P : ℚ[X][X]) (x y : K) (T : Finset (ℚ × ℚ)), 0 ≤ J → MatrixLinearNs232 ℚ K → 1 ≤ genus ℚ K → IsModel P x y → DegreeLe P n →
    P.IsPrimitive → Q P → IsMatrixLinearEqPred1534 P J T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

def CombinatoricsGraphFieldNs8 (G : ℕ → ℕ) : Prop := IsCardLePred62 (fun _ => True) G

def IsInjCardProdExistsPred {k : Type} [Field k] (S : k → Prop) (d n : ℕ) (T : Finset (ℚ × ℚ)) : Prop :=
  ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℚ), ArtinGaloisSpreadNs8 S d n A B ∧ ArtinGaloisSpreadNs8 S d n A' B ∧
    (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z.1 ∉ E →
      B.eval (z.1 : k) ≠ 0 ∧ (A'.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k)) ^ 2 =
        ∏ a, (A.evalEval (z.1 : k) (z.2 : k) / B.eval (z.1 : k) - e a)

def ArtinGaloisStruct536 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (s : K), MatrixLinearNs232 ℚ K → ℚ⟮s⟯ = ⊤ → genus ℚ K = 0

def CombinatoricsGraphNs114 : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (n : ℕ) (J : ℝ)
  (T : Finset (ℚ × ℚ)), P.Monic → IsModel P x y → genus ℚ K = 1 → DegreeLe P n → P.evalEval x₀ y₀ = 0 →
    (derivative P).evalEval x₀ y₀ ≠ 0 → IsMatrixLinearEqPred1534 P J T →
      IsInjCardProdExistsPred (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def CombinatoricsGraphNs74 (G : ℕ → ℕ) : Prop := ∀ (d n : ℕ) (J : ℝ) (T : Finset (ℚ × ℚ)), d ≤ n → 1 ≤ J →
  (∀ z ∈ T, logHeight₁ z.1 ≤ J ∧ logHeight₁ z.2 ≤ J) → IsInjCardProdExistsPred (k := AlgebraicClosure ℚ) (fun _ => True) d n T →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), FinrankCoeffTotDegStruct (G n) (G n * J) F ∧
      IsInjCardProdExistsPred (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def CoreArithmeticNs3862 : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : ℚ × ℚ | P.evalEval z.1 z.2 = 0 ∧ H.evalEval (z.1 : k) (z.2 : k) = 0}.encard ≤ (16 * n ^ 3 : ℕ)

def CombinatoricsGraphNs292 (G : ℕ → ℕ) : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (ℚ × ℚ)) (F : Type) [Field F]
  [NumberField F], 1 ≤ J → P.Monic → Irreducible P → DegreeLe P n → IsMatrixLinearEqPred1534 P J T → FinrankCoeffTotDegStruct n J F →
    IsInjCardProdExistsPred (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure WittSubspaceNs1034 : Prop where
  line : FinrankSubmoduleStruct4 → ArtinGaloisStruct536
  model : PolynomialRingsNs486 → ArtinGaloisNs2918 → ArtinGaloisNs1942 → MatrixLinearNs638 → ArtinGaloisStruct536 → CombinatoricsGraphNs114
  convex_measure_prop_lem_1778 : ∀ G G', Lift G G' → CombinatoricsGraphNs908 G → CombinatoricsGraphNs74 G'
  common : CoreArithmeticNs3862
  combinatorics_graph_prop_lem_72 : CoreArithmeticNs3862 → FinrankStruct154 → ∀ G G', Lift G G' → IsLogHeightCardNeZeroPred G → CombinatoricsGraphNs292 G'
  monic : CombinatoricsGraphNs114 → CoreArithmeticNs3862 → ∀ G G', Lift G G' → IsFinrankNcardAbsEqZeroPred G → CombinatoricsGraphNs74 G → CombinatoricsGraphNs292 G →
    IsCardLePred62 Monic G'
  wittSubspaceDef_454 : ∀ G G', Lift G G' → IsCardLePred62 Monic G → CombinatoricsGraphFieldNs8 G'

theorem WittSubspaceNs1034.IsValAbsExistsPred6 (s : WittSubspaceNs1034) (schemes_curves_prop_lem_330 : FinrankSubmoduleStruct4) (branch : PolynomialRingsNs486) (combinatoricsGraphDef_72 : ArtinGaloisNs2918)
    (polynomial_rings_eq_lem_5214 : ArtinGaloisNs1942) (fraction : MatrixLinearNs638) (meet : FinrankStruct154) {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) (zero : CombinatoricsGraphNs908 G)
    (count : IsLogHeightCardNeZeroPred G) (high : CoreArithmeticNs3494 G IsFinrankNcardAbsEqZeroPred) : CoreArithmeticNs3494 (jump^[3] G) CombinatoricsGraphFieldNs8 := by
  have up : ∀ i {G'}, (∀ b, jump^[i + 1] G b ≤ G' b) → Lift (jump^[i] G) G' := fun i _ hG => CoreArithmeticNs78.lift (i := 0)
    ⟨h.abs_le_lem_2052 i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump]; exact hG b⟩
  have u₁ := up 0 (h.core_arithmetic_le_lem_2706 1 0)
  exact fun _ hG => s.wittSubspaceDef_454 _ _ (up 2 hG) (s.monic (s.model branch combinatoricsGraphDef_72 polynomial_rings_eq_lem_5214 fraction (s.line schemes_curves_prop_lem_330))
    s.common _ _ (up 1 (h.core_arithmetic_le_lem_2706 2 0)) (high _ (h.core_arithmetic_le_lem_2706 0 1)) (s.convex_measure_prop_lem_1778 _ _ u₁ zero)
      (s.combinatorics_graph_prop_lem_72 s.common meet _ _ u₁ count))

end Corollaries.CombinatoricsGraphNs610.WittSubspaceNs60
