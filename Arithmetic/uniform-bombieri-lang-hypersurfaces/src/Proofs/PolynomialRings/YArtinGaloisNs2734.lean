import Proofs.CoreArithmetic.WConvexMeasureEq
import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.ArtinGalois.PointBoundsUniformly

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open UniformBounds (ArtinGaloisStruct382 MatrixLinearStruct36 IsMatrixLinearEqPred334 PolynomialRingsNs2322 ArtinGaloisNs WittSubspaceNs64 CoreArithmeticNs184)
open UniformBounds.GeneralPosition (CutOutInWeight points_2)
open UniformPoints2.W (SchemesCurvesNs264)
open UniformPoints2.S (tot_deg_le_lem_72 IsMvpolyPolyCoeffNeZeroPred)
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs930 CoreArithmeticNs4008 U)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462 Irred)
def ArtinGaloisNs2734 (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ SchemesCurvesNs264 k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra ArtinGaloisStruct462 K]
def matrix_norm_sum_eq_lem (T : Set (MvPolynomial (ι ⊕ ν) ArtinGaloisStruct462)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def MatrixLinearNs2194 (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) ArtinGaloisStruct462, PolynomialRingsNs8 n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def IsPolynomialRingsEqPred1400 (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, PolynomialRingsNs8 s A) → p K ι N T κ
def CoreArithmeticNs192 : Prop := ArtinGaloisNs2734 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, MatrixLinearNs360.EffectiveForm.AlgOfSize g (x ∘ T) (x b)) → GeneralType ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → polyIdealPrimeDef ℚ x ≤ polyIdealPrimeDef ℚ y →
    MatrixLinearNs360.EffectiveForm.Exceptional C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def CoreArithmeticNs1734 : Prop := ArtinGaloisNs2734 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype σ] (w : σ → K), CoreArithmeticNs930 g w → GeneralType ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (range w)) → adjoin ArtinGaloisStruct462 (range w) ≠ ⊥ →
  ∃ P ∉ polyIdealPrimeDef ArtinGaloisStruct462 w, PolynomialRingsNs8 C P ∧ ∀ y : σ → ArtinGaloisStruct462, (∀ i, y i ∈ ArtinGaloisNs2964.ArtinGaloisNs220 g) → polyIdealPrimeDef ArtinGaloisStruct462 w ≤ polyIdealPrimeDef ArtinGaloisStruct462 y → eval y P = 0
def IsPolynomialRingsExistsPred142 : Prop := ∀ (K ι : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, CoreArithmeticNs930 n ξ ∧ CoreArithmeticNs4008 (G n) (polyIdealPrimeDef ArtinGaloisStruct462 ξ) t
def IsMvpolyPolyDegNeZeroPred2 : Prop := PolynomialRingsNs2322 fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → polyIdealPrimeDef k η ≤ polyIdealPrimeDef k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ tot_deg_le_lem_72 F' w' → GeneralType F' L' → GeneralType F L
def IsPolynomialRingsExistsPred126 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → ArtinGaloisNs2734 7 3 fun s C => IsPolynomialRingsEqPred1400 s fun K ι _ _ _ _ T κ => ∀ η : ι → K, CoreArithmeticNs930 s η → CoreArithmeticNs4008 C (polyIdealPrimeDef ArtinGaloisStruct462 η) κ → (∃ e, UniformBounds.GeneralPosition.Dominates e (matrix_norm_sum_eq_lem T κ)) → ∃ e, UniformBounds.GeneralPosition.Dominates e (matrix_norm_sum_eq_lem T η)
def IsSubmoduleIffPred6 : Prop := ArtinGaloisStruct382 fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => IsMvpolyPolyCoeffNeZeroPred β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ tot_deg_le_lem_72 k (w p)}
  ArtinGaloisNs k L → Irred univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, GeneralType k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def IsFinrankEqPred26 : Prop := ArtinGaloisNs2734 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra ArtinGaloisStruct462 K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → MatrixLinearNs2212.CoreArithmeticNs2824 s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ polyIdealPrimeDef K p ∧ ∀ l, MatrixLinearNs2194 C κ (p l)
def IsMvpolyPolyCoeffIffPred6 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → ArtinGaloisNs2734 7 4 fun s C => IsPolynomialRingsEqPred1400 s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ matrix_norm_sum_eq_lem T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), GeneralType K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, MatrixLinearNs2194 C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def SubmoduleMatrixStruct6 : Prop := ArtinGaloisNs2734 7 2 fun s C => PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → CoreArithmeticNs184 Ω R → WittSubspaceNs64 F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.MatrixLinearNs466 k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → GeneralType F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ GeneralType Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def IsPolynomialRingsExistsPred176 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsMvpolyPolyEqPred26 → ArtinGaloisNs2734 8 1 fun s C => IsPolynomialRingsEqPred1400 s fun K _ _ _ _ N T η => CoreArithmeticNs930 s η → (∃ e, UniformBounds.GeneralPosition.Dominates e (matrix_norm_sum_eq_lem T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ matrix_norm_sum_eq_lem T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ matrix_norm_sum_eq_lem T η) → polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim η ξ) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim η x)) ∧
    ∃ W ≤ adjoin ArtinGaloisStruct462 (range (Sum.elim η ξ)), W ≠ ⊥ ∧ GeneralType ArtinGaloisStruct462 W
def IsMvpolyPolyExistsPred76 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsMvpolyPolyEqPred26 → ArtinGaloisNs2734 19 3 fun s C => IsPolynomialRingsEqPred1400 s fun K ι _ _ _ N T η => CoreArithmeticNs930 s η → (∃ e, UniformBounds.GeneralPosition.Dominates e (matrix_norm_sum_eq_lem T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) ArtinGaloisStruct462, PolynomialRingsNs8 C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ matrix_norm_sum_eq_lem T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), polyIdealPrimeDef ArtinGaloisStruct462 η ≤ polyIdealPrimeDef ArtinGaloisStruct462 (fun i => (κ i : ArtinGaloisStruct462)) →
    (∀ i, (fun l => (x (i, l) : ArtinGaloisStruct462)) ∈ matrix_norm_sum_eq_lem T fun i => (κ i : ArtinGaloisStruct462)) → eval (fun o => ((Sum.elim κ x o : ℚ) : ArtinGaloisStruct462)) P = 0
def IsArtinGaloisLePred52 (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := ArtinGaloisNs2734 k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def IsMvpolyPolyCoeffExistsPred12 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsMvpolyPolyEqPred26 → IsArtinGaloisLePred52 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, UniformBounds.GeneralPosition.Dominates e X) → CoreArithmeticNs198 C Ω X
def IsNcardAbsExistsPred24 : Prop := ArtinGaloisNs2734 7 3 fun s C => ArtinGaloisStruct382 fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), CutOutInWeight s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, CutOutInWeight C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def IsPolynomialRingsExistsPred364 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsMvpolyPolyEqPred26 → IsArtinGaloisLePred52 21 1 fun s C Ω X => CutOutInWeight s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ points_2 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred X Z ∧ CutOutInWeight C Z ∧ ∀ e, ¬ UniformBounds.GeneralPosition.Dominates e Z
def IsPolynomialRingsEqPred130 : Prop := PolynomialRingsNs2042.IsAbsExistsPred164 → IsMvpolyPolyEqPred26 → PointBounds.Uniform2 ∧ PointBounds.Lang ∧ PointBounds.Count2
end UniformPoints2.Y
