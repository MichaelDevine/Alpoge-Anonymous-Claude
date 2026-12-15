import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378Part2
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092Part3

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def CoreArithmeticValuesNs {r n : ℕ} (S : Set (ConvexMeasureNs106 (primeDef_54 r n))) : Prop :=
  ∀ v ∈ S, ∀ u : ConvexMeasureNs106 (primeDef_54 r n), u.1.1 = v.1.1 → u.1.2 ≤ v.1.2 → u ∈ S

def SchemesCurvesNs516 {K : Type} [Field K] {r n : ℕ} (J : Ideal (CoreArithmeticNs16 K (primeDef_54 r n)))
    (S : Set (ConvexMeasureNs106 (primeDef_54 r n))) : Prop :=
  ∃ R ∈ J, R ≠ 0 ∧ R ∈ supported K S

def IsIdealPrimePropPred (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}
    (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n))) (θ : ℝ)
    (F : CoreArithmeticNs16 K (primeDef_54 r n)) : Prop := ∀ I, deg_ne_lem p 1 I ≤ θ → D p K I F ∈ q

def IsPrimeSuppMemPred2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (ConvexMeasureNs106 (primeDef_54 r n))), CoreArithmeticValuesNs S →
    ∀ I, ∀ F ∈ supported K S, D p K I F ∈ supported K S

def IsMvpolyPolyPrimeExistsPred42 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (S : Set (ConvexMeasureNs106 (primeDef_54 r n))), CoreArithmeticValuesNs S →
    ∃ τ : CoreArithmeticNs16 K (primeDef_54 r n) →ₐ[K] MvPolynomial {v // v ∉ S} (CoreArithmeticNs16 K (primeDef_54 r n)),
      IsConvexMeasureLtPred28 (fun v => p ^ v.1.2) (Function.Embedding.subtype (· ∉ S)) τ ∧
      ∀ Q β, (τ Q).coeff β = D p K (β.mapDomain Subtype.val) Q

def IsPrimeSuppExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] (r m : ℕ)
      (S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1))))
    (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1))) (c : ℝ) (γ δ e : ℕ), CoreArithmeticValuesNs S → Q ∈ IsSubmoduleAbsLePred p _ K 1 γ → 0 < δ → δ ≤ γ →
        γ + 1 ≤ e * δ →
    SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p c Q) S → ∃ (ρ : ℕ) (R : CoreArithmeticNs16 K (primeDef_54 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K S ∧
      R ∈ IsIdealSuppAbsExistsPred p (c + δ) Q ^ ρ ∧ R ∈ IsSubmoduleAbsLePred p _ K 1 (γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * ρ : ℕ)

def IsIdealPrimeLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n)))
      (Q R : CoreArithmeticNs16 K (primeDef_54 r n))
    (c δ : ℝ) (ρ : ℕ), 0 < ρ → IsIdealSuppAbsExistsPred p (c + δ) Q ≤ q → R ∈ IsIdealSuppAbsExistsPred p c Q ^ ρ → IsIdealPrimePropPred p q (ρ * δ) R

def MvpolyPolySuppStruct : Prop :=
  ∀ (σ A : Type) [CommRing A] [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A), ∀ a ∈ F.support,
      ∀ b ∈ G.support,
    (∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b) ∧
      ∃ c ∈ (F * G).support, weight w a + weight w b ≤ weight w c

def IsIdealPrimeIrredExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r n : ℕ) (q : Ideal (CoreArithmeticNs16 K (primeDef_54 r n)))
      (R : CoreArithmeticNs16 K (primeDef_54 r n)) (θ : ℝ),
    q.IsPrime → R ≠ 0 → R ∈ IsSubmoduleAbsLePred p _ K 1 (p * θ) → IsIdealPrimePropPred p q θ R →
    ∃ F, Irreducible F ∧ F ∣ R ∧ ∀ a ∈ F.support, IsIdealPrimePropPred p q (deg_ne_lem p 1 a / p) F

def IsPrimeIrredExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r n : ℕ)
      (F : CoreArithmeticNs16 K (primeDef_54 r n)),
    Irreducible F → ∃ v : ConvexMeasureNs106 (primeDef_54 r n), v.1.2 = 0 ∧ D p K (single v 1) F ≠ 0

def IsPrimeNcardNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
    (S : Set (ConvexMeasureNs106 (primeDef_54 r (m + 1)))) (y : ConvexMeasureNs106 (primeDef_54 r (m + 1))) (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1))) (c : ℝ)
    (γ δ e : ℕ),
    CoreArithmeticValuesNs S → y.1.2 ≠ 0 → Q ∈ IsSubmoduleAbsLePred p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
    Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p → SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p c Q) S →
        SchemesCurvesNs516 (IsIdealSuppAbsExistsPred p (c + 2 * δ) Q) (S \ {y})

def IsPrimeSuppAbsExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ)
      (Q : CoreArithmeticNs16 K (primeDef_54 r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ IsSubmoduleAbsLePred p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ →
        (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : CoreArithmeticNs16 K (primeDef_54 r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ IsIdealSuppAbsExistsPred p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧
          R ∈ IsSubmoduleAbsLePred p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

def IsMvpolyPolyPrimeExistsPred54 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : CoreArithmeticNs16 K (primeDef_54 r (m + 1)))
      (γ : ℝ), G ≠ 0 →
    G ∈ supported K {v | v.1.2 = 0} → G ∈ submoduleAbsDef_16 p _ K 1 γ →
    ∃ (I : CombinatoricsGraphNs4 (primeDef_54 r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), deg_ne_lem p 1 I ≤ r ∧ h ≠ 0 ∧
        h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ IsPolynomialRingsExistsPred102 p _ K h = D p K I G

def IsPrimeSuppAbsEqZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ)
      (R : CoreArithmeticNs16 K (primeDef_54 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ IsSubmoduleAbsLePred p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ submoduleDef_36 _ K (wittDef_82 p K ω) 1 θ) → R = 0

def polynomialRingsDef_672 {d n : ℕ} (l : Fin d) (v : ConvexMeasureNs106 (primeDef_54 1 n)) : ConvexMeasureNs106 (primeDef_54 d n) := ⟨(l, v.1.2), v.2⟩

def IsPrimeSuppCoeffExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : CombinatoricsGraphNs4 (primeDef_54 d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : CoreArithmeticNs16 K (primeDef_54 d n) →ₗ[K] CoreArithmeticNs16 K (primeDef_54 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (polynomialRingsDef_672 l) I)) ∧
      ∀ (Q : CoreArithmeticNs16 K (primeDef_54 d n)) (z : ℤ), c (mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (Pi.single l z)) Q) =
          mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K fun _ => z) (c Q)

def IsPrimeEqPred70 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p],
    IsMvpolyPolyPrimeExistsPred14 p K

def IsPolynomialRingsEqPred60 : Prop := IsMvpolyPolyIdealExistsPred → IsMvpolyPolyPrimeExistsPred42 → IsPrimeSuppExistsPred
def IsPolynomialRingsEqPred738 : Prop := MvpolyPolySuppStruct → IsIdealPrimeIrredExistsPred
def IsPolynomialRingsEqPred310 : Prop := IsPrimeSuppMemPred2 → MvpolyPolySuppStruct2 → MvpolyPolyIdealStruct170 → MvpolyPolySuppStruct →
    IsPrimeSuppExistsPred →
  IsIdealPrimeLePred → IsIdealPrimeIrredExistsPred → IsPrimeIrredExistsPred → IsPrimeNcardNeZeroPred
def IsPolynomialRingsEqPred214 : Prop := IsPrimeSuppExistsPred → IsPrimeNcardNeZeroPred → IsPrimeSuppAbsExistsPred
def IsPolynomialRingsEqPred264 : Prop := IsPrimeSuppAbsExistsPred → IsIdealPrimeLePred → IsPrimeSuppAbsEqZeroPred → IsPrimeEqZeroPred14 1
def IsPolynomialRingsEqPred456 : Prop := IsPrimeSuppCoeffExistsPred → IsPrimeEqZeroPred14 1 → ∀ d, IsPrimeEqZeroPred14 d
def IsPolynomialRingsEqPred952 : Prop := (∀ d, IsPrimeEqZeroPred14 d) → IsMvpolyPolyPrimeLePred4 abelianHeightsDef_770
def IsPolynomialRingsEqPred1534 : Prop := IsPrimeSuppAbsExistsPred → IsMvpolyPolyIdealExistsPred164 → IsMvpolyPolyPrimeExistsPred54 → IsPrimeEqPred70
def IsPolynomialRingsEqPred1396 : Prop := IsPrimeEqPred70 → PolynomialRingsNs1714
def IsPolynomialRingsEqPred1568 : Prop := PolynomialRingsNs1714 → MatrixLinearNs2590
def IsDetEqPred : Prop := MatrixLinearNs2590 → IsMvpolyPolyCardExistsPred34 E.CoreArithmeticNs156.coreArithmeticDef_32 E.CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960

theorem polynomial_rings_prop_of_det_lem_2 (dep : MvpolyPolyCardStruct72) (matrix_linear_prop_lem_2132 : PolynomialRingsNs292) (rem : MvpolyPolyIdealStruct142)
    (wt : IsMvpolyPolyIdealExistsPred146)
    (dvd : MvpolyPolySuppStruct2) (two : MvpolyPolyIdealStruct170) (mon : IsPolynomialRingsEqPred268) (det : IsPolynomialRingsEqPred358)
    (red : ArtinGaloisNs2312)
    (core_arithmetic_eq_lem_482 : IsPolynomialRingsEqPred1556) (deriv_sum_eq_of_coeff_lem : IsPrimeSuppMemPred2) (h_step_hyp_41658 : IsMvpolyPolyPrimeExistsPred42) (pow : IsPolynomialRingsEqPred60)
    (h_step_hyp_62628 : IsIdealPrimeLePred)
    (ext : MvpolyPolySuppStruct) (h_step_hyp_54556 : IsPolynomialRingsEqPred738) (matrix_eq_lem_630 : IsPrimeIrredExistsPred) (h_step_hyp_17080 : IsPolynomialRingsEqPred310)
    (polynomial_rings_eq_lem_776 : IsPolynomialRingsEqPred214)
    (low : IsMvpolyPolyPrimeExistsPred54) (mvpolyPolyDef_976 : IsPrimeSuppAbsEqZeroPred) (prod_eq_of_matrix_sum_lem : IsPrimeSuppCoeffExistsPred) (g₁ : IsPolynomialRingsEqPred264) (tac_step_4 : IsPolynomialRingsEqPred456)
    (core_arithmetic_prop_lem_1410 : IsPolynomialRingsEqPred952)
    (mvpoly_poly_eq_lem_1066 : IsPolynomialRingsEqPred1534) (el : IsPolynomialRingsEqPred1396) (cc : IsPolynomialRingsEqPred1568) (mvpolyPolyDef_574 : IsDetEqPred) :
    IsMvpolyPolyPrimeLePred4 abelianHeightsDef_770 ∧ PolynomialRingsNs1714 ∧ MatrixLinearNs2590 ∧ IsMvpolyPolyCardExistsPred34 E.CoreArithmeticNs156.coreArithmeticDef_32 E.CoreArithmeticNs156.coreArithmeticDef_260 mvpolyPolyDef_960 ∧ ∀ d,
        IsPrimeEqZeroPred14 d :=
  have hp := pow (det rem wt dvd (mon dep matrix_linear_prop_lem_2132)) h_step_hyp_41658
  have hz := polynomial_rings_eq_lem_776 hp (h_step_hyp_17080 deriv_sum_eq_of_coeff_lem dvd two ext hp h_step_hyp_62628 (h_step_hyp_54556 ext) matrix_eq_lem_630)
  have he := el (mvpoly_poly_eq_lem_1066 hz (core_arithmetic_eq_lem_482 (red dep matrix_linear_prop_lem_2132)) low)
  ⟨core_arithmetic_prop_lem_1410 (tac_step_4 prod_eq_of_matrix_sum_lem (g₁ hz h_step_hyp_62628 mvpolyPolyDef_976)), he, cc he, mvpolyPolyDef_574 (cc he), tac_step_4 prod_eq_of_matrix_sum_lem (g₁ hz h_step_hyp_62628 mvpolyPolyDef_976)⟩

end Arithmetic2.PolynomialRingsNs1992
