import Proofs.ArtinGalois.PolynomialRingsNs1172FinrankExistsPred26
import Proofs.ArtinGalois.KComplexAnalytic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)

def MvpolyPolyIdealStruct74 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ PolynomialRingsNs1172.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)), 2 ≤ T → PolynomialRingsLemmasNs S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι ArtinGaloisStruct462)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), Top S z → polyIdealPrimeDef ArtinGaloisStruct462 z ∈ Ps) ∧ ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def MvpolyPolyCardStruct18 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ PolynomialRingsNs1172.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (q : κ → MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ CoreArithmeticNs146 (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ ArtinGaloisStruct462, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def MvpolyPolyCardStruct56 : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ PolynomialRingsNs1172.Q.T 20 (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z → ∃ r : MvPolynomial ι ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → ArtinGaloisStruct462, ArtinGaloisNs2186 S a → eval a r ≠ 0 → polyIdealPrimeDef ArtinGaloisStruct462 z ≤ polyIdealPrimeDef ArtinGaloisStruct462 a
def MvpolyPolyCardStruct30 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ PolynomialRingsNs1172.Q.T 20 (Fintype.card ι + Fintype.card κ), ∀ (T : ℕ) (S : Set (MvPolynomial ι ArtinGaloisStruct462)) (Ω : Type) [Field Ω]
  [Algebra ArtinGaloisStruct462 Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι ArtinGaloisStruct462), 2 ≤ T → PolynomialRingsLemmasNs S T → Top S z →
  (∀ i, WittSubspaceNs1056 ArtinGaloisStruct462 (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ ArtinGaloisStruct462, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      CoreArithmeticNs1650 ArtinGaloisStruct462 (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def IsNcardAbsExistsPred44 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → CoreArithmeticNs146 ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)}.encard ≤ (T ^ c : ℕ)
def IsTotDegExistsPred : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)), 2 ≤ T → PolynomialRingsLemmasNs S T → ∃ q q' : PolynomialRingsNs244 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → ArtinGaloisStruct462, ArtinGaloisNs2186 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), CoreArithmeticNs146 ξ ∧ CoreArithmeticNs146 η ∧
      ArtinGaloisNs2186 S (Sum.elim ξ η) ∧ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b)
def IsArtinGaloisExistsPred248 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Φ : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField ArtinGaloisStruct462 Ω), 2 ≤ T → PolynomialRingsLemmasNs S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (arithmeticAction Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, WittSubspaceNs1056 ArtinGaloisStruct462 ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (arithmeticAction Φ η))) → (∃ l, ¬ WittSubspaceNs1056 ArtinGaloisStruct462 ξ (arithmeticAction Φ η l)) → Φ.d ≤ T ^ c
def IsFinrankExistsPred42 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 20 N, ∀ (T : ℕ) (S : Set (BinaryPolynomial N)) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  PolynomialRingsLemmasNs S T → Top S (Sum.elim ξ η) → CoreArithmeticNs146 ξ → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p a) ∧
      finrank ArtinGaloisStruct462 (MatrixLinearNs2108 ArtinGaloisStruct462 ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def IsMvpolyPolySumExistsPred14 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 20 N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i
def IsFinrankTotDegExistsPred : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 40 N, ∀ E p₀ D θ (μ : ArtinGaloisNs2264 E p₀ D θ) [FiniteDimensional ℚ E]
  (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (ξ η : Fin N → Ω) (R : ℕ) (H β₀ : ℝ) (cc : μ.X → ArtinGaloisStruct462) ψ B,
  2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → finrank ℚ E ≤ R → 1 ≤ H → H ≤ θ * R → CoreArithmeticNs146 ξ → ConvexMeasureDynNs E R ψ B → aeval η B ≠ 0 →
  ArtinGaloisNs1940 ξ η (Φ.d ^ c) (fun a b => CoreArithmeticNs3798 Φ H a ∧ CoreArithmeticNs3798 Φ' H b ∧ μ.artinGaloisDef_44 cc ψ a b ≤ β₀) → ∃ q : BinaryPolynomial N, q.totalDegree ≤ Φ.d ^ c ∧
    aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 →
      CoreArithmeticNs3798 Φ H a → CoreArithmeticNs3798 Φ' H b → μ.artinGaloisDef_44 cc ψ a b ≤ β₀ + 1 / R
def IsTotDegExistsPred10 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 40 N, ∀ (S : Set (BinaryPolynomial N)) (Φ Φ' : PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N) (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω]
  (ξ η : Fin N → Ω) (R : ℕ) (U h₀ : ℝ), 2 ≤ R → R ^ c ≤ Φ.d → Φ'.d = Φ.d → 1 ≤ U → 0 ≤ h₀ → PolynomialRingsLemmasNs S R → Top S (Sum.elim ξ η) →
  CoreArithmeticNs146 ξ → (∀ l, WittSubspaceNs1056 ArtinGaloisStruct462 ξ (η l)) →
  ArtinGaloisNs1940 ξ η (Φ.d ^ c) (fun a b => WittSubspaceNs282 Φ U a ∧ WittSubspaceNs282 Φ' U b ∧ computable_eq_lem_34 (arithmeticAction Φ a) ≤ U ∧ ∀ l, log_height_finrank_eq_lem (arithmeticAction Φ' b l) ≤ h₀) →
  ∃ q : BinaryPolynomial N, q.totalDegree ≤ Φ.d ^ c ∧ aeval (Sum.elim ξ η) q ≠ 0 ∧ ∀ a b,
    polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim ξ η) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim a b) → eval (Sum.elim a b) q ≠ 0 → WittSubspaceNs282 Φ U a → WittSubspaceNs282 Φ' U b →
      ∀ l, log_height_finrank_eq_lem (arithmeticAction Φ' b l) ≤ (1 + 1 / R) * h₀ + R ^ c * (U + computable_eq_lem_34 (arithmeticAction Φ a))
def IsArtinGaloisExistsPred576 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : ArtinGaloisNs82 K N e) (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → GeneralPosition (e ^ c) X → ∀ σ g, Lift σ f g → ∀ a, den g a ≠ 0 →
    e * computable_eq_lem_34 a ≤ computable_eq_lem_34 (arithmeticAction g a) + e ^ c * U
def IsMvpolyPolyTotDegExistsPred20 : Prop := ∀ N, ∃ c ≤ PolynomialRingsNs1172.Q.T 40 N, ∀ (K : Type) [Field K] [NumberField K] (e : ℕ) (f : ArtinGaloisNs82 K N e) (X Y : Set (ArtinGaloisStruct14 K N)) (U : ℝ),
  2 ≤ e → 1 ≤ U → f.PolynomialRingsNs4 X Y → AbelianHeightsNs112 U X → AbelianHeightsNs112 U Y → GeneralPosition (e ^ c) X → ∃ (n m : ℕ) (A : Fin n → MvPolynomial (Fin N) K),
    n ≤ e ^ c ∧ m ≤ e ^ c ∧ (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ e ^ c) ∧ ∀ σ g, Lift σ f g →
      CoreArithmeticNs82 g (e ^ c) (fun i => map σ (A i)) m ∧ ∀ (a : Fin N → K) (t : K), t • artinGaloisDef_8 a ∈ X → ∀ i,
        log_height_finrank_eq_lem (absMeasurableDef g (map σ (A i)) m (σ ∘ a)) ≤ e ^ c * U
def IsTotDegExistsPred14 : Prop := ∀ N c₀, ∃ L k : ℕ, L + k ≤ PolynomialRingsNs1172.Q.T (105 + 20 * N) (N + c₀) ∧ ∀ W, k ≤ W → ∀ w : ConvexMeasureNs1968 N L W c₀ (W ^ k), ∃ (q q' : PolynomialRingsNs244 N) (G : Fin N → PolynomialRingsNs244 N), q ≠ 0 ∧
  q' ≠ 0 ∧ q.totalDegree ≤ W ^ k ∧ q'.totalDegree ≤ W ^ k ∧ (∀ l, (G l).totalDegree ≤ W ^ k) ∧
    ∀ a b, w.Dg a b → eval a q ≠ 0 → eval b q' ≠ 0 → ∀ l, eval a q * b l = eval a (G l)
end ArtinGaloisNs2890.K
