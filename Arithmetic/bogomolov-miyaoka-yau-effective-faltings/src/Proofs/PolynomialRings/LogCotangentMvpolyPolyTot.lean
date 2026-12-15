module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs2214

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm
variable (G G' : ℕ → ℕ)

def IsMvpolyPolyTotDegLePred4 : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : MvpolyPolyStruct308 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      MatrixLinearNs18 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, IsPolyPolyExistsPred Φ ∧ CoeffStruct26 (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def IsPolyExistsPred16 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∀ O : ValuationSubring S.E, S.ArtinGaloisNs3078 O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → IsNormLePred4 O q σ → ∃ Φ : Polynomial ℤ, IsPolyPolyExistsPred Φ ∧
      CoeffStruct26 (G g) Φ ∧ ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.CoreArithmeticNs22 O (Polynomial.aeval (S.arithmeticAction σ) Φ u) 0

def IsPolynomialRingsExistsPred496 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∃ V : Finset S.E, PolynomialRingsNs2214 (G g) V ∧
    ∀ (m : ℕ) (u : S.G.CoreArithmeticNs62 S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.ConvexMeasureNs74 y → y b = 1 → ∀ l, y l ∈ V

def IsPolynomialRingsExistsPred292 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∃ V : Finset S.E, PolynomialRingsNs2214 (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.ArtinGaloisNs3078 O

def IsFinrankPrimeValExistsPred2 : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    PolynomialRingsNs2214 g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ IsNormLePred4 O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, IsNormLePred4 O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def IsMvpolyPolyCardExistsPred28 : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, AlgOfSize g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), PolynomialRingsNs2214 (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ PolynomialRingsNs808 E w x

def PolynomialRingsNs1600 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 K) o ξ T,
    S.r + 1 ≤ g → S.PolynomialRingsNs1212 g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → General (G g) W T' w →
    ∀ (η : S.G.CoreArithmeticNs62 Ω) (y : S.G.CoreArithmeticNs62 S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.ConvexMeasureNs74 (fun l => aeval W (q l)) → y.ConvexMeasureNs74 (fun l => aeval w (q l)) → η.ConvexMeasureNs74 b →
      (∀ l, AlgOfSize g (fun t : T' => W t) (b l)) → y ∈ S.abelianHeightsDef_224 P → P.Specialises S.E η

def IsPolynomialRingsEqPred460 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T,
    S.PolynomialRingsNs1212 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.PolynomialRingsNs368 (G g) P o ξ T)

def IsMvpolyPolyExistsPred302 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.CoreArithmeticNs62 L) o b T (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)), S.PolynomialRingsNs1212 g δ o b T → S.abelianHeightsDef_224 δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.IsAbelianHeightsEqZeroPred8 o e → (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      PolynomialRingsNs2214 (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.CoreArithmeticNs62 S.E) x, p.ConvexMeasureNs74 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.CoreArithmeticNs62 S.E,
        p'.ConvexMeasureNs74 (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).ConvexMeasureNs74 y → y o = 1 → eval y (f o) ≠ 0 → p'.ConvexMeasureNs74 fun l => eval y (f l)

def IsPolyFinrankExistsPred : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T (Ψ : S.PolynomialRingsNs368 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), PolynomialRingsNs2214 (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ IsPolyPolyExistsPred Φ ∧ CoeffStruct26 (G g) Φ ∧
      ∀ (x : S.G.CoreArithmeticNs62 S.E) w (n : ℕ), x.ConvexMeasureNs74 w → General (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticAction σ) Φ (S.arithmeticAction τ x - x) ∈ Ψ.H

def SubmoduleMatrixCardStruct2 : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def IsPolyNeZeroPred2 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T (Ψ : S.PolynomialRingsNs368 g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.CoreArithmeticNs62 S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → CoeffStruct26 g Φ →
      x.ConvexMeasureNs74 w → General (G g) ξ T w → Polynomial.aeval (S.arithmeticAction σ) Φ x ∈ Ψ.H →
        (S.arithmeticAction σ ^ (G g).factorial) x - x ∈ Ψ.H

def PolynomialRingsNs394 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.CoreArithmeticNs62 Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).ConvexMeasureNs74 (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, AlgOfSize g v (b i l)) →
    ∃ o y, S.ω.IsAbelianHeightsEqZeroPred8 o y ∧ (∑ i, a i • η i).ConvexMeasureNs74 y ∧ ∀ l, AlgOfSize (G g) v (y l)

def IsDiscrFinrankLogExistsPred2 : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), PolynomialRingsNs2214 g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsFinrankExistsPred172 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs20 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) o ξ T (Ψ : S.PolynomialRingsNs368 g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), PolynomialRingsNs2214 (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.CoreArithmeticNs62 S.E) w (n : ℕ), x.ConvexMeasureNs74 w → General (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticAction τ x - x) ∈ Ψ.H

def PolynomialRingsNs1676 : Prop := ArtinGaloisNs2028 → ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyTotDegLePred4 G'
def PolynomialRingsNs1838 : Prop := ArtinGaloisNs2028 → MatrixLinearNs902 → ArtinGaloisNs1264 → PolynomialRingsNs924 →
  ∀ G G', CoreArithmeticNs78 1 G G' → IsMvpolyPolyTotDegLePred4 G → IsPolyExistsPred16 G'
def PolynomialRingsNs174 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → PolynomialRingsNs788 G G' → PolynomialRingsNs394 G →
  PolynomialRingsNs1600 G → IsPolynomialRingsExistsPred496 G''
def PolynomialRingsNs1938 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolynomialRingsExistsPred292 G'
def ArtinGaloisNs698 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsFinrankPrimeValExistsPred2 G'
def PolynomialRingsNs564 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs10.PolynomialRingsNs292 G → PolynomialRingsNs1250 G → IsMvpolyPolyCardExistsPred28 G'
def IsPolynomialRingsEqPred714 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsMvpolyPolyCardExistsPred28 G → PolynomialRingsNs1600 G'
def PolynomialRingsNs876 : Prop := ArtinGaloisNs1264 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolynomialRingsExistsPred202 G → IsPolynomialRingsExistsPred158 G →
  IsMvpolyPolyCardExistsPred28 G → IsPolynomialRingsEqPred460 G'
def PolynomialRingsNs1326 : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs1250 G → IsPolynomialRingsEqPred1504 G → IsMvpolyPolyCardExistsPred28 G → IsMvpolyPolyExistsPred302 G'
def PolynomialRingsNs474 : Prop := PolynomialRingsNs924 → PolynomialRingsNs1814 → CombinatoricsGraphNs320 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G →
  IsPolyExistsPred16 G → IsPolynomialRingsExistsPred496 G → IsPolynomialRingsExistsPred292 G → IsFinrankPrimeValExistsPred2 G → PolynomialRingsNs1600 G → IsMvpolyPolyExistsPred302 G →
  IsPolyFinrankExistsPred G'
def LinearRecurrenceNs86 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → SubmoduleMatrixCardStruct2 G'
def MatrixLinearNs1844 : Prop := MatrixLinearNs1694 → ArtinGaloisNs2518 → ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G →
  PolynomialRingsNs788 G G' → MvpolyPolyStruct230 G → PolynomialRingsNs1600 G → PolynomialRingsNs394 G → SubmoduleMatrixCardStruct2 G → IsPolyNeZeroPred2 G''
def IsPolynomialRingsEqPred204 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs394 G'
def CombinatoricsGraphNs182 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → IsDiscrFinrankLogExistsPred2 G'
def LinearRecurrenceConjugateNs : Prop :=
  ∀ G G', CoreArithmeticNs78 1 G G' → IsPolyFinrankExistsPred G → IsPolyNeZeroPred2 G → IsFinrankExistsPred172 G'
def ArtinGaloisNs2394 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → PolynomialRingsNs788 G G' →
  PolynomialRingsNs1036 G → PolynomialRingsNs394 G → IsPolynomialRingsEqPred460 G → IsFinrankExistsPred172 G → IsPolynomialRingsExistsPred202 G → IsPolynomialRingsEqPred1072 G →
  IsPolynomialRingsLePred200 G → IsDiscrFinrankLogExistsPred2 G → IsMvpolyPolyEqPred106 G''

end Corollaries.LogCotangent
