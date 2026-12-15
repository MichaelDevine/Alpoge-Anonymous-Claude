module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyPred158
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.AbelianHeights.LangLogHeightFinrank
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

def PolynomialRingsNs54 (G : ℕ → ℕ) : Prop :=
  PolynomialRingsNs10.CoreArithmeticNs134 G ∧ Field.PolynomialRingsNs2248 ∧ Field.IsMvpolyPolyExistsPred206 G ∧ Field.IsPolynomialRingsExistsPred480 G ∧ Field.IsSumExistsPred92 G ∧
    IsSumLePred28 G ∧ Lang.AbelianHeightsNs158 G ∧ Lang.IsMvpolyPolyLogHeightExistsPred46 G ∧ CoreArithmeticNs3310.AbelianHeightsPointNs4 G

namespace MatrixLinearNs708
variable (S : MatrixLinearNs708)

def PolynomialRingsNs1340 (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, PolynomialRingsNs1504 g θ S.ρ S.ω ∧ S.G.IsMvpolyPolyPropPred236 g θ

def PolynomialRingsNs1212 (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.CoreArithmeticNs62 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.IsAbelianHeightsEqZeroPred8 o b ∧ δ.ConvexMeasureNs74 b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, AlgOfSize g (fun t : T => b t) (b l)

structure PolynomialRingsNs1844 (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  mvpolyPolyCardDef_18 : S.ω.IsAbelianHeightsEqZeroPred8 o ξ
  convex_measure_prop_lem_1812 : P.ConvexMeasureNs74 ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, AlgOfSize g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, QuotOfSize g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  prop_fld_114 : ∀ i b, Exceptional g (fun _ : Unit => lam i b) ∧
    QuotOfSize g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, MatrixLinearNs836 (fun D : Derivation S.E Ω Ω => S.artinGaloisDef_1510 D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.artinGaloisDef_1510 D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.artinGaloisDef_1510 D P = fun b => algebraMap S.E Ω (v b)

end MatrixLinearNs708

variable (G G' : ℕ → ℕ)

def PolynomialRingsNs788 : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ PolynomialRingsNs808 E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, AlgOfSize m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def IsPolyCoeffNatDegNeZeroPred4 : Prop :=
  ∀ (E : ArtinGaloisNs758) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, AlgOfSize g E.y (R.coeff i)) → R.eval x = 0 → AlgOfSize (G g) E.y x

def PolynomialRingsNs1250 : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, AlgOfSize g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, AlgOfSize (G g') u (w' l)) ∧
        PolynomialRingsNs808 C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def PolynomialRingsNs1036 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.IsMvpolyPolyEqZeroPred o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (h_step_hyp_11688 : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.PolynomialRingsNs1212 (G g) Z h_eq_hyp_7248 h_step_hyp_11688 T₀ ∧ S.abelianHeightsDef_224 Z = Set.univ

def IsPolynomialRingsExistsPred202 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.PolynomialRingsNs1212 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.PolynomialRingsNs1844 (G g) θ P o ξ C)

def IsPolynomialRingsExistsPred158 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C),
    ∃ (Q : S.G.CoreArithmeticNs62 C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.CoreArithmeticNs62 S.E)) (δ : S.G.CoreArithmeticNs62 Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.IsAbelianHeightsEqZeroPred8 o η ∧ Q.ConvexMeasureNs74 η ∧ (∀ l, AlgOfSize (G g) Γ.u (η l)) ∧ PolynomialRingsNs808 C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.abelianHeightsDef_224 δ = H ∧ H ≤ S.artinGaloisDef_1462 P ∧
      S.PolynomialRingsNs1212 (G g) δ o' b T

def IsPolynomialRingsEqPred1504 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ → S.abelianHeightsDef_224 Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.CoreArithmeticNs62 L) o b T,
    S.PolynomialRingsNs1212 g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.CoreArithmeticNs62 K₁),
      (∀ l, PolynomialRingsNs1488 (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.CoreArithmeticNs62 M) x,
        X.ConvexMeasureNs74 x → x h_eq_hyp_7248 = 1 →
        (∀ (η : S.G.CoreArithmeticNs62 M) y, κ.Specialises S.E η → δ.Specialises S.E (X - η) → η.ConvexMeasureNs74 y → y h_eq_hyp_7248 = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.CoreArithmeticNs62 M) (y : Fin (S.r + 1) → M),
          κ.Specialises S.E η ∧ δ.Specialises S.E (X - η) ∧ η.ConvexMeasureNs74 y ∧ y h_eq_hyp_7248 = 1)

def IsMvpolyPolyExistsPred80 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ → S.abelianHeightsDef_224 Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, Bounded2 g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.CoreArithmeticNs62 S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).ConvexMeasureNs74 (y j) ∧ ∀ l, Exceptional (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.CoreArithmeticNs62 M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.arithmeticAction τ (s j))).ConvexMeasureNs74 x ∧ x h_eq_hyp_7248 = 1 ∧ aeval x q ≠ 0

def IsPolynomialRingsEqPred1072 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.CoreArithmeticNs62 K₀) (h_eq_hyp_7248 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.PolynomialRingsNs1212 g Z h_eq_hyp_7248 ζ T₀ → S.abelianHeightsDef_224 Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.CoreArithmeticNs62 Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.PolynomialRingsNs1844 g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o' j) (y j) ∧ (∀ l, AlgOfSize (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value_2 b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → IntegralAt S.ω.Λ O ξ →
        ∃ j, IntegralAt S.ω.Λ O fun l => algebraMap C Ω (y j l)

def IsFinPlacePropPred2 {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def ArtinGaloisBoundsNs4 : Prop :=
  ∀ (E : ArtinGaloisNs758) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.ConvexMeasureNs1988 g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → IntegralAt Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), Bounded2 (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), Specialises ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → IsFinPlacePropPred2 Λ w (fun l => x (none, l)) →
          ∃ j, IsFinPlacePropPred2 Λ w fun l => x (some j, l)

def IsPolynomialRingsLePred200 : Prop :=
  ∀ (S : MatrixLinearNs708) (g : ℕ) (θ : S.k), S.PolynomialRingsNs1340 g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, AlgOfSize g u (y i)) →
    (∀ i, Exceptional g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_2 b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, MatrixLinearNs836 w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, Bounded2 (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, IsFinPlacePropPred2 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def IsPolynomialRingsEqPred550 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs788 G G'
def PolynomialRingsNs330 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolyCoeffNatDegNeZeroPred4 G'
def ArtinGaloisNs1558 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs1250 G'
def IsPolynomialRingsEqPred1412 : Prop := ArtinGaloisNs1264 → ∀ G G', CoreArithmeticNs3170 G → PolynomialRingsNs788 G G' → PolynomialRingsNs1036 G'
def ArtinGaloisNs1502 : Prop := MvpolyPolyStruct258 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolynomialRingsExistsPred202 G'
def PolynomialRingsNs1062 : Prop :=
  MatrixLinearNs1926 → MatrixLinearNs1694 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs1250 G → IsPolynomialRingsExistsPred158 G'
def ArtinGaloisNs2158 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs1250 G → IsPolynomialRingsEqPred1504 G'
def ArtinGaloisNs594 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → PolynomialRingsNs1250 G → IsMvpolyPolyExistsPred80 G'
def ArtinGaloisNs2970 : Prop := MatrixLinearNs1694 → MatrixLinearNs2324 → ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolyCoeffNatDegNeZeroPred4 G → IsPolynomialRingsExistsPred158 G →
  IsPolynomialRingsEqPred1504 G → IsMvpolyPolyExistsPred80 G → IsPolynomialRingsEqPred1072 G'
def IsPolynomialRingsEqPred332 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → ArtinGaloisBoundsNs4 G'
def ArtinGaloisNs2802 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → PolynomialRingsNs54 G → IsPolynomialRingsLePred200 G'
def PolynomialRingsNs1982 : Prop := ∀ G G' G'', CoreArithmeticNs78 1 G G' → CoreArithmeticNs78 1 G' G'' → PolynomialRingsNs54 G → PolynomialRingsNs788 G G' →
  PolynomialRingsNs1036 G → IsPolynomialRingsExistsPred202 G → IsPolynomialRingsExistsPred158 G → IsPolynomialRingsEqPred1072 G → ArtinGaloisBoundsNs4 G → IsPolynomialRingsLePred200 G →
  CosetListWith G'' (wittSubspaceDef_390 G'')

end Corollaries.LogCotangent
