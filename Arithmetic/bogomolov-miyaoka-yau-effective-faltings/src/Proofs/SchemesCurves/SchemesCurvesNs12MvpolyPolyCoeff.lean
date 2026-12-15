import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36
import Proofs.SchemesCurves.SmoothCurveAmple

noncomputable section
namespace Arithmetic2.SmoothCurve.SchemesCurvesNs12
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height IntermediateField Filter
open AbelianHeightsStateNs SchemesCurvesNs914 MeasureTheory

section
variable {X : Scheme.{0}} [IsIntegral X] {K L : Type} [Field K] [Field L] [Algebra K L]

def mvpolyPolyCoeffDef (q : Spec (.of L) ⟶ X) : Set L := {w | ∃ f, Value2 q f w}

def IsSchemesCurvesPropPred44 (𝒰 : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] (ℓ : (∀ k, E k) →+* L)
    (p : ∀ k, Spec (.of (E k)) ⟶ X) (q : Spec (.of L) ⟶ X) : Prop :=
  (∀ U : X.Opens, sum_eq_lem_44 q ∈ U ↔ ∀ᶠ k in 𝒰, sum_eq_lem_44 (p k) ∈ U) ∧ ∀ f w, Value2 q f (ℓ w) ↔ ∀ᶠ k in 𝒰, Value2 (p k) f (w k)

def Specialises (q : Spec (.of L) ⟶ X) (W : ValuationSubring L) (p : Spec (.of K) ⟶ X) : Prop :=
  Over K W ∧ ∀ f a, Value2 p f a → ∃ w, Value2 q f w ∧ W.valuation (w - algebraMap K L a) < 1

def SubmoduleMatrixStruct2 (Φ : SchemesCurvesNs914) (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X) : Prop :=
  q ≫ Φ.π = spec (algebraMap K L) ≫ t ∧ adjoin K (mvpolyPolyCoeffDef q) = ⊤ ∧ Algebra.Transcendental K L ∧ Φ.IsSchemesCurvesEqPred384 (sum_eq_lem_44 t)

structure SchemesCurvesStruct190 (Φ : AbelianHeightsNs544) {n : ℕ} (q : Spec (.of L) ⟶ Φ.X) (W : Fin (n + 1) → ValuationSubring L)
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) : Prop where
  generic : SubmoduleMatrixStruct2 Φ.toSchemesCurvesNs914 (p 0 ≫ Φ.π) q
  base : ∀ j, p j ≫ Φ.π = p 0 ≫ Φ.π
  injective : Function.Injective p
  mvpoly_poly_eq_lem_874 : ∀ j, Specialises q (W j) (p j)
  mem : ∀ j : Fin n, sum_eq_lem_44 (p j.succ) ∈ Set.range Φ.z

def IsMvpolyPolyPropPred48 {n : ℕ} (W : Fin n → ValuationSubring L) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K)
    (a : Fin n → K) : Prop :=
  MatrixLinearNs1476 N z G ∧ Transcendental K (z 0) ∧ ∀ j, z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap K L (a j)) < 1

def IsSchemesCurvesMemPred20 (b : Set L) (m : ℕ) (s : L) (z : L × L × K) : Prop :=
  MatrixLinearNs364 b m s z ∨ z.1 ∈ b ∧ s * (z.1 / z.2.1) ^ m ∈ b ∧ s * (z.1 / z.2.1) ^ m / z.1 ∈ b

end

def IsSchemesCurvesPropPred56 (P : ∀ (Φ : SchemesCurvesNs914) (_ : Ultrafilter ℕ) {E : ℕ → Type} [∀ k, Field (E k)] {K : Type} [Field K],
    ((∀ k, E k) →+* K) → (∀ k, Spec (.of (E k)) ⟶ Φ.X) → Prop) : Prop := ∀ (Φ : SchemesCurvesNs914) (𝒰 : Ultrafilter ℕ)
  (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K] (e : (∀ k, E k) →+* K) p, IsSurjIffPred 𝒰 e → P Φ 𝒰 e p

def IsSchemesCurvesExistsPred160 : Prop := IsSchemesCurvesPropPred56 fun _ 𝒰 _ _ _ _ e p => ∃ q, IsSchemesCurvesPropPred44 𝒰 e p q

def IsSchemesCurvesEventuallyPred2 : Prop := IsSchemesCurvesPropPred56 fun _ 𝒰 _ _ _ _ e p => ∀ p' q, IsSchemesCurvesPropPred44 𝒰 e p q → IsSchemesCurvesPropPred44 𝒰 e p' q →
  ∀ᶠ k in 𝒰, p k = p' k

def IsSchemesCurvesEqPred240 : Prop := IsSchemesCurvesPropPred56 fun Φ 𝒰 {E} _ {K} _ e p => ∀ (L : ℕ → Type) [∀ k, Field (L k)] (Ω : Type) [Field Ω]
  (ℓ : (∀ k, L k) →+* Ω) (σ : ∀ k, E k →+* L k) (ψ : K →+* Ω) q p' q', IsSurjIffPred 𝒰 ℓ →
  (∀ w, ψ (e w) = ℓ fun k => σ k (w k)) → (∀ k, q k ≫ Φ.π = spec (σ k) ≫ p k ≫ Φ.π) → IsSchemesCurvesPropPred44 𝒰 e p p' →
    IsSchemesCurvesPropPred44 𝒰 ℓ q q' → q' ≫ Φ.π = spec ψ ≫ p' ≫ Φ.π

def IsSumExistsPred46 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] (ψ : L →+* Ω), Epi (spec ψ) ∧ ∀ (X : Scheme.{0}) [IsIntegral X]
  (q : Spec (.of Ω) ⟶ X), mvpolyPolyCoeffDef q ⊆ Set.range ψ → ∃ q₀, spec ψ ≫ q₀ = q

def IsSchemesCurvesExistsPred90 : Prop := ∀ (Φ : SchemesCurvesNs914) (P : Φ.ArtinGaloisNs1844) (K L : Type) [Field K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), q ≫ Φ.π = spec (algebraMap K L) ≫ t → sum_eq_lem_44 q ∈ P.U →
    ∃ (t' : P.A →+* K) (ρ : P.B →+* L), (∀ g, IsSchemeExistsPred16 t (V := P.V) g (t' g)) ∧ (∀ a, Value2 q (P.ι a) (ρ a)) ∧
      ρ.comp (algebraMap _ _) = (algebraMap K L).comp t' ∧ adjoin K (Set.range ρ) = adjoin K (mvpolyPolyCoeffDef q)

def IsMvpolyPolyEqPred76 : Prop := ∀ (Φ : AbelianHeightsNs544) (χ : Φ.ComplexAnalyticNs64) (u : χ.B) (n N : ℕ) (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type)
  [∀ k, Field (E k)] [∀ k, CharZero (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K) (q : ∀ k, Spec (.of (L k)) ⟶ Φ.X) (W : ∀ k, Fin (n + 1) → ValuationSubring (L k))
  (p : ∀ k, Fin (n + 1) → (Spec (.of (E k)) ⟶ Φ.X)) (z : ∀ k, Fin 2 → L k) (G : ∀ k, MvPolynomial (Fin 2) (E k))
  (a : ∀ k, Fin (n + 1) → E k), IsSurjIffPred 𝒰 e → (∀ k, SchemesCurvesStruct190 Φ (q k) (W k) (p k) ∧
    IsMvpolyPolyPropPred48 (W k) N (z k) (G k) (a k) ∧ sum_eq_lem_44 (q k) ∈ Φ.X.basicOpen (U := χ.U) (χ.δ u)) →
      ∃ (L' : Type) (_ : Field L') (_ : Algebra K L') (q' : Spec (.of L') ⟶ Φ.X) (W' : _)
        (p' : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) (z' : _) (G' : MvPolynomial (Fin 2) K), SchemesCurvesStruct190 Φ q' W' p' ∧
        IsMvpolyPolyPropPred48 W' N z' G' (fun j => e fun k => a k j) ∧ (∀ m, G'.coeff m = e fun k => (G k).coeff m) ∧
          IsSchemesCurvesPropPred44 𝒰 e (fun k => p k 0) (p' 0)

def IsSchemesCurvesPropPred72 (P : ∀ (Φ : AbelianHeightsNs544) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L],
    (Spec (.of L) ⟶ Φ.X) → (Fin (n + 1) → ValuationSubring L) → (Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)) → Prop) : Prop :=
  ∀ (Φ : AbelianHeightsNs544) (n : ℕ) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of K) ⟶ Φ.X)), SchemesCurvesStruct190 Φ q W p → P Φ q W p

def IsSchemesCurvesEqPred326 : Prop := IsSchemesCurvesPropPred72 fun Φ _ {K L} _ _ _ q W p => ∀ (K' L' : Type) [Field K'] [Field L'] [Algebra K' L']
  (σ : K →+* K') (ψ : L →+* L') (W' : _ → ValuationSubring L'), ψ.comp (algebraMap K L) = (algebraMap K' L').comp σ →
  adjoin K' (Set.range ψ) = ⊤ → Algebra.Transcendental K' L' → (∀ j, Over K' (W' j) ∧ (W' j).comap ψ = W j) →
    SchemesCurvesStruct190 Φ (spec ψ ≫ q) W' fun j => spec σ ≫ p j

def IsSchemesCurvesExistsPred20 : Prop := ∀ (Φ : SchemesCurvesNs914) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L]
  (t : Spec (.of K) ⟶ Φ.T) (q : Spec (.of L) ⟶ Φ.X), SubmoduleMatrixStruct2 Φ t q →
    ∃ (φ : Φ.CoreArithmeticNs1128 K) (e : φ.C.field ≃ₐ[K] L), φ.t = t ∧ q = spec (e : φ.C.field →+* L) ≫ φ.q

def IsInjIffPred : Prop := IsSchemesCurvesEqPred202 fun {Φ E} _ _ φ => SubmoduleMatrixStruct2 Φ φ.t φ.q ∧
  (Function.Injective fun x : φ.C.CoreArithmeticNs62 => x.1 ≫ φ.i) ∧ (∀ p : Spec (.of E) ⟶ Φ.X, p ≫ Φ.π = φ.t ↔ ∃ x : φ.C.CoreArithmeticNs62,
    x.1 ≫ φ.i = p) ∧ ∀ (x : φ.C.CoreArithmeticNs62) W, Specialises φ.q W (x.1 ≫ φ.i) ↔ W.toSubring = localRing x.polynomial_rings_prop_lem_22

def CombinatoricsGraphNs26 : Prop := ∀ (F : Type) [Field F] (C C' : SmoothCurve F) (e : C'.field ≃ₐ[F] C.field), ∃ f : C.X ≅ C'.X,
  f.hom ≫ C'.hom = C.hom ∧ ∀ (x : C.CoreArithmeticNs62) (x' : C'.CoreArithmeticNs62),
    (∀ g, e g ∈ localRing x.polynomial_rings_prop_lem_22 ↔ g ∈ localRing x'.polynomial_rings_prop_lem_22) → x.1 ≫ f.hom = x'.1

def IsAbsExistsPred266 : Prop := IsSchemesCurvesPropPred72 fun Φ {n K _} _ _ _ _ W _ => Φ.InjAbsStruct n →
  {x : Spec (.of K) ⟶ Φ.X | ∃ q p, SchemesCurvesStruct190 Φ q W p ∧ p 0 = x}.Finite

def InjStruct52 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (k : Subfield K) (α : K),
  Transcendental k α → ∃ σ : ℕ → K ≃+* K, (Function.Injective fun i => σ i α) ∧ ∀ i, ∀ a ∈ k, σ i a = a

def IsArtinGaloisExistsPred110 : Prop := ∀ (K L : Type) [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  (k : Subfield K) (α : K) (N : ℕ) (z : Fin 2 → L) (G : MvPolynomial (Fin 2) K), Transcendental k α → MatrixLinearNs1476 N z G →
  Transcendental K (z 0) → (∀ m, G.coeff m ∈ k) → ∃ (σ : ℕ → K ≃+* K) (ψ : ℕ → L ≃+* L),
    (Function.Injective fun i => σ i α) ∧ ∀ i, (∀ a ∈ k, σ i a = a) ∧ ψ i (z 0) = z 0 ∧
      ∀ a, ψ i (algebraMap K L a) = algebraMap K L (σ i a)

def IsSchemesCurvesPropPred22 (Φ : AbelianHeightsNs544) {n : ℕ} {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : Fin (n + 1) → ValuationSubring L) (x : Spec (.of K) ⟶ Φ.X) : Prop := Φ.InjAbsStruct n → ∀ (k : Subfield K) N z
  (G : MvPolynomial (Fin 2) K) a, IsMvpolyPolyPropPred48 W N z G a → (∀ m, G.coeff m ∈ k) → (∀ j, a j ∈ k) →
    ∀ α ∈ mvpolyPolyCoeffDef x, IsAlgebraic k α

def IsSchemesCurvesEqPred368 : Prop := IsSchemesCurvesPropPred72 fun Φ _ {K _} _ _ _ _ W p => IsAlgClosed K → IsSchemesCurvesPropPred22 Φ W (p 0)

def IsSchemesCurvesEqPred266 : Prop := IsSchemesCurvesPropPred72 fun Φ _ _ _ _ _ _ _ W p => IsSchemesCurvesPropPred22 Φ W (p 0)

def IsMvpolyPolyLogHeightExistsPred8 (Φ : AbelianHeightsNs544) (U : Φ.X.Opens) : Prop := ∀ (n N : ℕ) (f : Φ.K), Φ.InjAbsStruct n → ∃ c : ℕ,
  ∀ (E L : Type) [Field E] [NumberField E] [Field L] [Algebra E L] (q : Spec (.of L) ⟶ Φ.X) W
    (p : Fin (n + 1) → (Spec (.of E) ⟶ Φ.X)) z (G : MvPolynomial (Fin 2) E) a α, SchemesCurvesStruct190 Φ q W p →
    IsMvpolyPolyPropPred48 W N z G a → sum_eq_lem_44 q ∈ U → Value2 (p 0) f α →
      logHeight₁ α ≤ c * (logHeightSuppCoeffDef G + ∑ j, logHeight₁ (a j) + finrank ℚ E)

def IsSchemesCurvesEqPred134 : Prop := ∀ (Φ : AbelianHeightsNs544) (χ : Φ.ComplexAnalyticNs64) (u : χ.B), IsMvpolyPolyLogHeightExistsPred8 Φ (Φ.X.basicOpen (U := χ.U) (χ.δ u))

def IsSchemesCurvesEqPred188 : Prop := ∀ Φ : AbelianHeightsNs544, IsMvpolyPolyLogHeightExistsPred8 Φ ⊤

def IsInjLtPred2 (Φ : AbelianHeightsNs544) (n N : ℕ) (P : ∀ {E : Type} [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E), φ.C.CoreArithmeticNs62 → ℝ →
    Prop) : Prop := ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (x : φ.C.CoreArithmeticNs62) (y : Fin n → φ.C.CoreArithmeticNs62) H,
  Function.Injective y → φ.i x.polynomial_rings_prop_lem_22 ∉ Set.range Φ.z → (∀ j, φ.i (y j).polynomial_rings_prop_lem_22 ∈ Set.range Φ.z) → 0 ≤ H →
    IsMvpolyPolyFinrankExistsPred60 (insert x (Set.range y)) N H → P φ x H

def IsWittSubspaceExistsPred38 : Prop := ∀ (Φ : AbelianHeightsNs544) (n N : ℕ) (f : Φ.K), Φ.InjAbsStruct n → ∃ c : ℕ,
  IsInjLtPred2 Φ n N fun {E} _ _ φ x H => ∀ α, Value2 (x.1 ≫ φ.i) f α → logHeight₁ α ≤ c * (H + finrank ℚ E)

def IsMvpolyPolyDetExistsPred : Prop := WittSubspaceStruct276 fun {A B} _ _ _ δ => IsDualising δ → ∀ (p : Ideal B) [p.IsPrime], ∀ a ∈ p,
  Algebra.FormallyUnramified A (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) → δ a ∉ p

def IsSchemesCurvesIffPred2 : Prop := ∀ Φ : AbelianHeightsNs544, IsCoreArithmeticNeZeroPred26 Φ.f ∧ IsCoreArithmeticNeZeroPred26 Φ.log_eq_lem_2 ∧
  ∀ y, Φ.f y ∈ localRing y ∧ (IsUnitAt y (Φ.f y) ↔ y ∉ Set.range Φ.z)

def IsSchemesCurvesMemPred2 : Prop := ∀ (Φ : AbelianHeightsNs544) (χ : Φ.ComplexAnalyticNs64) (a : χ.B), ∀ y ∈ χ.U, y ∈ Set.range Φ.z →
  IsUnitAt y (χ.ι a / Φ.f y) → IsUnitAt y (χ.ι (χ.δ a))

def CoreArithmeticNs154 : Prop := ∀ Φ : AbelianHeightsNs544, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.ConvexMeasureNs1584) (a : ∀ j, (P j).B),
  ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ U j ≤ (P j).U ∧ (∀ z ∈ U j, IsUnitAt z ((P j).ι (a j) / Φ.f z)) ∧
    ((∀ z ∈ U j, IsUnitAt z ((P j).ι (a j))) ∨ ∀ z ∈ U j, IsUnitAt z ((P j).ι ((P j).δ (a j))))

def IsCompactSchemeExistsPred : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (U : X.Opens) (c f : X → X.functionField) s g,
  IsCompact (U : Set X) → IsCoreArithmeticNeZeroPred26 c → IsCoreArithmeticNeZeroPred26 f →
  (∀ z ∈ U, s / c z ∈ localRing z ∧ (IsUnitAt z (s / c z) → g / f z ∈ localRing z)) →
    ∃ N > 0, ∀ z ∈ U, (s / c z) ^ N * (g / f z) ∈ localRing z

def IsSchemesCurvesExistsPred146 : Prop := ∀ (Φ : SchemesCurvesNs914) (c f : Φ.X → Φ.K) (O : Φ.X → Φ.X.Opens), IsCoreArithmeticNeZeroPred26 c → IsCoreArithmeticNeZeroPred26 f →
  IsAmple Φ.π c → (∀ y, y ∈ O y) → ∃ m > 0, ∃ (ν : ℕ) (y : Fin ν → Φ.X) (W : Fin ν → Φ.X.Opens) (V : Fin ν → Φ.T.Opens)
    (η : Fin ν → Φ.K), ⨆ i, W i = ⊤ ∧ ∀ i, W i ≤ O (y i) ∧ W i ≤ Φ.π ⁻¹ᵁ V i ∧ IsAffineOpen (V i) ∧
      (∀ z ∈ W i, IsUnitAt z (η i / c z ^ m) ∧ IsUnitAt z (f (y i) / f z)) ∧
        ∀ z, Φ.π z ∈ V i → η i / c z ^ m ∈ localRing z ∧ η i / c z ^ m * (f (y i) / f z) ∈ localRing z

def IsCardNormAbsExistsPred : Prop := ∀ (m M N : ℕ) (δ : ℝ), 0 < m → 0 < δ → ∃ c ≥ (1 : ℝ), SchemesCurvesStruct114 fun F K _ _ _ _ =>
  ∀ (σ : F →+* ℂ) (τ s : K) (H : ℝ) (Z : Finset (K × K × F)), Transcendental F τ → Z.card ≤ M →
    (∀ z ∈ Z, IsCardLePred18 τ M H z) → (∀ χ : AbelianHeightsNs2 K σ, ∃ z ∈ Z, IsSchemesCurvesMemPred20 {x | ‖χ.1 x‖ ≤ N} m s z) →
      IsNormSumIntegralEqPred σ m s τ ≤ ENNReal.ofReal (c * ∏ z ∈ Z, (max 1 ‖σ z.2.2‖⁻¹) ^ δ)

def MatrixLinearNs2612 : Prop := ∀ (E : Type) [Field E] [NumberField E] (R : Finset E) (α e : InfinitePlace E → E)
  (α' e' : FinitePlace E → E), 0 ∉ R → (∀ v, α v ≠ 0 ∧ e v ∈ R) → (∀ v, α' v ≠ 0 ∧ e' v ∈ R) → (Set.range α').Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (α v / e v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v / e' v)) ≤
      ∑ v : InfinitePlace E, v.mult * Real.log (v (α v)) + ∑ᶠ v : FinitePlace E, Real.log (v (α' v)) +
        ∑ x ∈ R, logHeight₁ x

def IsSchemesCurvesPropPred54 {E : Type} [Field E] [NumberField E] {C : SmoothCurve E} (x : C.CoreArithmeticNs62) (T : Set C.X) {n n' : ℕ}
    (a : Fin n → E) (b : Fin n' → E) (m k M : ℕ) (N : ℕ+) (H : ℝ) : Prop := ∃ (τ : C.field) (l : E)
  (Y : Set (C.field × E)) (Z : Finset (C.field × C.field × E)) (R : Finset E), IsAbelianHeightsEqPred1194 x τ ∧ l ≠ 0 ∧ Y.Finite ∧
    (∀ y ∈ Y, AbelianHeightsNs520 x T m τ y.1 y.2) ∧ Z.card ≤ M ∧ (∀ z ∈ Z, IsCardLePred18 τ M H z) ∧ 0 ∉ R ∧ ∑ e ∈ R, logHeight₁ e ≤ H ∧
    ∀ β : ℕ+ → Set E, IsAbelianHeightsPropPred28 β → ∃ y ∈ Y, (∃ e ∈ R, ∃ j, ∀ i, ∃ G ∈ β N, l * a i ^ m = G * b j ^ m * (y.2 / e) ^ k) ∧
      ∀ β' : ℕ+ → Set C.field, IsAbelianHeightsPropPred28 β' → (∀ M, Set.MapsTo (algebraMap E _) (β M) (β' M)) →
        ∃ z ∈ Z, IsSchemesCurvesMemPred20 (β' N) m y.1 z

def IsLogHeightFinrankExistsPred26 : Prop := ∀ (m k M : ℕ) (N : ℕ+), 0 < m → ∃ c : ℝ, ∀ (E : Type) [Field E] [NumberField E]
  (C : SmoothCurve E) (x : C.CoreArithmeticNs62) T (n n' : ℕ) (a : Fin n → E) (b : Fin n' → E) (H h : ℝ), a ≠ 0 → b ≠ 0 →
  IsSchemesCurvesPropPred54 x T a b m k M N H → SchemesCurvesNs96 x T m h →
    m * (logHeight a - logHeight b) ≤ k * h + (k + 1) * H + c * finrank ℚ E

def IsSchemesCurvesPropPred60 (Φ : SchemesCurvesNs914) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) {V : Φ.T.Opens} (g : Set Γ(Φ.T, V)) (m : ℕ) :
    Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.CoreArithmeticNs1128 E) (τ κ : φ.C.field) (H : ℝ), 0 ≤ H →
    φ.IsForm (κ • D E _ τ) → (∀ a ∈ g, ∀ γ, IsSchemeExistsPred16 φ.t a γ → logHeight₁ γ ≤ H) →
      ∃ Z : Finset (φ.C.field × φ.C.field × E), Z.card ≤ M ∧ (∀ z ∈ Z, IsCardLePred18 τ M H z) ∧ ∀ β (η : Φ.K) η', IsAbelianHeightsPropPred28 β →
        MatrixLinearNs102 φ.q (β N) U (S η) → Value2 φ.q (η / Φ.c (sum_eq_lem_44 φ.q) ^ m) η' →
          ∃ z ∈ Z, IsSchemesCurvesMemPred20 (β (N * N')) m (η' * κ ^ m) z

def IsSchemesCurvesLePred8 : Prop := ∀ (Φ : SchemesCurvesNs914) (P : Φ.ConvexMeasureNs1584) (U : Φ.X.Opens) (m : ℕ), U ≤ P.U →
  IsSchemesCurvesPropPred60 Φ U (fun η => insert (η / P.e ^ m) P.wittSubspaceDef_970) (V := P.V) P.g m

def IsSchemesCurvesLePred12 : Prop := ∀ (Φ : SchemesCurvesNs914) (P : Φ.ConvexMeasureNs1584) (U : Φ.X.Opens) (a : P.B) (m : ℕ), 0 < m → U ≤ P.U →
  (∀ z ∈ U, IsUnitAt z (P.ι (P.δ a))) →
    IsSchemesCurvesPropPred60 Φ U (fun η => {P.ι a, η * P.ι a ^ (m - 1) / (P.e * P.ι (P.δ a)) ^ m}) (V := P.V) P.g m

def IsSchemesCurvesExistsPred118 : Prop := ∀ Φ : AbelianHeightsNs544, ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens) (P : Fin ν → Φ.ConvexMeasureNs1584), ⨆ j, U j = ⊤ ∧
  ∀ j, IsAffineOpen (U j) ∧ ∀ m > 0, ∃ S, IsSchemesCurvesPropPred60 Φ.toSchemesCurvesNs914 (U j) S (V := (P j).V) (P j).g m ∧
    ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / (Φ.log_eq_lem_2 z ^ m * Φ.f z) ∈ localRing z → S η ⊆ localRing z

def IsFinrankExistsPred186 : Prop := ∀ (Φ : AbelianHeightsNs544) (ν ν' : ℕ) (s : Fin ν → Φ.K) (r : Fin ν' → Φ.K) (k n N₀ : ℕ),
  IsAmple Φ.π Φ.log_eq_lem_2 → Φ.InjAbsStruct n → IsPresentation Φ.log_eq_lem_2 s r k → ∃ c : ℕ, ∀ m₀, ∃ m > m₀, ∃ (M : ℕ) (N : ℕ+),
    IsInjLtPred2 Φ n N₀ fun {E} _ _ φ x H => ∀ a b, IsImage (x.1 ≫ φ.i) s a → IsImage (x.1 ≫ φ.i) r b →
      IsSchemesCurvesPropPred54 x (φ.i ⁻¹' Set.range Φ.z) a b m k M N (c * (H + finrank ℚ E))

end Arithmetic2.SmoothCurve.SchemesCurvesNs12
