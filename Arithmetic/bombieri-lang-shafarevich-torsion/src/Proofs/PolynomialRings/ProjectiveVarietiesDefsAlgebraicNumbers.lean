import Proofs.MatrixLinear.ProjectiveVarietiesDefsFlat
import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceNs8

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory
open Filter hiding map

namespace ProjectiveVarieties

abbrev AlgebraicNumbers : Type := AlgebraicClosure ℚ

section Defs
variable {k E : Type} [Field k] [Field E] [Algebra k E] {p : ℕ}

structure CoreArithmeticValuesNs (τ : Fin p → E) (δ : Fin p → Derivation k E E) : Prop where
  fg : (⊤ : IntermediateField k E).FG
  basis : IsTranscendenceBasis k τ
  dual : ∀ a b, δ a (τ b) = if a = b then 1 else 0

structure TensorLiouvilleNs170 (τ : Fin p → E) (δ : Fin p → Derivation k E E) {m : ℕ} (y : Fin m → E) (A : Subalgebra k E) : Prop where
  gen : A = Algebra.adjoin k (Set.range y)
  mvpoly_poly_exists_lem_126 : IsFractionRing A E
  mem : Set.range τ ⊆ Set.range y
  keep : ∀ a, ∀ x ∈ A, δ a x ∈ A

def artinGaloisDef_1432 {N n a : ℕ} {A : Type} [CommRing A] (γ : polynomialRingsDef_1168 N n a A) (l : Fin N) (S : Fin n → Fin N) : CombinatoricsGraphNs8 N A :=
  γ l fun _ => Fin.cons l S

def Regular2 {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Derivation k E E) (g : E) : Prop :=
  ∀ O : ValuationSubring E, Over k O →
    ∃ u : ι → E, (∀ i, u i ∈ O) ∧ O.valuation g ≤ O.valuation (Matrix.of fun a b => D a (u b)).det

structure PolynomialRingsStruct304 {N n a r m : ℕ} {J L : Type} [Field L] [Algebra k L] [Algebra E L] (b κ : ℕ) (τ : Fin p → E)
    (y : Fin m → E) (G : J → CombinatoricsGraphNs8 N E) (γ : polynomialRingsDef_1168 N n a E) (l : Fin N) (S : Fin n → Fin N) (x : Fin r → Fin N → L)
    (D : Fin p ⊕ Fin r × Fin n → Derivation k L L) (ω : L) : Prop where
  fg : (⊤ : IntermediateField E L).FG
  on : ∀ i, ArtinGaloisNs2186 (gen G) (algebraMap E L) (x i) ∧ x i l = 1
  basis : IsTranscendenceBasis E fun q : Fin r × Fin n => x q.1 (S q.2)
  dual : ∀ u v, D u (Sum.elim (fun i => algebraMap E L (τ i)) (fun q => x q.1 (S q.2)) v) = if u = v then 1 else 0
  ne : ω ≠ 0
  reg : ∀ i, Regular2 D (ω * algebraMap E L (mvpoly_poly_eq_lem y i) ^ κ)
  int : ∀ (O : ValuationSubring L) (l' : Fin r → Fin N), Over k O → (∀ i, algebraMap E L (y i) ∈ O) →
    (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) → ω ^ a * ∏ i, aeval (x i) (artinGaloisDef_1432 γ l S) / x i (l' i) ^ b ∈ O

end Defs

def IsPolynomialRingsPropPred44 (Q : ∀ (s N _n _d _a _b p : ℕ) (E : Type) [Field E] [Algebra AlgebraicNumbers E] (_ : Fin p → E)
    (_ : Fin p → Derivation AlgebraicNumbers E E) (_ : PolynomialRingsNs1434 s N E), Prop) : Prop :=
  ∀ (s N n d a b p : ℕ) (E : Type) [Field E] [Algebra AlgebraicNumbers E] (τ : Fin p → E) (δ : Fin p → Derivation AlgebraicNumbers E E)
    (F : PolynomialRingsNs1434 s N E), 0 < a → 0 < b → CoreArithmeticValuesNs τ δ → ComplexAnalyticNs74 n d a b F →
    (∀ (D : Derivation AlgebraicNumbers E E) Y, mvpolyPolySuppDef_76 D F = derivSumMatrixDef Y F → D = 0) → Q s N n d a b p E τ δ F

def MatrixLinearAlgebraNs2 : Prop := IsPolynomialRingsPropPred44 fun s N n d a b p E _ _ τ δ F => ∀ (m e κ : ℕ) (y : Fin m → E) (A : Subalgebra AlgebraicNumbers E)
  (G₀ : CoreArithmeticNs30 s N d → CombinatoricsGraphNs8 N A) (γ₀ : polynomialRingsDef_1168 N n a A), TensorLiouvilleNs170 τ δ y A → complexAnalyticDef_134 (A.val : A →+* E) G₀ = mvpoly_poly_log_height_le_lem_8 d F →
  WittSubspaceNs614 n a b e (gen G₀) γ₀ →
    ∃ (r : ℕ) (L : Type) (_ : Field L) (_ : Algebra AlgebraicNumbers L) (_ : Algebra E L) (_ : IsScalarTower AlgebraicNumbers E L) (l : Fin N)
      (S : Fin n → Fin N) (x : Fin r → Fin N → L) (D : Fin p ⊕ Fin r × Fin n → Derivation AlgebraicNumbers L L) (ω : L),
      PolynomialRingsStruct304 b κ τ y (mvpoly_poly_log_height_le_lem_8 d F) (fun l S => map (A.val : A →+* E) (γ₀ l S)) l S x D ω

def SchemesCurvesNs112 : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E)
  (δ : Fin p → Derivation k E E) (T : Set E), CoreArithmeticValuesNs τ δ → T.Finite →
  (∃ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), TensorLiouvilleNs170 τ δ y A ∧ T ⊆ Set.range y) ∧
    ∀ (m : ℕ) (y : Fin m → E) (A : Subalgebra k E), TensorLiouvilleNs170 τ δ y A → ∃ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E),
      Δ ≠ 0 ∧ TensorLiouvilleNs170 τ δ (Fin.cons (aeval τ Δ)⁻¹ y : Fin (m + 1) → E) A' ∧ T ⊆ A'

def IsPolynomialRingsNeZeroPred6 : Prop := ∀ (N n a b e d : ℕ) (k A L J : Type) [CommRing k] [CommRing A] [Field L] [Algebra k L]
  [Fintype J] (φ : A →+* L) (G : J → CombinatoricsGraphNs8 N A) (γ : polynomialRingsDef_1168 N n a A) (l : Fin N) (S : Fin n → Fin N) (x : Fin N → L)
  (D : Fin n → Derivation k L L), (∀ j, (G j).IsHomogeneous d) → WittSubspaceNs614 n a b e (gen G) γ → ArtinGaloisNs2186 (gen G) φ x →
  x l = 1 → (∀ i c, D i (φ c) = 0) → (∀ i j, D i (x (S j)) = if i = j then 1 else 0) → eval₂ φ x (artinGaloisDef_1432 γ l S) ≠ 0 ∧
    (∀ D' : Derivation k L L, (∀ c, D' (φ c) = 0) → (∀ j, D' (x (S j)) = 0) → ∀ i, D' (x i) = 0) ∧
    ∀ l' S', x l' ≠ 0 → eval₂ φ ((x l')⁻¹ • x) (artinGaloisDef_1432 γ l' S') * x l' ^ b =
      eval₂ φ x (artinGaloisDef_1432 γ l S) * (Matrix.of fun i j => D i (x (S' j) / x l')).det ^ a

def IsPolynomialRingsIffPred42 : Prop := ∀ (N n a b e d : ℕ) (A O J : Type) [CommRing A] [CommRing O] [IsLocalRing O] [Fintype J]
  (φ : A →+* O) (G : J → CombinatoricsGraphNs8 N A) (γ : polynomialRingsDef_1168 N n a A) (l : Fin N) (x : Fin N → O), (∀ j, (G j).IsHomogeneous d) →
  WittSubspaceNs614 n a b e (gen G) γ → x l = 1 → (∀ j, eval₂ φ x (G j) = 0) →
    ∃ (S : Fin n → Fin N) (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N), IsUnit (eval₂ φ x (artinGaloisDef_1432 γ l S)) ∧
      IsUnit (eval₂ φ x (mvpolyPolyMvpolyDef G ι κ)) ∧ ∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S

def PolynomialRingsStruct264 : Prop := ∀ (k B : Type) [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
  [Algebra.Smooth k B],
  IsIntegrallyClosed B

def ValStruct42 : Prop := ∀ (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Field K]
  [Algebra B K] [IsFractionRing B K] (q : K), (∀ O : ValuationSubring K, IsDiscreteValuationRing O →
    (∀ z, z ∈ O ↔ ∃ u v : B, O.valuation (algebraMap B K v) = 1 ∧ z * algebraMap B K v = algebraMap B K u) → q ∈ O) →
      q ∈ (algebraMap B K).range

def polynomialRingsDef_680 (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (z : Fin N → L) (b : Fin N) :
    Subalgebra E L := Algebra.adjoin E (Set.range fun i => z i / z b)

def ArtinGaloisNs1996 {E L J : Type} [Field E] [Field L] [Algebra E L] {N : ℕ} (G : J → CombinatoricsGraphNs8 N E) (z : Fin N → L) : Prop :=
  z ≠ 0 ∧ ∀ (f : CombinatoricsGraphNs8 N E) (k : ℕ), f.IsHomogeneous k → (IsSaturated (gen G) f ↔ aeval z f = 0)

def IsPolynomialRingsNeZeroPred34 : Prop := ∀ (N c d : ℕ) (E L J : Type) [Field E] [Field L] [Algebra E L] [Fintype J] (G : J → CombinatoricsGraphNs8 N E)
  (z : Fin N → L) (b : Fin N), (∀ j, (G j).IsHomogeneous d) → IdealStruct78 c G → ArtinGaloisNs1996 G z → z b ≠ 0 →
    Algebra.Smooth E (polynomialRingsDef_680 E z b)

def IsPolynomialRingsExistsPred162 : Prop := ∀ (N n : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (z : Fin (N + 1) → L),
  Algebra.trdeg E L = n → (∀ b, z b ≠ 0 ∧ IsFractionRing (polynomialRingsDef_680 E z b) L ∧ Algebra.Smooth E (polynomialRingsDef_680 E z b)) →
    ∃ (d q : ℕ) (G : Fin q → CombinatoricsGraphNs8 (N + 1) E), IsMatrixLinearExistsPred82 n d 0 0 G ∧ ArtinGaloisNs1996 G z

def IsPolynomialRingsExistsPred216 : Prop := ∀ (N r : ℕ) (E L : Type) [Field E] [CharZero E] [Field L] [Algebra E L] (x : Fin r → Fin N → L),
  (⊤ : IntermediateField E L).FG → (∀ i, x i ≠ 0) → ∃ (N' : ℕ) (z : Fin (N' + 1) → L), ∀ b, z b ≠ 0 ∧
    IsFractionRing (polynomialRingsDef_680 E z b) L ∧ Algebra.Smooth E (polynomialRingsDef_680 E z b) ∧
      ∀ i, ∃ l, x i l ≠ 0 ∧ ∀ j, x i j / x i l ∈ polynomialRingsDef_680 E z b

def WittSubspaceVanishingNs2 : Prop := ∀ (N c : ℕ) (A E J : Type) [CommRing A] [IsDomain A] [Field E] [Fintype J] (ι : A →+* E)
  (G : J → CombinatoricsGraphNs8 N A) (f : CombinatoricsGraphNs8 N A), Function.Injective ι → IdealStruct78 c G → IsSaturated (gen (complexAnalyticDef_134 ι G)) (map ι f) →
    ∀ (k : Type) [Field k] (φ : A →+* k) x, ArtinGaloisNs2186 (gen G) φ x → eval₂ φ x f = 0

structure PolynomialRingsStruct258 {σ : WittSubspaceNs8} {k E L J' : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] {a p : ℕ}
    (b : ℕ) (G' : J' → CombinatoricsGraphNs8 σ.N' E) (P : ConvexMeasureNs1584 σ E) (γ : polynomialRingsDef_1168 σ.N σ.n a E) (l : Fin σ.N) (S : Fin σ.n → Fin σ.N)
    (x : Fin σ.r → Fin σ.N → L) (D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L) (ω : L) (z : Fin σ.N' → L) :
    Prop where
  lin_indep_exists_lem : IsMatrixLinearExistsPred82 (σ.r * σ.n) σ.d' 0 0 G'
  generic : ArtinGaloisNs1996 G' z
  top : IntermediateField.adjoin E {w | ∃ i j, w = z i / z j} = ⊤
  pos : 0 < σ.e
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  cover : ∀ (K : Type) [Field K] (φ : E →+* K) w, ArtinGaloisNs2186 (gen G') φ w → ∃ β, eval₂ φ w (P.h β) ≠ 0
  val : ∀ β, aeval z (P.h β) ≠ 0 ∧ (∀ i, P.IsConvexMeasureExistsPred2 (algebraMap E L) β z i = (x i (σ.l β i))⁻¹ • x i) ∧
    aeval z (P.u β) / aeval z (P.h β) * (Matrix.of fun u v : Fin σ.r × Fin σ.n =>
      D (.inr u) (P.IsConvexMeasureExistsPred2 (algebraMap E L) β z v.1 (σ.S β v.1 v.2))).det = ω ∧
    (aeval z (P.u β) / aeval z (P.h β)) ^ a * ∏ i, aeval (P.IsConvexMeasureExistsPred2 (algebraMap E L) β z i) (artinGaloisDef_1432 γ (σ.l β i) (σ.S β i)) =
      ω ^ a * ∏ i, aeval (x i) (artinGaloisDef_1432 γ l S) / x i (σ.l β i) ^ b

def IsPolynomialRingsPropPred20 (Q : ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    (N n _d a _b r m p _κ : ℕ) (_ : Fin p → E) (_ : Fin m → E) (_ : J → CombinatoricsGraphNs8 N E) (_ : polynomialRingsDef_1168 N n a E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin r → Fin N → L) (_ : Fin p ⊕ Fin r × Fin n → Derivation k L L) (_ : L), Prop) : Prop :=
  ∀ (k E L J : Type) [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] [Fintype J] (N n d a b e r m p κ : ℕ) (τ : Fin p → E) (δ : Fin p → Derivation k E E)
    (y : Fin m → E) (A : Subalgebra k E) (G : J → CombinatoricsGraphNs8 N E) (G₀ : J → CombinatoricsGraphNs8 N A) (γ : polynomialRingsDef_1168 N n a E) (γ₀ : polynomialRingsDef_1168 N n a A) l S
    (x : Fin r → Fin N → L) D ω, 0 < a → CoreArithmeticValuesNs τ δ → TensorLiouvilleNs170 τ δ y A → complexAnalyticDef_134 (A.val : A →+* E) G₀ = G →
    (∀ l S, map (A.val : A →+* E) (γ₀ l S) = γ l S) → (∀ j, (G j).IsHomogeneous d) → WittSubspaceNs614 n a b e (gen G₀) γ₀ →
    PolynomialRingsStruct304 b κ τ y G γ l S x D ω → Q k E L J N n d a b r m p κ τ y G γ l S x D ω

def IsPolynomialRingsExistsPred354 : Prop := IsPolynomialRingsPropPred20 fun _ E L _ _ _ _ _ _ _ _ N n d _ b r _ _ _ _ _ _ γ l₀ S₀ x D ω =>
  ∃ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → CombinatoricsGraphNs8 N' E) (P : ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
    (z : Fin N' → L), PolynomialRingsStruct258 b G' P γ l₀ S₀ x D ω z

def IsConvexMeasurePropPred30 (Q : ∀ (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (σ : WittSubspaceNs8) (m p _κ : ℕ)
    (_ : Fin p → A) (_ : Fin m → A) (_ : J → CombinatoricsGraphNs8 σ.N A) (_ : J' → CombinatoricsGraphNs8 σ.N' A) (_ : ConvexMeasureNs1584 σ A), Prop) : Prop :=
  IsPolynomialRingsPropPred20 fun k E L J _ _ _ _ _ _ _ N n d _ b r m p κ τ y G γ l₀ S₀ x D ω =>
    ∀ (N' d' q e q' : ℕ) (l : _) (S : _) (G' : Fin q' → CombinatoricsGraphNs8 N' E) (P : ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ E)
      (z : Fin N' → L), PolynomialRingsStruct258 b G' P γ l₀ S₀ x D ω z → ∃ T : Set E, T.Finite ∧ ∀ (A : Subalgebra k E)
      (τ₁ : Fin p → A) (y₁ : Fin m → A) (G₁ : J → CombinatoricsGraphNs8 N A) (val_fld_2232 : Fin q' → CombinatoricsGraphNs8 N' A)
      (P₁ : ConvexMeasureNs1584 ⟨N, n, d, N', d', r, q, e, l, S⟩ A), A.FG → T ⊆ A → (∀ i, (τ₁ i : E) = τ i) → (∀ i, (y₁ i : E) = y i) →
      complexAnalyticDef_134 (A.val : A →+* E) G₁ = G → complexAnalyticDef_134 (A.val : A →+* E) val_fld_2232 = G' → P₁.complexAnalyticDef_134 (A.val : A →+* E) = P →
        Q k A J (Fin q') _ m p κ τ₁ y₁ G₁ val_fld_2232 P₁

section Props
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : WittSubspaceNs8} {m p : ℕ}

def IsPolynomialRingsExistsPred188 (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) : Prop := ∀ φ : A →ₐ[k] ℂ, ∃ x β w, ArtinGaloisNs2186 (gen G') (φ : A →+* ℂ) x ∧
  (∀ a, w a ∈ tangent_2 (gen G') (φ : A →+* ℂ) x) ∧ P.sum_eq_lem_32 (φ : A →+* ℂ) β x w ≠ 0

def IsMatrixDetNormExistsPred12 (y : Fin m → A) (G : J → CombinatoricsGraphNs8 σ.N A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) : Prop := ∃ (B : ℝ) (c : ℕ),
  ∀ (φ : A →ₐ[k] ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∀ x, ArtinGaloisNs2186 (gen G') (φ : A →+* ℂ) x → ∀ β,
    eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0 → ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
      (∀ i, (∀ a, w i a ∈ tangent_2 (gen G) (φ : A →+* ℂ) (P.IsConvexMeasureExistsPred2 (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
        ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.IsConvexMeasureExistsPred2 (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)) →
      ‖eval₂ (φ : A →+* ℂ) x (P.u β) / eval₂ (φ : A →+* ℂ) x (P.h β) *
        ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ B * R ^ c

variable {k} in
def IsDiffOnDiffMemPred (τ : Fin p → A) (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) : Prop :=
  IsOpen U ∧ (∀ a, AnalyticOnNhd ℂ (fun w => Φ w a) U) ∧ ∀ w ∈ U, ∀ i, Φ w (τ i) = w i

def IsMeasurableEventuallyPred (κ : ℕ) (τ : Fin p → A) (y : Fin m → A) (G' : J' → CombinatoricsGraphNs8 σ.N' A) (P : ConvexMeasureNs1584 σ A) : Prop := ∃ B : NNReal,
  ∀ (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ) (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
    (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q), IsDiffOnDiffMemPred τ U Φ →
    (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧
      eval₂ (Φ z.1 : A →+* ℂ) (x i z) (P.h (β i)) ≠ 0 ∧ (∀ᶠ z' in 𝓝 z, ArtinGaloisNs2186 (gen G') (Φ z'.1 : A →+* ℂ) (x i z')) ∧
      ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) →
    ∑' i, ∫⁻ z in D i, ‖P.sum_eq_lem_32 (Φ z.1 : A →+* ℂ) (β i) (x i z) fun a => fderiv ℂ (x i) z (0, Pi.single a 1)‖ₑ ^ 2 *
      ENNReal.ofReal ((1 + ∑ j, ‖Φ z.1 (y j)‖ ^ 2) ^ κ) ≤ B

end Props

def IsPolynomialRingsEqPred1438 : Prop := IsConvexMeasurePropPred30 fun _ _ _ _ _ _ _ _ σ _ _ _ _ _ G G' P => IsMatrixLinearExistsPred82 (σ.r * σ.n) σ.d' 0 0 G' ∧ ConvexMeasureStruct14 G G' P

def IsPolynomialRingsEqPred1092 : Prop := IsConvexMeasurePropPred30 fun k _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' P => IsPolynomialRingsExistsPred188 k G' P

def IsPolynomialRingsEqPred698 : Prop := IsConvexMeasurePropPred30 fun k _ _ _ _ _ _ _ _ _ _ _ _ y G G' P => IsMatrixDetNormExistsPred12 k y G G' P

def IsPolynomialRingsEqPred1470 : Prop := IsConvexMeasurePropPred30 fun k _ _ _ _ _ _ _ _ _ _ κ τ y _ G' P => IsMeasurableEventuallyPred k κ τ y G' P

def WittSubspaceNs360 : Prop := ∀ (k L ι : Type) [Field k] [Field L] [Algebra k L] [Fintype ι] (S : Finset L) (T : ι → Finset L),
  (∀ O : ValuationSubring L, Over k O → (S : Set L) ⊆ O → ∃ i, (T i : Set L) ⊆ O) →
  ∃ (c : Finset k) (e : ℕ) (h : Finset L), ∀ (B : Subalgebra k L) (K : Type) [Field K] (φ : B →+* K)
    (v : AbsoluteValue K ℝ) (R : ℝ), (h : Set L) ⊆ B → 1 ≤ R → (∀ x ∈ c, v (φ (algebraMap k B x)) ≤ R) →
    (∀ x : B, (x : L) ∈ S → v (φ x) ≤ R) → (∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ e * R ^ e) ∧
      (IsNonarchimedean v → ∃ i, ∀ x : B, (x : L) ∈ T i → v (φ x) ≤ R ^ e)

def ConvexMeasureNs706 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ → Set (ι → ℂ)) (u : ℕ → (ι → ℂ) → ι → ℂ)
  (V : Set (ι → ℂ)) (m : ℕ), (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, AnalyticAt ℂ (u i) z ∧ u i z ∈ V) →
  (∀ w, {q : ℕ × (ι → ℂ) | q.2 ∈ D q.1 ∧ u q.1 q.2 = w}.encard ≤ m) →
    ∑' i, ∫⁻ z in D i, ‖(Matrix.of fun a b => fderiv ℂ (u i) z (Pi.single a 1) b).det‖ₑ ^ 2 ≤ m * volume V

def ArtinGaloisNs1422 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : (ι → ℂ) → ι → ℂ) (Δ : MvPolynomial ι ℂ), Δ ≠ 0 →
  volume {z | AnalyticAt ℂ u z ∧ (Matrix.of fun a b => fderiv ℂ u z (Pi.single a 1) b).det ≠ 0 ∧ eval (u z) Δ = 0} = 0

def MvpolyPolyNcardStruct : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → Regular2 D (g : L) →
  g ≠ 0 → ∃ (Δ : MvPolynomial ι k) (q m : ℕ) (u : Fin q → ι → B) (a : Fin q → B) (R : ℝ), Δ ≠ 0 ∧
    (∀ h (w : ι → ℂ), {φ : B →ₐ[k] ℂ | φ (aeval z Δ) ≠ 0 ∧ ∀ i, φ (u h i) / φ (aeval z Δ) = w i}.encard ≤ m) ∧
    ∀ φ : B →ₐ[k] ℂ, φ (aeval z Δ) ≠ 0 →
      (∃ h, ‖φ (a h) / φ (aeval z Δ)‖ ≤ R ∧ ∀ i, ‖φ (u h i) / φ (aeval z Δ)‖ ≤ R) ∧
      ∀ (h) (v : ι → B →ₗ[k] ℂ), (∀ i x x', v i (x * x') = φ x * v i x' + φ x' * v i x) →
        φ g * (Matrix.of fun i j => v i (z j)).det = φ (a h) / φ (aeval z Δ) * (Matrix.of fun i j =>
          (v i (u h j) * φ (aeval z Δ) - φ (u h j) * v i (aeval z Δ)) / φ (aeval z Δ) ^ 2).det

def CombinatoricsGraphNs1060 : Prop := ∀ (k L ι : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (B : Subalgebra k L) [IsFractionRing B L] (z : ι → B) (D : ι → Derivation k L L) (g : B), B.FG →
  IsTranscendenceBasis k (fun i => (z i : L)) → (∀ a b, D a (z b) = if a = b then 1 else 0) → Regular2 D (g : L) →
  ∃ C : NNReal, ∀ (V : ℕ → Set (ι → ℂ)) (Θ : ℕ → (ι → ℂ) → B →ₐ[k] ℂ),
    (∀ i, MeasurableSet (V i) ∧ ∀ w ∈ V i, (∀ᶠ w' in 𝓝 w, ∀ x, AnalyticAt ℂ (fun w'' => Θ i w'' x) w') ∧
      ∀ i', ∀ w' ∈ V i', Θ i' w' = Θ i w → i' = i ∧ w' = w) →
    ∑' i, ∫⁻ w in V i, ‖Θ i w g *
      (Matrix.of fun a b => fderiv ℂ (fun w' => Θ i w' (z b)) w (Pi.single a 1)).det‖ₑ ^ 2 ≤ C

end ProjectiveVarieties
