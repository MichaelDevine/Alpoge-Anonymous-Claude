import Proofs.MatrixLinear.KDefsLogSumAbs
import Proofs.PolynomialRings.BDefsMvpolyPolyCoeff
import Proofs.ArtinGalois.ArtinGaloisNs928CoreArithmeticLe

noncomputable section

open Matrix IntermediateField Set UniformBounds MatrixLinearNs2160.MatrixLinearNs718.J
open DynamicalSetting (ArtinGaloisStruct462)

namespace ProjectiveVarieties.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def IsAbsNeZeroPred10 (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def WittSubspaceNs282 (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → ArtinGaloisNs1316 (k := k) u D → ∀ I,
  O.valuation (convexMeasureDef_624 π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def ContainsSpecialLinear (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, MatrixLinearNs556 D μ M (fun O => (ht x O)⁻¹) g

def IsAbsExistsPred288 (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, WittSubspacePointsNs4 (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, MatrixLinearNs1134 O π → ArtinGaloisNs1958 D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → MatrixLinearNs556 D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure MatrixLinearStruct96 (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i) ∧ ArtinGaloisNs1316 u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure MatrixLinearDefsNs (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : LogSumAbsStruct E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, MatrixLinearStruct96 (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def MatrixLinearDefsNs.co (X : MatrixLinearDefsNs k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def MatrixLinearDefsNs.height_2 (X : MatrixLinearDefsNs k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (SmoothHypersurfaces.mvpoly_poly_eq_lem x i)))

structure MatrixStruct46 (X : MatrixLinearDefsNs k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  val_fld_2878 : IsMatrixDetAbsNeZeroPred2 X.A c
  slope : IsLinIndepMatrixMatrixEqZeroPred X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def mvpoly_poly_ideal_eq_zero_lem_10 {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def IsMatrixNormNeZeroPred {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem x)) ^ N ∧ b j ∈ Submodule.span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → mvpoly_poly_ideal_eq_zero_lem_10 η a b w = 0) → ∀ w, mvpoly_poly_ideal_eq_zero_lem_10 η a b w = 0

end Defs

def IsMatrixLinearPropPred102 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, ArtinGaloisNs1316 z D → IsAbsNeZeroPred10 k y μ → Q k E n q z D y μ

def MatrixLinearNs52 : Prop := IsMatrixLinearPropPred102 fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, IsAbsExistsPred288 D μ 𝒜

def MatrixLinearStruct374 : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def ExpValStruct : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → MatrixLinearNs1134 O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), ArtinGaloisNs k E → IsMvpolyPolyValNeZeroPred k O u i → MatrixLinearNs1134 O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), MatrixLinearStruct96 O μ v F ξ

def WittSubspaceStruct246 : Prop := IsMatrixLinearPropPred102 fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinear D μ x ∨ ∃ X : MatrixLinearDefsNs k (AlgebraicClosure E) n μ,
    IsMatrixDetAbsNeZeroPred2 X.A (X.co z) ∧ X.height_2 x = 1 ∧ deg_ne_lem X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def IsMatrixLinearPropPred106 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : MatrixLinearDefsNs k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : MatrixLinearDefsNs k (AlgebraicClosure E) n μ), ArtinGaloisNs1316 (k := k) z D → IsMatrixDetAbsNeZeroPred2 X.A (X.co z) →
    Q k E n z μ X

def IsMvpolyPolySumNeZeroPred : Prop := IsMatrixLinearPropPred106 fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  WittSubspaceNs282 k z μ (fun O => (ht x O)⁻¹) π → 0 < X.height_2 x → ¬ IsLinIndepMatrixMatrixEqZeroPred X.A (X.co z) univ 0

def IsMatrixExistsPred186 : Prop := IsMatrixLinearPropPred106 fun k E _ _ _ n z _ X => deg_ne_lem X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ IsLinIndepMatrixMatrixEqZeroPred X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ MatrixStruct46 X η c ε

def ConvexMeasureNs280 : Prop := IsMatrixLinearPropPred106 fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  MatrixStruct46 X η c ε → IsMatrixNormNeZeroPred η x

def FinrankSubmoduleStruct22 : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (SmoothHypersurfaces.mvpoly_poly_eq_lem x)) ^ N) ≤ C * (N + 1) ^ n

def IsMatrixLinearPropPred10 (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), ArtinGaloisNs1316 (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, mvpoly_poly_ideal_eq_zero_lem_10 η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def Count2 : Prop := IsMatrixLinearPropPred10 fun _ _ _ _ _ n r z η => IsMatrixNormNeZeroPred η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def WittSubspaceNs54 : Prop := IsMatrixLinearPropPred10 fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ ArtinGaloisNs k Ω ∧
    CoreArithmeticNs184 Ω E ∧ ArtinGaloisNs1316 y D

def CoreArithmeticNs102 : Prop := PolynomialRingsNs2322 fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), ArtinGaloisNs1316 (k := k) z D → ArtinGaloisNs1316 (k := Ω) y D' → π ≠ 0 → WittSubspaceNs282 k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ WittSubspaceNs282 Ω y μ w π'

def IsMatrixLinearEqPred248 : Prop := IsMatrixLinearPropPred102 fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → ContainsSpecialLinear D μ x → CoreArithmeticNs1276 D μ

def IsTensorLiouvillePropPred6 (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω R] [Algebra ArtinGaloisStruct462 R] [IsScalarTower ArtinGaloisStruct462 Ω R]
  (d r q : ℕ) t z D y μ, ArtinGaloisNs ArtinGaloisStruct462 Ω → IsTranscendenceBasis ArtinGaloisStruct462 t → ArtinGaloisNs1316 z D → CoreArithmeticNs184 Ω R → IsAbsNeZeroPred10 Ω y μ → CoreArithmeticNs1276 D μ →
    Q Ω R d r q t z D y μ

def IsMatrixLinearExistsPred378 : Prop := IsTensorLiouvillePropPred6 fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : PolynomialRingsNs654 Ω R, WittSubspaceNs1120 ArtinGaloisStruct462 ν t z D ∧
  (∀ O, MatrixLinearRingNs4 Ω O → ν.mvpoly_poly_eq_lem O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def IsWittSubspaceEqPred4 (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    MatrixLinearNs556 D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, IsMvpolyPolyValNeZeroPred k O u i → ¬ ArtinGaloisNs3042.Over Ω O →
      ArtinGaloisNs1958 D O (m * (s + 1)) G (O.valuation (γ O))

def IsMatrixLinearExistsPred180 : Prop := IsTensorLiouvillePropPred6 fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (UniformBounds.Z t z ι) D → (∀ O, MatrixLinearRingNs4 ArtinGaloisStruct462 O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      ArtinGaloisNs1958 D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, ArtinGaloisNs3042.Over ArtinGaloisStruct462 O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def IsMatrixLinearEqPred1956 : Prop := MatrixLinearStruct70 fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), ArtinGaloisNs k Ω → IsTranscendenceBasis k t → ArtinGaloisNs1316 y D → CoreArithmeticNs184 Ω R → ∀ (O : ValuationSubring R) i₀,
    IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, IsMatrixLinearPropPred30 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | IsMvpolyPolyValNeZeroPred k O' (UniformBounds.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (MatrixLinearNs1134 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, ArtinGaloisNs1316 (k := k) (UniformBounds.Z t y ι) D → ∀ a, WittSubspacePointsNs4 (D a) O' univ)

def PlaquetteModels : Prop := IsTensorLiouvillePropPred6 fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => IsWittSubspaceEqPred4 ArtinGaloisStruct462 D μ

def IsMatrixLinearEqZeroPred30 : Prop := IsMatrixLinearPropPred106 fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → MatrixStruct46 X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → ArtinGaloisNs1316 y D → ¬ IsWittSubspaceEqPred4 k D μ

def AbsStruct40 : Prop := IsMatrixLinearPropPred102 fun k E _ _ _ n _ z D _ μ => ∀ [Algebra ArtinGaloisStruct462 k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), ArtinGaloisNs ArtinGaloisStruct462 k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    WittSubspaceNs282 k z μ (fun O => (ht x O)⁻¹) π → ContainsSpecialLinear D μ x

def IsMatrixLinearPropPred56 (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := PolynomialRingsNs2322 fun k E K _ _ _ _ _ _ => ArtinGaloisNs k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def IsMatrixLinearExistsPred370 : Prop := IsMatrixLinearPropPred56 fun k E K _ _ _ _ _ _ p r => ∀ (h_step_hyp_54108 : ValuationSubring E) (u : Fin p → E) i, IsMvpolyPolyValNeZeroPred k h_step_hyp_54108 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = h_step_hyp_54108 ∧
    IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      IsMvpolyPolyValNeZeroPred k O u' i' → O.comap (algebraMap E K) = h_step_hyp_54108 → ∃ w : Fin r → K, IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def ArtinGaloisNs2148 : Prop := IsMatrixLinearEqPred320 fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, IsMvpolyPolyValNeZeroPred k O u i → ArtinGaloisNs1316 (k := k) u D → MatrixLinearNs1134 O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def IsArtinGaloisEqPred166 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  MatrixLinearNs1134 (O.comap (algebraMap E K)) π₀ → MatrixLinearNs1134 O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def IsValAbsExistsPred10 : Prop := IsMatrixLinearPropPred56 fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsMvpolyPolyValNeZeroPred k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, SmoothHypersurfaces.Over k O →
      IsMatrixLinearPropPred66 k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, IsAbsNeZeroPred10 k y μ ∧ WittSubspaceNs282 k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, IsArtinGaloisEqPred166 (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def CombinatoricsGraphNs168 : Prop := IsMatrixLinearPropPred56 fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], ArtinGaloisNs1316 (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsMvpolyPolyValNeZeroPred k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), IsAbsNeZeroPred10 k y μ → (∀ O ∈ ℬ, ∃ e, IsArtinGaloisEqPred166 (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → MatrixLinearNs556 D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * IsDerivExistsPred14 δ (algebraMap E K ∘ τ) ^ M)

def MatrixLinearStruct46 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), ArtinGaloisNs k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, SmoothHypersurfaces.Over k O → IsMatrixLinearPropPred66 k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def MatrixValAbsStruct : Prop := ∀ (K : Type) [Field K] [Algebra ArtinGaloisStruct462 K] (p m c : ℕ) (A : Fin c → Subalgebra ArtinGaloisStruct462 K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), ArtinGaloisNs ArtinGaloisStruct462 K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent ArtinGaloisStruct462 τ → π ≠ 0 → (∀ O : ValuationSubring K, SmoothHypersurfaces.Over ArtinGaloisStruct462 O →
    IsMatrixLinearPropPred66 ArtinGaloisStruct462 O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, SmoothHypersurfaces.Over ArtinGaloisStruct462 O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation ArtinGaloisStruct462 K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * SmoothHypersurfaces.mvpoly_poly_eq_lem τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation ArtinGaloisStruct462 K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * SmoothHypersurfaces.mvpoly_poly_eq_lem τ i * IsDerivExistsPred14 δ τ ^ M)

def ValAbsStruct4 : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), ArtinGaloisNs ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, SmoothHypersurfaces.Over ℚ O → IsMatrixLinearPropPred66 ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, SmoothHypersurfaces.Over ℚ O →
      ∃ ρ, SmoothHypersurfaces.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * SmoothHypersurfaces.mvpoly_poly_eq_lem τ i * ρ ^ M ∈ O

end ProjectiveVarieties.K
