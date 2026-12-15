import Proofs.MatrixLinear.CoreArithmeticNs50MatrixLinearStruct152
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct470
import Proofs.CoreArithmetic.SmoothCurveCoreArithmetic2590

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve
open scoped Classical Polynomial.Bivariate

structure SchemesCurvesPointsNs (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] SchemesCurvesPointsNs.integral SchemesCurvesPointsNs.proper

namespace SchemesCurvesPointsNs
variable {F : Type} [Field F] (M : SchemesCurvesPointsNs F)

def CoreArithmeticNs16 (y : M.X) : Subring F := (localRing y).map M.ι

def IsChart (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' submoduleDef_2 U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.CoreArithmeticNs16 y

end SchemesCurvesPointsNs

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure Space2 {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ} (A : MatrixLinearNs52 Q d k) : Type 1 where
  X : SchemesCurvesPointsNs L
  T : SchemesCurvesPointsNs K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  artin_galois_eq_lem_7100 : ∀ j ∈ A.J, T.IsChart (V j) (mvpoly_poly_finrank_eq_zero_lem A.ρ j) ∧ (∀ b, X.IsChart (U j b) ((A.Δ j).ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  abs_exists_lem_108 : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.IsChart O (c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j))

def Space2.WittSubspaceNs {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L} {k : ℕ} {A : MatrixLinearNs52 Q d k} (S : Space2 A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : ComplexAnalyticNs64 K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).artin_galois_iff_of_mvpoly_poly_lem_72 b, ∀ y,
  c.ring (mvpoly_poly_finrank_eq_zero_lem A.ρ j) ≤ S.X.CoreArithmeticNs16 y → IsMatrixLinearNeZeroPred60 (S.X.CoreArithmeticNs16 y) (l * S.X.ι (g y) / w c)

structure CoreArithmeticNs1128 (Δ : SchemesCurvesNs262 K L m) (R : Subring K) (Q : Fin m → CoreArithmeticNs226 K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = tendsto_eq_lem_112 (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.coeff_tot_deg_le_of_abs_lem Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure SchemesCurvesNs10 (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [abs_le_lem_2164 : Field L]
  [algebra : Algebra K L]
  [fn : CoreArithmeticNs2252 K L]
  Q : Fin m → CoreArithmeticNs226 K L
  d : Derivation K L L
  ne : d ≠ 0
  A : MatrixLinearNs52 Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] Space2.proper SchemesCurvesNs10.small SchemesCurvesNs10.closed SchemesCurvesNs10.zero SchemesCurvesNs10.abs_le_lem_2164 SchemesCurvesNs10.algebra SchemesCurvesNs10.fn

def SchemesCurvesNs10.ConvexMeasureNs74 (σ : SchemesCurvesNs10 m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (CoreArithmeticNs1128 (σ.A.Δ σ.j) (mvpoly_poly_finrank_eq_zero_lem σ.A.ρ σ.j) σ.Q E P)

structure IsModel (N : ℕ) (P : Fin m → CoreArithmeticNs226 K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : CoreArithmeticNs226 K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def IsSchemesCurvesPropPred82 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → CoreArithmeticNs226 K L} {d : Derivation K L L}
    {k : ℕ} {A : MatrixLinearNs52 Q d k}, Space2 A → Prop) : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L)
  (d : Derivation K L L) (k : ℕ) (A : MatrixLinearNs52 Q d k) (S : Space2 A), d ≠ 0 → 0 < k → P S

def MatrixLinearNs88 : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : SchemesCurvesPointsNs F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.IsChart (U j) (mvpoly_poly_finrank_eq_zero_lem ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.CoreArithmeticNs16 y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → mvpoly_poly_finrank_eq_zero_lem ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : SchemesCurvesPointsNs F,
  (∀ U A, M.IsChart U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.IsChart O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : SchemesCurvesPointsNs F'), (∀ y, ∃ U A, M.IsChart U A ∧ A.map i ≤ M'.CoreArithmeticNs16 y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def IsSchemesCurvesEqPred252 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (d : Derivation K L L) (k : ℕ)
  (A : MatrixLinearNs52 Q d k), Nonempty (Space2 A)

def IsSchemesCurvesEqPred222 : Prop := IsSchemesCurvesPropPred82 fun S => GeometricallyConnected S.π

def IsAbsExistsPred186 : Prop := MatrixLinearStruct152 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) (R : Subring K) (c : ComplexAnalyticNs64 K L m),
  c.CoreArithmeticNs3170 R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), IsDualising δ ∧ IsNodal δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    IsMatrixLinearNeZeroPred60 (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.coeff_tot_deg_le_of_abs_lem Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def IsDerivExistsPred8 : Prop := IsSchemesCurvesPropPred82 fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ IsNodalChart S.π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)) ∧
    S.WittSubspaceNs l c fun c => d c.φ / c.val (derivative c.G)

def IsIdealClosedSchemeIffPred : Prop := IsSchemesCurvesPropPred82 fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, IsUnitAt w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.WittSubspaceNs 1 f (fun c => c.coeff_tot_deg_le_of_abs_lem Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ IsUnitAt y (f y)

def IsSchemesCurvesExistsPred70 : Prop := IsSchemesCurvesPropPred82 fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.WittSubspaceNs l g (fun c => c.log_eq_lem_2 Q d) →
  IsAmple S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation g s r k

def IsSchemesCurvesIffPred36 : Prop := IsSchemesCurvesPropPred82 fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : SmoothCurve E) (P : Set (ValuationSubring C.field)) f, CoreArithmeticNs1128 (A.Δ j) (mvpoly_poly_finrank_eq_zero_lem A.ρ j) Q E P →
  S.WittSubspaceNs 1 f (fun c => c.coeff_tot_deg_le_of_abs_lem Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ IsUnitAt (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = localRing p

def CombinatoricsGraphPairNs : Prop := ∀ g m : ℕ, ∃ N, MatrixLinearStruct152 fun K L _ _ _ => ∀ P : Fin m → CoreArithmeticNs226 K L, genus K L = g → Function.Injective P →
  ∃ x y G a b, IsModel N P x y G a b

def ArtinGaloisNs1770 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → CoreArithmeticNs226 K L) d k (Δ : SchemesCurvesNs262 K L m) (R : Subring K),
  d ≠ 0 → Δ.CoreArithmeticNs3170 R Q d k → (∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.IsSmooth ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.IsSmooth R) → ∀ V, tot_deg_sum_prod_exists_lem W Δ.f = {V} → Nonempty (CoreArithmeticNs1128 Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ Δ.f = core_arithmetic_eq_lem_236 W Δ.f (SchemesCurvesStruct118 W (Q j))}))

def ArtinGaloisNs86 : Prop := IsMatrixLinearMemPred20 fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [CoreArithmeticNs2252 k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → genus k M ≤ genus K L ∧
    ∃ (V : Comp2 L W) (e : ResidueField W ≃+* k) (e' : V.PolynomialRingsStruct14 ≃+* M), tot_deg_sum_prod_exists_lem W x = {V} ∧ y ∈ V.V ∧ e' (V.zmodZmodDef x) = x' ∧
      e' (V.zmodZmodDef y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def ArtinGaloisNs1996 : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → SchemesCurvesNs10 m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [CoreArithmeticNs2252 (AlgebraicClosure ℚ) M] (P : Fin m → CoreArithmeticNs226 (AlgebraicClosure ℚ) M),
  genus (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).ConvexMeasureNs74 (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def PolynomialRingsNs920 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.degree_2 = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : CoreArithmeticNs2252 (AlgebraicClosure ℚ) M)
  (y : Fin m → CoreArithmeticNs226 (AlgebraicClosure ℚ) M), genus (AlgebraicClosure ℚ) M = P.C.genus ∧ Function.Injective y ∧
  ∀ σ : SchemesCurvesNs10 m, σ.ConvexMeasureNs74 (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.MatrixLinearNs30 E m),
      σ.ConvexMeasureNs74 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing (τ.y j).polynomial_rings_prop_lem_22}

end Arithmetic2.CoreArithmeticNs50
