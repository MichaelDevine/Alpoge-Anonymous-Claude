import Proofs.MatrixLinear.UniformBoundsDerivDvd

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs800
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set UniformBounds Classical Pointwise
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def ArtinGaloisMemNs (T : Finset R) : Prop := ∃ a ∈ T, a ≠ 0
def polynomial_rings_eq_lem_7108 (O : ValuationSubring R) (T : Finset R) : O.ValueGroup := T.sup O.valuation
variable (Ω) in
structure SubmoduleCardStruct (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) (U : Submodule Ω R) : Prop where
  mem : insert 1 (range y) ⊆ range x
  ne : θ ≠ 0
  cert : span Ω {θ} * coreArithmeticDef_62 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ ArtinGaloisNs2734 Ω D x ^ e * U * coreArithmeticDef_62 Ω x ^ N
def CoreArithmeticNs1276 (D : κ → Derivation Ω R R) (T : Finset R) (e : ℕ) : Prop := 0 < e ∧ ArtinGaloisMemNs T ∧ ∃ θ ≠ 0, ∃ S : Finset R, 1 ∈ S ∧ adjoin Ω (S : Set R) = ⊤ ∧ ∀ a ∈ S, ArtinGaloisNs636 D e (polynomial_rings_eq_lem_7108 · T) (θ * a)
def IsCoeffExistsPred14 [Algebra k L] (D : τ → Derivation k L L) (s : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) (q : ValuationSubring L → Prop) (g : L) : Prop :=
  ∀ O, MatrixLinearRingNs4 k O → (∀ β, w O < O.valuation β ^ s → ArtinGaloisNs1958 D O 1 g (O.valuation β)) ∧ (q O → ArtinGaloisNs1958 D O 1 g 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (t : τ → Ω) (y : κ → R) (j : I → R →ₐ[Ω] L)
variable (k) in
def IsNormExistsPred56 (m : ℕ) (b : Finset Ω) (T : Finset R) (g : L) : Prop :=
  ∀ D, ArtinGaloisNs1316 (k := k) (Z t y j) D → ArtinGaloisNs636 D m (fun O => polynomial_rings_eq_lem_7108 O (b.image (algebraMap Ω L)) * ∏ i, polynomial_rings_eq_lem_7108 O (T.image (j i))) g
variable (k) in
def IsSubmoduleCardProdLePred (s : ℕ) (b₀ : Finset Ω) (w a b : Finset R) (g : L) : Prop := ∀ D, ArtinGaloisNs1316 (k := k) (Z t y j) D →
  IsCoeffExistsPred14 D s (fun O => ht (algebraMap Ω L ∘ t) O ^ (Fintype.card τ * s) * ∏ i, polynomial_rings_eq_lem_7108 O (w.image (j i)))
    (fun O => (∀ c ∈ b₀, algebraMap Ω L c ∈ O) ∧ ∀ i, polynomial_rings_eq_lem_7108 O (b.image (j i)) ≤ polynomial_rings_eq_lem_7108 O (a.image (j i))) g
variable (Ω) in
structure ConvexMeasureNs1494 (D : κ → Derivation Ω R R) (s : ℕ) (w a b : Finset R) (V : Submodule Ω R) : Prop where
  top : adjoin Ω (range y) = ⊤
  pos : 0 < s
  gen : adjoin Ω {c | ∃ g ∈ w, ∃ g' ∈ w, c = g / g'} = ⊤
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ ρ ≠ 0, ∀ O, Over Ω O → O.valuation ρ * ht y O ^ ((Fintype.card κ + 3) * s) ≤ polynomial_rings_eq_lem_7108 O w
  off : ∃ ρ ≠ 0, ∀ O, Over Ω O → polynomial_rings_eq_lem_7108 O b ≤ polynomial_rings_eq_lem_7108 O a → polynomial_rings_eq_lem_7108 O w ≤ 1 ∧ O.valuation ρ * ht y O ≤ 1
  fg : V.FG
  mem : ∀ g, IsCoeffExistsPred14 D s (polynomial_rings_eq_lem_7108 · w) (fun O => polynomial_rings_eq_lem_7108 O b ≤ polynomial_rings_eq_lem_7108 O a) g → g ∈ V
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1400 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, ArtinGaloisNs k Ω → IsTranscendenceBasis k t → ArtinGaloisNs1316 y D → CoreArithmeticNs184 Ω R → p Ω R τ κ t y D

def IsMatrixLinearEqPred642 : Prop := IsMatrixLinearEqPred1128 fun k _ _ _ _ _ _ _ _ D => ∀ m w g, ArtinGaloisMemNs w → ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · w) g → ∀ O, Over k O → ArtinGaloisNs1958 D O m g (polynomial_rings_eq_lem_7108 O w)
def IsMatrixLinearEventuallyPred32 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (y : κ → R) D, ArtinGaloisNs1316 (k := Ω) y D → ∀ m w (G : Finset R), ArtinGaloisMemNs w → (∀ g ∈ G, ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · w) g) →
  ∃ b : Finset Ω, 1 ∈ b ∧ ∀ O, Over k O → ∀ g ∈ G, ArtinGaloisNs1958 D O m g (polynomial_rings_eq_lem_7108 O (b.image (algebraMap Ω R)) * polynomial_rings_eq_lem_7108 O w)
def IsArtinGaloisExistsPred568 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1400 k fun Ω R τ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 k Ω R I fun L _ _ _ _ j =>
  ∀ D', ArtinGaloisNs1316 (k := k) (Z t y j) D' → ∀ (O : ValuationSubring L) m (g a : I → R), (∀ i, ArtinGaloisNs1958 D (O.comap (j i : R →+* L)) m (g i) ((O.comap (j i : R →+* L)).valuation (a i))) →
    ArtinGaloisNs1958 D' O m (∏ i, j i (g i)) (ht (algebraMap Ω L ∘ t) O ^ (2 * Fintype.card τ * m) * O.valuation (∏ i, j i (a i)))
def WittSubspaceStruct140 : Prop := IsMatrixLinearEqPred334 fun k F _ K _ _ _ _ _ _ _ _ j => CoreArithmeticNs184 k K → WittSubspaceNs64 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', ArtinGaloisNs1316 (k := k) z D → ArtinGaloisNs1316 (k := F) (j ∘ z) D' →
  ∀ m T, (∀ g, ArtinGaloisNs636 D' m (polynomial_rings_eq_lem_7108 · (T.image j)) (j g) ↔ ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · T) g) ∧ ∀ g, ArtinGaloisNs636 D' m (polynomial_rings_eq_lem_7108 · (T.image j)) g → g ∈ span F (j '' {g | ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · T) g})
def IsMatrixLinearIffPred40 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1400 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 k Ω R I fun _ _ _ _ _ j =>
  ∀ m b T g, IsNormExistsPred56 k t y j m b T g → g ∈ ∏ i, (span Ω {g | ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · T) g}).map (j i).toLinearMap
def IsMatrixLinearExistsPred368 : Prop := IsMatrixLinearEqPred1128 fun Ω R _ _ _ _ _ _ y D => ∀ T e, CoreArithmeticNs1276 D T e → ∃ l > 0, ∃ (M : ℕ) (x : Fin M → R) (θ : R) (N : ℕ), SubmoduleCardStruct Ω y (D ·) x θ (e * l) N (span Ω T ^ l)
def IsCardNePred : Prop := IsMatrixLinearEqPred1128 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N (T : Finset R), SubmoduleCardStruct Ω y (D ·) x θ e N (span Ω T) → ∀ a, Fintype.card κ + 1 ≤ a →
  IsMultiplicativeSpectrumPoint Ω (D ·) x θ a 1 ≠ ⊥ ∧ ∀ g ∈ IsMultiplicativeSpectrumPoint Ω (D ·) x θ a 1, ArtinGaloisNs636 D (e * a + 1) (polynomial_rings_eq_lem_7108 · (T ^ a)) g
def IsMatrixLinearExistsPred348 : Prop := IsPolynomialRingsEqPred1400 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ T e, CoreArithmeticNs1276 D T e → ∃ A > 0, ∃ b : Finset Ω,
  ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R I fun _ _ _ _ _ j => ∃ g ≠ 0, IsNormExistsPred56 ArtinGaloisStruct462 t y j (e * A + 1) b (T ^ A) g
def IsValExistsPred110 : Prop := IsMatrixLinearEqPred1128 fun Ω R κ _ _ _ _ _ y D => ∀ s w a b V, ConvexMeasureNs1494 Ω y D s w a b V → ∃ N > 1, ∃ ρ ≠ 0,
  span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * (s * N)) ≤ span Ω (w : Set R) ^ N
def IsSubmoduleExistsPred102 : Prop := IsMatrixLinearEqPred1128 fun Ω R _ _ _ _ _ _ y _ => adjoin Ω (range y) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (W : Submodule Ω R) (ρ : R) n c,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → W.FG → ρ ≠ 0 → ∃ (A : ℕ) (K : ℕ → Submodule Ω R), Chain2 (δ ·) W K n ∧
    ∀ i ≤ n, K i ≠ ⊥ ∧ K i ≤ span Ω {ρ ^ (A + c)} * span Ω (insert 1 (range y)) ^ A
def IsLinIndepExistsPred16 : Prop := IsPolynomialRingsEqPred1400 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ s w a b V, ConvexMeasureNs1494 Ω y D s w a b V → ∃ (r : ℕ) (ψ : Fin r → R) (h : R) (b₀ : Finset Ω),
  LinearIndependent Ω ψ ∧ (∀ i, ψ i ∈ V) ∧ h ≠ 0 ∧ (∀ c ∈ insert 1 (range y), h * c ∈ coreArithmeticDef_62 Ω ψ) ∧
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Λ × Fin r) fun _ _ _ _ _ j => IsSubmoduleCardProdLePred ArtinGaloisStruct462 t y j s b₀ w a b (g • matrix_linear_le_of_matrix_lem_2 ψ j)
def IsCardEqZeroPred2 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1400 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ s > 0, ∀ (b₀ : Finset Ω) (w a b a' b' : Finset R), ArtinGaloisMemNs w → a ⊆ b → a' ⊆ b' →
  (∀ O, Over Ω O → polynomial_rings_eq_lem_7108 O b ≤ polynomial_rings_eq_lem_7108 O a → polynomial_rings_eq_lem_7108 O a' ≤ polynomial_rings_eq_lem_7108 O w * polynomial_rings_eq_lem_7108 O b') → ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 k Ω R I fun _ _ _ _ _ j =>
    ∀ g, IsSubmoduleCardProdLePred k t y j s b₀ w a b g → ∀ c : I → R, (∀ i, c i ∈ a ^ s * a') → IsNormExistsPred56 k t y j s b₁ (w * b ^ s * b') (g ^ s * ∏ i, j i (c i))
def PolynomialRingsNs1500 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1400 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∀ m (b₀ : Finset Ω) (T a b : Finset R), ArtinGaloisMemNs T → ArtinGaloisMemNs a → a ⊆ b →
  (∀ g, ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · T) g → ∀ c ∈ b, ArtinGaloisNs636 D m (polynomial_rings_eq_lem_7108 · (T * a)) (g * c)) → ∀ (I : Type) [Fintype I] [DecidableEq I], IsMatrixLinearPropPred30 k Ω R I fun _ _ _ _ _ j => ∀ g, IsNormExistsPred56 k t y j m b₀ T g →
    ∃ b₁ : Finset Ω, 1 ∈ b₁ ∧ ∀ c : I → R, (∀ i, c i ∈ b ∪ a * b₁.image (algebraMap Ω R)) → IsNormExistsPred56 k t y j m (insert 1 b₀) (T * (a * b₁.image (algebraMap Ω R))) (g * ∏ i, j i (c i))
end MatrixLinearNs800
