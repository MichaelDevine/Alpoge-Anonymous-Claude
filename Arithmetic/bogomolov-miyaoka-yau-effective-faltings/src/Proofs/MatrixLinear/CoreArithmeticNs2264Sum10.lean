import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticPred44
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

section PolynomialRingsChainNs4
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

def sumDef_10 (ζ : L) (T : End L V) (W : Submodule L V) (j : ℕ) : ℕ := finrank L ↥(W ⊓ T.eigenspace (ζ ^ j))

def submoduleSumSubmoduleDef (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ range e, sumDef_10 ζ T W j * ((j : ℝ) / e)

def polynomial_rings_eq_lem_5700 (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : ℝ := ∑ j ∈ Ico 1 e, (sumDef_10 ζ T W j : ℝ)

structure MatrixLinearCommNs (e : ℕ) (ζ : L) (T : End L V) (W : Submodule L V) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  fin : Module.Finite L W
  map : ∀ v ∈ W, T v ∈ W
  pow : ∀ v ∈ W, (T ^ e) v = v

variable (L) in
def absDef_100 {α : Type} (E : Finset α) (log_eventually_lem_8 : α → α) : Submodule L (α → L) :=
  .span L {h | ∃ β ∈ E, h = Pi.single β 1 + Pi.single (log_eventually_lem_8 β) 1}

end PolynomialRingsChainNs4

section CoreArithmeticNs2430
variable {L K : Type} [Field L] [Field K] [Algebra L K]

def arithmeticAction (φ : K ≃ₐ[L] K) (P : Place L K) : Place L K := P.convex_measure_le_lem_14 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩

def convex_measure_exists_lem_240 (φ : K ≃ₐ[L] K) (P : Place L K) : ℕ := Function.minimalPeriod (arithmeticAction φ) P

def IsAbsExistsPred256 (φ : K ≃ₐ[L] K) (P : Place L K) : L := P.val (φ P.polynomial_rings_exists_lem_18 / P.polynomial_rings_exists_lem_18)

def pull (X : Frame L K) (φ : K ≃ₐ[L] K) : End L K := LinearMap.mulRight L (X.D (φ X.x) ^ 2) ∘ₗ φ.toLinearMap

structure SchemesCurvesNs12 (X : Frame L K) (E : SchemesCurvesNs8 L K) (φ : K ≃ₐ[L] K) (e : ℕ) (ζ : L) (d s : ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  pow : φ ^ e = 1
  red : ∀ P, E P = 0 ∨ E P = 1
  inv : ∀ P, E (arithmeticAction φ P) = E P
  card : E.deg_ne_lem = s
  deg : d + 2 = 2 * genus L K + s
  schemes_curves_eq_lem_248 : 0 < d

end CoreArithmeticNs2430

def IsMatrixLinearPropPred28 (p : ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (_ : Frame L K) (_ : SchemesCurvesNs8 L K)
    (_ : K ≃ₐ[L] K) (_ : ℕ) (_ : L) (_ _ : ℕ), Prop) : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [MatrixLinearNs232 L K] (X : Frame L K) (E : SchemesCurvesNs8 L K) (φ : K ≃ₐ[L] K)
    (e : ℕ) (ζ : L) (d s : ℕ), SchemesCurvesNs12 X E φ e ζ d s → p L K X E φ e ζ d s

section MatrixLinearNs2202
variable {L : Type} [Field L]

structure MatrixLinearNs34 (S : MatrixLinearNs2202 L) where
  I : S.MatrixLinearNs62 S
  Φ : (∀ i, S.K i) ≃ₐ[L] (∀ i, S.K i)
  π : Equiv.Perm S.CoreArithmeticNs3758
  map : ∀ f i, Φ f (I.π i) = I.φ i (f i)
  matrix_linear_le_of_matrix_lem_2 : ∀ β, π β = I.matrix_linear_le_of_matrix_lem_2 β
  matrix_linear_eq_lem_3368 : ∀ β, π (S.matrix_linear_eq_lem_3368 β) = S.matrix_linear_eq_lem_3368 (π β)

namespace MatrixLinearNs34
variable {S : MatrixLinearNs2202 L} (G : MatrixLinearNs34 S)

def σ : Equiv.Perm S.ι := G.I.π

def T : End L (∀ i, S.K i) :=
  LinearMap.mulRight L ((fun i => (S.X i).D (G.Φ (fun j => (S.X j).x) i)) ^ 2) ∘ₗ G.Φ.toLinearMap

def ArtinGaloisNs1958 (k : ℕ) (i : S.ι) (φ : S.K i ≃ₐ[L] S.K i) : Prop :=
  (G.σ ^ k) i = i ∧ (∀ f, (G.Φ ^ k) f i = φ (f i)) ∧ ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i, arithmeticAction φ P⟩

def ConvexMeasureConeNs2 (i : S.ι) : Prop := G.ArtinGaloisNs1958 1 i 1

def IsSumEqZeroPred6 : Finset S.CoreArithmeticNs3758 := S.coreArithmeticDef_324.filter fun β => G.π β ≠ β ∧ G.π β ≠ S.log_eventually_lem_8 β

def A (e : ℕ) (ζ : L) : ℝ := submoduleSumSubmoduleDef e ζ G.T (S.CoreArithmeticStepNs2 2 0)

end MatrixLinearNs34

def poly_tot_deg_mem_of_mvpoly_lem (S : MatrixLinearNs2202 L) (i : S.ι) : Submodule L (∀ i, S.K i) :=
  ((S.X i).R 2 (S.matrixLinearDef_696 i)).map (LinearMap.single L S.K i)

def coeffAbsSumDef (S : MatrixLinearNs2202 L) (e : ℕ) (lam : S.CoreArithmeticNs3758 → ℕ) (β : S.CoreArithmeticNs3758) : ℝ := ((lam β + lam (S.log_eventually_lem_8 β) : ℕ) : ℝ) / e

structure Data2 (S : MatrixLinearNs2202 L) (G : MatrixLinearNs34 S) (e : ℕ) (ζ : L) (lam : S.CoreArithmeticNs3758 → ℕ) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  val_fld_652 : S.IsMatrixLinearIffPred42
  conn : S.ComplexAnalyticNs122
  pow : G.Φ ^ e = 1
  len : ∀ β ∈ S.convexMeasureDef_14, 0 < lam β ∧ lam (G.π β) = lam β
  edge : ∀ β ∈ S.convexMeasureDef_14, ∀ k φ φ', (G.π ^ k) β = β → G.ArtinGaloisNs1958 k β.1 φ → G.ArtinGaloisNs1958 k (S.matrix_linear_eq_lem_3368 β).1 φ' →
    IsAbsExistsPred256 φ β.2 * IsAbsExistsPred256 φ' (S.matrix_linear_eq_lem_3368 β).2 = ζ ^ (k * lam β)

def MatrixLinearNs2872 (S : MatrixLinearNs2202 L) (l : S.CoreArithmeticNs3758 → ℝ) (p : ℝ) : Prop :=
  (∃ τ : S.CoreArithmeticNs3758 → ℝ, (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ (∀ i, ∑ β ∈ S.coreArithmeticDef_324 with β.1 = i, τ β ≤ S.d i) ∧
    p ≤ ∑ β ∈ S.coreArithmeticDef_324, (2 * τ β - τ β ^ 2) * l β / 2) ∨
  ∃ β ∈ S.coreArithmeticDef_324, genus L (S.K β.1) = 1 ∧ S.d β.1 = 1 ∧ p ≤ 4 * l β

end MatrixLinearNs2202

def MatrixLinearStruct314 (p : ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (_ : MatrixLinearNs34 S) (_ : ℕ) (_ : L) (_ : S.CoreArithmeticNs3758 → ℕ), Prop) : Prop :=
  ∀ (L : Type) [Field L] (S : MatrixLinearNs2202 L) (G : MatrixLinearNs34 S) (e : ℕ) (ζ : L) (lam : S.CoreArithmeticNs3758 → ℕ), Data2 S G e ζ lam → p L S G e ζ lam

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

def prime_spectrum_ideal_norm_ideal_le_lem_2 (C : AbelianHeightsStateNs L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : CoreArithmeticValuesNs2 Ω F F := ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩

structure PolynomialRingsNs6 {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (j : CoreArithmeticValuesNs2 Ω F F) (G : MatrixLinearNs34 S) (k : ℕ) : Prop where
  v : ∀ i f, M.v ((G.σ ^ k) i) (j.σ f) = M.v i f
  red : ∀ i i' f (y : ∀ i, S.K i), (G.σ ^ k) i = i' → M.v i f ≤ 1 → y i = M.red i f →
    (G.Φ ^ k) y i' = M.red i' (j.σ f)
  cls : ∀ β x, M.Over (x.convex_measure_le_lem_14 j) ((G.π ^ k) β) ↔ M.Over x β

def IsMatrixLinearLePred32 (C : AbelianHeightsStateNs L F t) (b : ArtinGaloisDefsNs6 L t) {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (N' : CoreArithmeticNs172 L t) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.ConvexMeasureNs1152 γ b → (∀ a ∈ N'.1, γ a = a) →
    ∀ i f, M.v i (C.ρ γ f) = M.v i f ∧ (M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1)

structure ArtinGaloisNs2378 (N N' : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω) : Prop where
  pos : 0 < e
  prim : IsPrimitiveRoot ζ e
  size : 0 < matrixLinearDef_900 (b.1 u) ∧ e * matrixLinearDef_900 (b.1 u) = b.tensor_liouville_prop_lem_2 N
  core_arithmetic_exists_lem_1016 : b.ConvexMeasureNs1152 γ b
  artin_galois_eq_lem_10512 : γ u = algebraMap L Ω ζ * u
  pow : ∀ a ∈ N'.1, (γ ^ e) a = a
  int : ∀ a ∈ N'.1, ∃ n : ℤ, matrixLinearDef_900 (b.1 a) = n * matrixLinearDef_900 (b.1 u)
  gen : ∀ γ' : Ω ≃ₐ[N.1] Ω, b.ConvexMeasureNs1152 γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a

structure CombinatoricsGraphNs42 (C : AbelianHeightsStateNs L F t) (b : ArtinGaloisDefsNs6 L t) {r : ℕ} (q : Fin r → F) (c : Fin r → Ω) : Prop where
  span : Submodule.span Ω (Set.range q) = C.X.R 2 0
  inv : ∀ γ j, C.ρ γ (q j) = q j
  on : MatrixLinearNs1310 b.1 (C.ν 2 b) fun j => c j • q j
  size : ∀ j, 0 ≤ matrixLinearDef_900 (b.1 (c j)) ∧ matrixLinearDef_900 (b.1 (c j)) < b.tensor_liouville_prop_lem_2 C.N

def abelianHeightsDef_12 (N : CoreArithmeticNs172 L t) (b : ArtinGaloisDefsNs6 L t) : ℝ := 1 - b.tensor_liouville_prop_lem_2 N + 2 * min 0 (matrixLinearDef_900 (b.1 t))

def matrix_linear_eq_lem_128 (X : Frame Ω F) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F) : Ω :=
  (Matrix.of fun i j => sumDef_80 X (Matrix.vecCons a₀ a i) (e j)).det

def defect (C : AbelianHeightsStateNs L F t) {r : ℕ} (a₀ : Derivation ℤ F F) (a : Fin r → Derivation ℤ F F) (e : Fin (r + 1) → F)
    (b : ArtinGaloisDefsNs6 L t) : ℝ := matrixLinearDef_900 (convex_measure_eq_lem_7024 Ω (C.ν 2 b) e) - matrixLinearDef_900 (b.1 (matrix_linear_eq_lem_128 C.X a₀ a e)) - abelianHeightsDef_12 C.N b

def IsMatrixLinearPropPred26 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : AbelianHeightsStateNs L F t) (_ : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S → Prop) : Prop :=
  IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), IsModel C.X b.1 M →
    S.IsMatrixLinearIffPred42 → C.WittSubspacePointsNs4 b M → p L Ω F t C b S M

def IsMatrixLinearPropPred72 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (t : Ω)
    (_ : AbelianHeightsStateNs L F t) (r : ℕ) (_ : Derivation ℤ Ω Ω) (_ : Fin r → Derivation ℤ Ω Ω) (_ : Derivation ℤ F F),
    (Fin r → Derivation ℤ F F) → Prop) : Prop :=
  IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, MatrixLinearStruct108 C d₀ d a₀ a →
    p L Ω F t C r d₀ d a₀ a

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
