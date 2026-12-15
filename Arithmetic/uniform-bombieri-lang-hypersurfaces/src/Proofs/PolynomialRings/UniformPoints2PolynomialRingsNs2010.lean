import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.UniformPoints2CoreArithmeticNs172

set_option autoImplicit false
noncomputable section
namespace UniformPoints2
open MvPolynomial IntermediateField Set GT
open Filter hiding map
open UniformBounds (ArtinGaloisNs1316 ArtinGaloisNs636 PolynomialRingsNs1702 MatrixLinearStruct36 IsMatrixLinearEqPred1128 ArtinGaloisStruct382 PolynomialRingsNs2322)
open SmoothHypersurfaces.EffectiveForm (Val IsArtinGaloisExistsPred460 WittSubspaceNs1056 WittSubspaceNs64 ComplexAnalyticNs2 CoreArithmeticNs1474 matrix_linear_eq_lem_128 matrix_linear_mem_of_mvpoly_poly_lem_134 LinearRecurrenceNatNs8)
open ArtinGaloisNs3042 (polyIdealPrimeDef)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
open PolynomialRingsNs1080.MatrixLinearNs1998
section IsCombinatoricsGraphIffPred16
variable {k K L ι σ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] {N r s C p c : ℕ}
def PolynomialRingsNs2010 (E b m : ℕ) (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L) : Prop := 0 < p ∧ p ≤ b ∧ c ≤ b ∧ m ≤ b ∧ WittSubspaceNs64 E τ ∧ f ≠ 0 ∧ (∀ a, τ a ≠ 0) ∧ ∃ v : Fin c → Fin p → Fin p → L,
  (∀ j, matrix_linear_eq_lem_128 (u j) (v j) ≠ 0 ∧ ∀ i, ComplexAnalyticNs2 b τ (u j i) fun a => v j a i) ∧ CoreArithmeticNs1474 b (fun _ : Unit => (0 : L)) (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
variable (L) in
def Lang (E : ℕ → ℕ) : Prop := ∀ b m p c (τ : Fin p → L) (u : Fin c → Fin p → L) f, ¬ PolynomialRingsNs2010 (E b) b m τ u f
def CoreArithmeticNs1946 (E b n : ℕ) (y : ι → L) : Prop := ∃ m p c, ∃ (τ : Fin p → L) (u : Fin c → Fin p → L) (f : L), PolynomialRingsNs2010 E b m τ u f ∧ IsArtinGaloisExistsPred460 n y f ∧ ∀ i, IsArtinGaloisExistsPred460 n y (τ i) ∧ ∀ j, IsArtinGaloisExistsPred460 n y (u j i)
def pre (e : ℕ → L) (n : ℕ) (i : Fin n) : L := e i
def IsConvexMeasureExistsPred2 (N : ℕ) (κ : Fin C → L) (e : ℕ → L) (i : ℕ) (j : Fin N) : L := ∑ l, κ l * e ((i.pair j).pair l)
variable (k) in
def ArtinGaloisNs2818 [Fintype σ] [DecidableEq σ] (u : σ → K) (m : ℕ) (f : K) : Prop := ∃ (η : Option σ → K) (q : Option σ → k) (χ A B : MvPolynomial (Option σ) k) (i : σ) (D : σ → Derivation k K K),
  adjoin k (range η) = ⊤ ∧ ArtinGaloisNs1316 (η ∘ some) D ∧ Irreducible χ ∧ aeval η χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧
    aeval η B = η (some i) * aeval η A * f * IsDerivExistsPred14 D u ^ m
def MatrixLinearNs730 [Fintype σ] (n : ℕ) (y : ι → ℂ) (P : MvPolynomial σ ℂ) : Prop := ∃ a : (Fin n → Option σ) → ℂ, (∀ w, WittSubspaceNs1056 n y (a w)) ∧ P = mvpolyPolySumDef_2 a
def PolynomialRingsNs1260 (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) : Prop := ∃ (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ) (χ A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ),
  (∀ l, WittSubspaceNs1056 n y (a l)) ∧ (∀ o, WittSubspaceNs1056 n y (q o) ∧ IsArtinGaloisExistsPred460 n (Sum.elim a η) (η' o)) ∧ (∀ o, IsArtinGaloisExistsPred460 n (Sum.elim a η') (η o)) ∧ MatrixLinearNs730 n y χ ∧ MatrixLinearNs730 n y A ∧ MatrixLinearNs730 n y B ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧
    eval q (pderiv none χ) ≠ 0 ∧ eval q B ≠ 0 ∧ q (some i) = 0 ∧ (∀ j, ∃ v', ComplexAnalyticNs2 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧
    eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def PolynomialRingsNs2228 (m : ℕ) (κ : Fin C → L) (ξ : Fin N → L) (η : Fin s ⊕ Fin r → L) (f : Option (Fin r) → L) : Prop := 0 < r ∧ 0 < m ∧ f none ≠ 0 ∧
  (∀ o, WittSubspaceNs1056 C (Sum.elim κ (η ∘ .inr)) (η o) ∧ IsArtinGaloisExistsPred460 C (Sum.elim κ ξ) (η o)) ∧ ∀ o, IsArtinGaloisExistsPred460 C (Sum.elim κ η) (f o)
def CoreArithmeticNs96 (R : ℕ → ℕ → ℕ) (n m : ℕ) (κ : Fin C → ℂ) (e : ℕ → ℂ) (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) (f : Option (Fin r) → ℂ) : Prop := let y := Sum.elim κ (pre e n)
  (∃ A ≠ 0, MatrixLinearNs730 n y A ∧ eval (fun i => f (some i) / f none) A = 0) ∨ (∃ o, PolynomialRingsNs1260 n y η m (f o)) ∨
  (∃ P, MatrixLinearNs730 n y P ∧ ((eval ξ P = 0 ∧ ∃ i ≤ n, eval (IsConvexMeasureExistsPred2 N κ e i) P ≠ 0) ∨ eval ξ P ≠ 0 ∧ ∀ i < (N + 2) ^ (n + 1), eval (IsConvexMeasureExistsPred2 N κ e i) P = 0)) ∨ ∃ b ≤ n, R n b ≠ 0 ∧ CoreArithmeticNs1946 (R n b - 1) b n (pre e n)
def IsAbsIffPred30 (E : ℕ → ℕ) (R : ℕ → ℕ → ℕ) : Prop := Primrec₂ R ∧ ∀ b, (∀ n, R n b = 0 ∨ R n b = E b + 1) ∧ ∀ᶠ n in atTop, R n b = E b + 1
variable (k) in
def MatrixLinearNs100 (C : ℕ) (w : ι → K) : Prop := ∀ s ≤ Fintype.card ι + 1, ∀ l : Fin s → K, (∀ i, l i ∈ Submodule.span k (range w)) → ¬ AlgebraicIndependent k l →
  ∃ A ≠ (0 : MvPolynomial (Fin s) k), A.totalDegree ≤ C ∧ aeval l A = 0
def CombinatoricsGraphNs884 (m : ℕ) (κ : Fin C → k) (ξ : Fin N → L) (j : K →ₐ[k] L) (η : Fin s ⊕ Fin r → K) (f : Option (Fin r) → K) : Prop := adjoin k (range η) = ⊤ ∧ IsTranscendenceBasis k (η ∘ .inr) ∧
  (AlgebraicIndependent k fun i => f (some i) / f none) ∧ PolynomialRingsNs2228 m (algebraMap k L ∘ κ) ξ (j ∘ η) (j ∘ f) ∧ ∀ o, ¬ ArtinGaloisNs2818 k (η ∘ .inr) m (f o)
end IsCombinatoricsGraphIffPred16
def PolynomialRingsStruct224 (P : ∀ (L : Type) [Field L] [CharZero L], Prop) : Prop := ∀ (L : Type) [Field L] [CharZero L], P L

def IsComputableExistsPred164 : Prop := ∀ E, Computable E → ∃ R, IsAbsIffPred30 E R
def IsPolynomialRingsEventuallyPred18 : Prop := PolynomialRingsStruct224 fun L _ _ => ∀ (ι : Type) [Fintype ι] (y : ι → L) t, (∀ (μ : Type) [Fintype μ] (z : μ → L) (s : ι ↪ μ) b, ∀ b' ≥ b, z ∘ s = y → (Val b y t → Val b' z t) ∧ (IsArtinGaloisExistsPred460 b y t → IsArtinGaloisExistsPred460 b' z t) ∧
    (WittSubspaceNs1056 b y t → WittSubspaceNs1056 b' z t) ∧ ∀ v, ComplexAnalyticNs2 b y t v → ∃ v', v' ∘ s = v ∧ ComplexAnalyticNs2 b' z t v') ∧ ∀ e : ℕ → L, (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, IsArtinGaloisExistsPred460 n (pre e n) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, WittSubspaceNs1056 n (Sum.elim y (pre e n)) t)
def IsPolynomialRingsExistsPred454 : Prop := ∀ E, PolynomialRingsStruct224 fun K _ _ => PolynomialRingsStruct224 fun Ω _ _ => (∀ S : Finset K, Nonempty (Algebra.adjoin ℚ (S : Set K) →ₐ[ℚ] Ω)) → Lang Ω E → Lang K E
def IsComputableExistsPred186 : Prop := ∃ E, Computable E ∧ Lang ℚ E
def MatrixLinearNs748 : Prop := ∀ E, PolynomialRingsStruct224 fun W _ _ => GeneralType ℚ W → Lang W E → Algebra.IsAlgebraic ℚ W
def IsPolynomialRingsEventuallyPred26 : Prop := ∀ E, PolynomialRingsStruct224 fun Ω _ _ => PolynomialRingsStruct224 fun L _ _ => ∀ (φ : Ω →+* L) (e : ℕ → Ω), (∀ b n, CoreArithmeticNs1946 (E b) b n (pre (φ ∘ e) n) → ¬ Lang Ω E) ∧
  (adjoin ℚ (range e) = ⊤ → ¬ Lang Ω E → ∃ b, ∀ᶠ n in atTop, CoreArithmeticNs1946 (E b) b n (pre (φ ∘ e) n))
def IsSubmoduleExistsPred106 : Prop := ∀ E, PolynomialRingsNs2322 fun Ω F L _ _ _ _ _ _ => IsAlgClosed F → Lang Ω E → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ polyIdealPrimeDef F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ polyIdealPrimeDef F ξ ≤ polyIdealPrimeDef F x ∧ P ∉ polyIdealPrimeDef F x) → ∀ W : IntermediateField F L, GeneralType F W → W = ⊥

def IsMvpolyPolyIdealIffPred24 : Prop := MatrixLinearStruct36 fun k K _ _ _ => ∀ (σ : Type) [Fintype σ], (IsAlgClosed k → ∀ P : MvPolynomial σ k, Irreducible (map (algebraMap k K) P) ↔ Irreducible P) ∧
  ∀ η : Option σ → K, AlgebraicIndependent k (η ∘ some) → (∀ χ ∈ polyIdealPrimeDef k η, Irreducible χ → polyIdealPrimeDef k η = Ideal.span {χ}) ∧ (polyIdealPrimeDef k η ≠ ⊥ → ∃ χ ∈ polyIdealPrimeDef k η, Irreducible χ)
def IsPolynomialRingsEqPred940 : Prop := IsMatrixLinearEqPred1128 fun k _ _ _ _ _ _ _ u D => ∀ m f, ArtinGaloisNs2818 k u m f → ¬ ArtinGaloisNs636 D m (fun _ => 1) f
def IsValIffPred16 : Prop := IsMatrixLinearEqPred1128 fun k _ _ _ _ _ _ _ u D => IsAlgClosed k → ∀ m > 0, ∀ f, ¬ ArtinGaloisNs636 D m (fun _ => 1) f → ArtinGaloisNs2818 k u m f
def TensorLiouvilleNs96 : Prop := UniformBounds.IsMatrixLinearEqPred334 fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed k → UniformBounds.WittSubspaceNs64 F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (u : σ → K) m f, ArtinGaloisNs2818 k u m f → ArtinGaloisNs2818 F (j ∘ u) m (j f)
def IsMatrixLinearEqPred658 (P : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], (K →+* ℂ) → ∀ (ι : Type) [Fintype ι], (ι → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] φ (ι : Type) [Fintype ι] y, P k K φ ι y
def IsMvpolyPolyTotDegEventuallyPred : Prop := IsMatrixLinearEqPred658 fun k K _ _ _ _ φ _ _ y => let ψ := φ.comp (algebraMap k K); (∀ n t, WittSubspaceNs1056 n (ψ ∘ y) t → t ∈ ψ.range) ∧ ∀ (σ : Type) [Fintype σ],
  (∀ n (P : MvPolynomial σ ℂ), MatrixLinearNs730 n (ψ ∘ y) P → ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ n ∧ P = map ψ Q) ∧
  ∀ e : ℕ → k, Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k → ∀ Q : MvPolynomial σ k, ∀ᶠ n in atTop, MatrixLinearNs730 n (Sum.elim (ψ ∘ y) (pre (ψ ∘ e) n)) (map ψ Q)
def IsPolynomialRingsEqPred1386 : Prop := IsMatrixLinearEqPred658 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) n m f, adjoin k (range η) = ⊤ → IsTranscendenceBasis k (η ∘ .inr) →
  PolynomialRingsNs1260 n (φ ∘ algebraMap k K ∘ y) (φ ∘ η) m (φ f) → ArtinGaloisNs2818 k (η ∘ .inr) m f
def IsPolynomialRingsEventuallyPred : Prop := IsMatrixLinearEqPred658 fun k K _ _ _ _ φ _ _ y => ∀ s r (η : Fin s ⊕ Fin r → K) m f (e : ℕ → k), adjoin k (range η) = ⊤ → Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) k →
  ArtinGaloisNs2818 k (η ∘ .inr) m f → ∀ᶠ n in atTop, PolynomialRingsNs1260 n (Sum.elim (φ ∘ algebraMap k K ∘ y) (pre (φ ∘ algebraMap k K ∘ e) n)) (φ ∘ η) m (φ f)

def MvpolyPolyStruct108 : Prop := LinearRecurrenceNatNs8 fun σ C => ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
  UniformBounds.GeneralPosition.CutOutInWeight σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → (∀ i, (a i).totalDegree ≤ σ) → b.totalDegree ≤ σ → MatrixLinearNs100 k C fun i => aeval ξ (a i) / aeval ξ b
def IsLinIndepSumLePred : Prop := LinearRecurrenceNatNs8 fun σ c => ∀ N ≤ σ, ∀ m ≤ σ, IsMatrixLinearEqPred1128 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ UniformBounds.coreArithmeticDef_62 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ σ ∧ aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, ArtinGaloisNs636 D m (fun O => UniformBounds.ht ξ O ^ (2 * N * m)) g → d * g ∈ Submodule.span k (insert 1 (range ξ)) ^ c
def IsPolynomialRingsExistsPred314 : Prop := LinearRecurrenceNatNs8 fun σ C => σ ≤ C ∧ ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (α : Fin σ → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → Dominates σ X →
  ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra k K) (_ : Algebra k L) (j : K →ₐ[k] L) (ξ : Fin N → L) (κ : Fin C → k), ∃ r ≤ σ, ∃ m ≤ σ, ∃ (η : Fin σ ⊕ Fin r → K) (f : _),
    CombinatoricsGraphNs884 m κ ξ j η f ∧ range α ⊆ range κ ∧ ∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0

def IsPolynomialRingsEqPred1440 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ E b n (y : ∀ a, ι a → ℂ), PolynomialRingsNs1072 Γ E → PolynomialRingsNs1072 Γ b → PolynomialRingsNs1072 Γ n → IsPolynomialRingsEqPred490 Γ y → PolynomialRingsNs1076 Γ fun a => CoreArithmeticNs1946 (E a) (b a) (n a) (y a)
def IsPolynomialRingsEqPred624 : Prop := IsPolynomialRingsEqPred1400 fun Γ ι _ _ => ∀ n m s r (y : ∀ a, ι a → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ m → PolynomialRingsNs1072 Γ s → PolynomialRingsNs1072 Γ r → IsPolynomialRingsEqPred490 Γ y → IsPolynomialRingsEqPred490 Γ η → WittSubspaceNs282 Γ f →
  PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs1260 (n a) (y a) (η a) (m a) (f a)
def IsPolynomialRingsEqPred792 : Prop := ∀ (Γ : CoreArithmeticNs2664) R n m C N s r (κ : ∀ a, Fin (C a) → ℂ) (e : Γ.α → ℕ → ℂ) (ξ : ∀ a, Fin (N a) → ℂ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) f, Primrec₂ R → PolynomialRingsNs1072 Γ n → PolynomialRingsNs1072 Γ m → PolynomialRingsNs1072 Γ C → PolynomialRingsNs1072 Γ N → PolynomialRingsNs1072 Γ s → PolynomialRingsNs1072 Γ r →
  IsPolynomialRingsEqPred490 Γ κ → IsPolynomialRingsEqPred490 Γ e → IsPolynomialRingsEqPred490 Γ ξ → IsPolynomialRingsEqPred490 Γ η → IsPolynomialRingsEqPred490 Γ f → PolynomialRingsNs1076 Γ fun a => PolynomialRingsNs2228 (m a) (κ a) (ξ a) (η a) (f a) → CoreArithmeticNs96 R (n a) (m a) (κ a) (e a) (ξ a) (η a) (f a)
def IsPolynomialRingsEqPred328 (P : ℕ → ((ℕ → ℕ → ℕ) → ℕ → Prop) → Prop) : Prop := ∀ m C N s r (κ : Fin C → ℂ) e (ξ : Fin N → ℂ) (η : Fin s ⊕ Fin r → ℂ) f, PolynomialRingsNs2228 m κ ξ η f → P (m + C + N + s + r) fun R n => CoreArithmeticNs96 R n m κ e ξ η f
def IsPolynomialRingsExistsPred166 : Prop := ∀ E R, IsAbsIffPred30 E R → IsPolynomialRingsEqPred328 fun _ O => ∃ n, O R n
def CoreArithmeticNs2106 : Prop := ∀ E R, IsAbsIffPred30 E R → LinearRecurrenceNatNs8 fun σ c => IsPolynomialRingsEqPred328 fun s O => s ≤ σ → ∃ n ≤ c, O R n
def IsPolynomialRingsEqPred1548 : Prop := IsPolynomialRingsExistsPred166 → CoreArithmeticNs2106

def Core (h : ∀ (L : Type) [Field L], Prop) : Prop := LinearRecurrenceNatNs8 fun σ c => ArtinGaloisStruct382 fun k _ => ∀ (K L : Type) [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) m C N s r (κ : Fin C → k) (ξ : Fin N → L)
  (η : Fin s ⊕ Fin r → K) f, h L → m + C + N + s + r ≤ σ → CombinatoricsGraphNs884 m κ ξ j η f → PolynomialRingsStruct224 fun Ω _ _ => ∀ (ρ : Ω →+* k) (e : ℕ → Ω), PolynomialRingsNs1702 ℚ Ω → (∀ i, polyIdealPrimeDef k ξ ≤ polyIdealPrimeDef k (IsConvexMeasureExistsPred2 N κ (ρ ∘ e) i)) →
    ∃ n ≤ c, ∃ P ∉ polyIdealPrimeDef k ξ, P.totalDegree ≤ n ∧ ∀ i < (N + 2) ^ (n + 1), eval (IsConvexMeasureExistsPred2 N κ (ρ ∘ e) i) P = 0
def IsLogNeZeroPred6 : Prop := CoreArithmeticNs2106 → Core fun L _ => Nonempty (L →+* ℂ)
def IsPolynomialRingsEqPred946 : Prop := (Core fun L _ => Nonempty (L →+* ℂ)) → Core fun _ _ => True
def IsMatrixLinearEqPred862 : Prop := IsPolynomialRingsExistsPred314 → (Core fun _ _ => True) → Uniform2
def IsMvpolyPolyDerivEqZeroPred4 : Prop := ArtinGaloisStruct382 fun k _ => ∀ N σ δ (F : MvPolynomial (Fin N) k), 3 ≤ N → N ≤ σ → N < δ → F.IsHomogeneous δ → (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → Dominates σ {x | eval x F = 0}
def IsMatrixLinearEqPred1446 : Prop := LinearRecurrenceNatNs8 fun σ B => ArtinGaloisStruct382 fun k _ => ∀ N ≤ σ, ∀ X : Set (Fin N → k), UniformBounds.GeneralPosition.CutOutInWeight σ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z
def IsPolynomialRingsExistsPred364 : Prop := IsMatrixLinearEqPred1446 → Uniform2 → CombinatoricsGraphNs30 ∧ Count2
theorem ideal_exists_of_prime_lem (matrix_linear_eq_lem_14106 : IsPolynomialRingsExistsPred314) (qc : IsPolynomialRingsExistsPred166) (qs : IsPolynomialRingsEqPred1548) (snd : IsLogNeZeroPred6) (polynomial_rings_eq_lem_3938 : IsPolynomialRingsEqPred946) (top : IsMatrixLinearEqPred862) (core_arithmetic_eq_lem_9086 : IsMvpolyPolyDerivEqZeroPred4) (cmp : IsMatrixLinearEqPred1446) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) : Quantitative :=
  have u := top matrix_linear_eq_lem_14106 (polynomial_rings_eq_lem_3938 (snd (qs qc)))
  ⟨u, u.imp fun _ h => ⟨h.1, fun k _ _ _ σ N l t a K b X c F δ n d o s e => h.2 k σ N l t a K b X c (e ▸ core_arithmetic_eq_lem_9086 k N σ δ F n l d o s)⟩, polynomial_rings_iff_lem_290 cmp u⟩
end UniformPoints2
