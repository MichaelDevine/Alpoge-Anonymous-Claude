import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
set_option autoImplicit false

namespace MatrixLinearNs2160.MatrixLinearNs718
open IntermediateField Filter ArtinGaloisNs3042 Submodule
noncomputable section
section
variable {k K L σ : Type} [Field k] [Field K] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
structure MatrixLinearNs718 (z : σ → L) (D : σ → Derivation k L L) : Prop where
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
  ind : AlgebraicIndependent k z
  fin : FiniteDimensional (adjoin k (Set.range z)) L
  sep : Algebra.IsSeparable (adjoin k (Set.range z)) L
def matrix_linear_eq_lem_128 (D : σ → Derivation k L L) (h : σ → L) : L := (Matrix.of fun a b => D a (h b)).det
def matrixLinearDef_180 (α : K →+* L) (g : L) : K := letI := α.toAlgebra; Algebra.trace K L g
structure MatrixLinearNs240 (p : ℕ) (z : σ → L) (C : L →+ L) : Prop where
  gen : ∀ g, ∃ h : (σ → Fin p) → L, g = ∑ α, h α ^ p * ∏ i, z i ^ (α i).1
  lin : ∀ a b, C (a ^ p * b) = a * C b
  mon : ∀ α : σ → Fin p, C (∏ i, z i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0
end
def IsMatrixLinearEqPred658 (P : ∀ (_ : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ], (σ → L) → (σ → Derivation k L L) → Prop) :
    Prop := ∀ (p : ℕ) (k L σ : Type) [Field k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] [CharP k p] [PerfectField k] z D,
  p.Prime → MatrixLinearNs718 z D → P p k L σ z D
def IsMatrixLinearExistsPred424 : Prop := IsMatrixLinearEqPred658 fun p _ _ _ _ _ _ _ _ z _ => ∃ C, MatrixLinearNs240 p z C
def IsDetExistsPred26 : Prop := IsMatrixLinearEqPred658 fun p _ _ _ _ _ _ _ _ z D => ∀ C h, MatrixLinearNs240 p z C → matrix_linear_eq_lem_128 D h ≠ 0 → ∃ C', MatrixLinearNs240 p h C' ∧ ∀ g, C (g * matrix_linear_eq_lem_128 D h) = C' g * matrix_linear_eq_lem_128 D h
def IsDerivNormExistsPred6 : Prop := ∀ (p : ℕ) (K L σ : Type) [Field K] [Field L] [Fintype σ] [DecidableEq σ] [CharP K p] (α : K →+* L) (z : σ → K) C C',
  p.Prime → MatrixLinearNs240 p z C → MatrixLinearNs240 p (α ∘ z) C' → (∀ a, C' (α a) = α (C a)) ∧ ∀ g, matrixLinearDef_180 α (C' g) = C (matrixLinearDef_180 α g)

structure MatrixLinearNs1586 where (q κ M δ c d D : ℕ)
structure ArtinGaloisNs818 (ν : MatrixLinearNs1586) (Ω Y R : Type) [Field Ω] [Field R] [Algebra Ω R] where
  t : Fin ν.q → Ω
  y : Fin ν.κ → Y
  x : Fin (ν.M + 1) → R
  m : Fin ν.D → R
  φ : R →ₐ[Ω] R
  lam : R
  τ : R →ₗ[Ω] R
namespace ArtinGaloisNs818
variable {ν : MatrixLinearNs1586} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : ArtinGaloisNs818 ν Ω Y R)
def V : Submodule Ω R := span Ω (Set.range S.x)
def P : Submodule Ω R := span Ω (insert 1 (Set.range (algebraMap Y R ∘ S.y)))
def IsMatrixLinearNeZeroPred50 : Submodule Ω R := span Ω (Set.range fun i => S.lam * S.φ (S.x i))
def z : Fin ν.q ⊕ Fin ν.κ → R := algebraMap Y R ∘ Sum.elim (algebraMap Ω Y ∘ S.t) S.y
def T (a : ℕ) : R →ₗ[Ω] R := S.τ ∘ₗ LinearMap.mulLeft Ω (S.lam⁻¹ ^ a)
def E : ℕ → ℕ → Submodule Ω R
  | 0, a => S.V ^ (a - (ν.κ + 1))
  | n + 1, a => S.V ^ (a - (ν.κ + 1)) ⊔ (E n (a * ν.δ)).map (S.T a)
structure ConvexMeasureSitesNs2 (k : Type) [Field k] [Algebra k Ω] [Algebra k Y] [Algebra k R] : Prop where
  tow : IsScalarTower Ω Y R ∧ IsScalarTower k Ω Y ∧ IsScalarTower k Y R
  two : 2 ≤ ν.δ
  fr : (∃ D, MatrixLinearNs718 (k := k) S.t D) ∧ (∃ D, MatrixLinearNs718 (k := k) (Sum.elim (algebraMap Ω Y ∘ S.t) S.y) D) ∧
    ∃ D, MatrixLinearNs718 (k := k) S.z D ∧ matrix_linear_eq_lem_128 D (S.φ ∘ S.z) ≠ 0 ∧ ∀ g, S.τ g = matrixLinearDef_180 (S.φ : R →+* R) (g / matrix_linear_eq_lem_128 D (S.φ ∘ S.z))
  lin : insert 1 (Set.range (algebraMap Y R ∘ S.y)) ⊆ span k (Set.range S.x)
  top : adjoin Ω (Set.range S.y) = ⊤
  bas : LinearIndependent Y S.m ∧ span Y (Set.range S.m) = ⊤ ∧ ∀ l, S.m l ∈ S.V ^ ν.d
  int : S.V ^ (ν.c + 1) ≤ S.P * S.V ^ ν.c ∧ ∀ j ≤ ν.c, ∀ g ∈ S.V ^ j, algebraMap Y R (Algebra.trace Y R g) ∈ S.P ^ j
  matrix_linear_eq_of_mvpoly_poly_lem_274 : S.lam ≠ 0 ∧ S.τ ≠ 0 ∧ S.IsMatrixLinearNeZeroPred50 ≤ S.V ^ ν.δ ∧ S.V ^ (ν.c + ν.δ) ≤ S.IsMatrixLinearNeZeroPred50 * S.V ^ ν.c
structure Full (a n e : ℕ) : Prop where
  le : ν.κ + 1 ≤ a
  artin_galois_exists_of_submodule_lem : ∀ j ≤ ν.c, (S.V ^ ((a + j) * ν.δ - a) * S.E n a).map (S.T (a + j)) ≤ S.V ^ j * S.E n a
  del : ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧ ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1))
variable {L : Type} [Field L] [Algebra Ω L] {m : ℕ} (ι : Fin m → R →ₐ[Ω] L)
def Z : Fin ν.q ⊕ Fin m × Fin ν.κ → L := Sum.elim (algebraMap Ω L ∘ S.t) fun i => ι i.1 (algebraMap Y R (S.y i.2))
variable (k : Type) [Field k] [Algebra k L]
def G {l : ℕ} (X : Fin l → R) (j j' : ℕ) : Submodule k L :=
  span k (insert 1 (Set.range (algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span k (Set.range (ι i ∘ X)) ^ j'
end ArtinGaloisNs818
def IsMatrixLinearEqPred320 (ν : MatrixLinearNs1586) (k : Type) [Field k] (P : ∀ {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
    [Algebra k Ω], ArtinGaloisNs818 ν Ω Y R → Prop) : Prop := ∀ (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  [Algebra k Ω] [Algebra k Y] [Algebra k R] (S : ArtinGaloisNs818 ν Ω Y R), S.ConvexMeasureSitesNs2 k → P S
def IsMvpolyPolyMatrixEventuallyPred : Prop := ∀ ν, IsMatrixLinearEqPred320 ν ℚ fun S => ∃ a n e, S.Full a n e ∧ S.Full (a + 1) n e ∧ S.E n (a + 1) = S.V * S.E n a
def WittSubspaceNs42 {ν : MatrixLinearNs1586} {Ω Y R : Type} [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] (S : ArtinGaloisNs818 ν Ω Y R) (p a n : ℕ) :
    Prop := ∀ C, MatrixLinearNs240 p S.z C → (∀ g ∈ S.V ^ (a * p - (ν.κ + 1)), C g ∈ S.E n a) ∧ ∀ h ∈ S.E n a,
  ∃ g ∈ S.V ^ (a * p - (ν.κ + 1)), ∀ c : Ω, C (c • g) = C (c • ∏ i, algebraMap Y R (S.y i) ^ (p - 1)) * h
def MvpolyPolyAnalyticStruct4 : Prop := ∀ ν a n e, ∀ᶠ p in atTop, p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k],
  IsMatrixLinearEqPred320 ν k fun S => S.Full a n e → WittSubspaceNs42 S p a n
def IsMatrixEventuallyPred2 : Prop := ∀ ν (p a n : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] [PerfectField k], IsMatrixLinearEqPred320 ν k fun {Ω _ R _ _ _ _ _ _ _} S =>
  WittSubspaceNs42 S p a n → ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R)
    (s c j r : ℕ) C, MatrixLinearNs240 p (S.Z ι) C → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → p = s * j + r → c + ν.κ + 1 ≤ a * r →
      span Ω (C '' (S.G ι k X (ν.q * s) a ^ j * S.G ι k S.x (ν.q * r) (a * r - (ν.κ + 1)) :)) = ∏ i, (S.E n a).map (ι i).toLinearMap

section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) (W' : ValuationSubring K')
def PolynomialRingsNs1156 : Type := IsLocalRing.ResidueField W
instance : Field (PolynomialRingsNs1156 W) := inferInstanceAs (Field (IsLocalRing.ResidueField W))
open Classical in
def matrixLinearDef_666 (a : K) : PolynomialRingsNs1156 W := if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0
def MatrixLinearNs540 (α : K →+* K') (β : PolynomialRingsNs1156 W →+* PolynomialRingsNs1156 W') : Prop := W'.comap α = W ∧ ∀ a, β (matrixLinearDef_666 W a) = matrixLinearDef_666 W' (α a)
class ArtinGaloisNs2824 [Algebra K K'] where
  β : PolynomialRingsNs1156 W →+* PolynomialRingsNs1156 W'
  mvpoly_poly_le_lem_86 : MatrixLinearNs540 W W' (algebraMap K K') β
instance [Algebra K K'] [o : ArtinGaloisNs2824 W W'] : Algebra (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') := o.β.toAlgebra
def IsPolynomialRingsExistsPred102 [Algebra K K'] [ArtinGaloisNs2824 W W'] (U : Submodule K K') : Submodule (PolynomialRingsNs1156 W) (PolynomialRingsNs1156 W') := span _ (matrixLinearDef_666 W' '' U)
variable (K) in
class PolynomialRingsNs1660 : Prop extends CharZero K where
  fg : (⊤ : IntermediateField ℚ K).FG
  reg : ∀ a : K, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ K)
end
def CombinatoricsGraphNs812 : Filter ℕ := atTop ⊓ principal {p | p.Prime}
abbrev CoreArithmeticNs2910 := ∀ (K : Type) [Field K], ℕ → ValuationSubring K
structure PolynomialRingsNs6 (W : CoreArithmeticNs2910) : Prop where
  matrix_linear_eventually_lem_106 : ∀ᶠ p in CombinatoricsGraphNs812, (W ℚ p).valuation p < 1
  mem : ∀ (K : Type) [Field K] [PolynomialRingsNs1660 K] (a : K), ∀ᶠ p in CombinatoricsGraphNs812, a ∈ W K p
  map : ∀ (K K' : Type) [Field K] [Field K'] [PolynomialRingsNs1660 K] [PolynomialRingsNs1660 K'] (α : K →+* K'), ∀ᶠ p in CombinatoricsGraphNs812, (W K' p).comap α = W K p
  ind : ∀ (K K' ι : Type) [Field K] [Field K'] [PolynomialRingsNs1660 K] [PolynomialRingsNs1660 K'] [Algebra K K'] [Finite ι] (g : ι → K'), LinearIndependent K g →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], LinearIndependent (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) ∘ g)
  matrix_linear_mem_lem_1406 : ∀ (K ι : Type) [Field K] [PolynomialRingsNs1660 K] [Finite ι] (z : ι → K), AlgebraicIndependent ℚ z →
    ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ℚ p) (W K p)], AlgebraicIndependent (PolynomialRingsNs1156 (W ℚ p)) (matrixLinearDef_666 (W K p) ∘ z)
def ArtinGaloisStruct8 : Prop := ∃ W, PolynomialRingsNs6 W
def IsArtinGaloisEqPred2076 (P : ∀ (_ : CoreArithmeticNs2910) (K K' : Type) [Field K] [Field K'] [PolynomialRingsNs1660 K] [PolynomialRingsNs1660 K'] [Algebra K K'], Prop) : Prop :=
  ∀ W, PolynomialRingsNs6 W → ∀ (K K' : Type) [Field K] [Field K'] [PolynomialRingsNs1660 K] [PolynomialRingsNs1660 K'] [Algebra K K'], P W K K'
def IsSubmoduleIffPred48 : Prop := IsArtinGaloisEqPred2076 fun W K K' _ _ _ _ _ => (∀ᶠ p in CombinatoricsGraphNs812, Nonempty (ArtinGaloisNs2824 (W K p) (W K' p)) ∧ CharP (PolynomialRingsNs1156 (W K p)) p ∧ PerfectField (PolynomialRingsNs1156 (W ℚ p))) ∧
  (∀ p [ArtinGaloisNs2824 (W K p) (W K' p)] U a, a ∈ IsPolynomialRingsExistsPred102 (W K p) (W K' p) U ↔ ∃ g ∈ U, g ∈ W K' p ∧ matrixLinearDef_666 _ g = a) ∧
  (∀ s : Set K', s.Finite → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (span K s) = span _ (matrixLinearDef_666 _ '' s) ∧
    (adjoin K s = ⊤ → adjoin (PolynomialRingsNs1156 (W K p)) (matrixLinearDef_666 (W K' p) '' s) = ⊤)) ∧
  ∀ U U' : Submodule K K', U.FG → U'.FG → (∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)], IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U * U') = IsPolynomialRingsExistsPred102 _ _ U * IsPolynomialRingsExistsPred102 _ _ U' ∧
    IsPolynomialRingsExistsPred102 (W K p) (W K' p) (U ⊔ U') = IsPolynomialRingsExistsPred102 _ _ U ⊔ IsPolynomialRingsExistsPred102 _ _ U' ∧ (IsPolynomialRingsExistsPred102 (W K p) (W K' p) U ≤ IsPolynomialRingsExistsPred102 _ _ U' → U ≤ U')) ∧
    ∀ T : K' →ₗ[K] K', ∀ᶠ p in CombinatoricsGraphNs812, ∀ g ∈ U, g ∈ W K' p → T g ∈ W K' p ∧
      (matrixLinearDef_666 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ matrixLinearDef_666 (W K' p) g' = matrixLinearDef_666 _ g)
def IsFinrankEventuallyPred2 : Prop := IsArtinGaloisEqPred2076 fun W K K' _ _ _ _ _ => (FiniteDimensional K K' → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W K p) (W K' p)],
    Module.finrank (PolynomialRingsNs1156 (W K p)) (PolynomialRingsNs1156 (W K' p)) = Module.finrank K K' ∧ ∀ a ∈ W K' p, Algebra.trace K K' a ∈ W K p ∧
      Algebra.trace (PolynomialRingsNs1156 (W K p)) _ (matrixLinearDef_666 (W K' p) a) = matrixLinearDef_666 _ (Algebra.trace K K' a)) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D, MatrixLinearNs718 (k := ℚ) z D → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ℚ p) (W K p)],
    ∃ D', MatrixLinearNs718 (k := PolynomialRingsNs1156 (W ℚ p)) (matrixLinearDef_666 (W K p) ∘ z) D' ∧ ∀ i, ∀ a ∈ W K p, D i a ∈ W K p ∧ D' i (matrixLinearDef_666 _ a) = matrixLinearDef_666 _ (D i a)
def IsMatrixLinearEventuallyPred32 : Prop := ∀ W, PolynomialRingsNs6 W → ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [PolynomialRingsNs1660 Ω] [PolynomialRingsNs1660 Y] [PolynomialRingsNs1660 R] [Algebra Ω R] [Algebra Ω Y]
  [Algebra Y R] (S : ArtinGaloisNs818 ν Ω Y R), S.ConvexMeasureSitesNs2 ℚ → S.Full a n e → ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W Ω p) (W R p)] [ArtinGaloisNs2824 (W Ω p) (W Y p)] [ArtinGaloisNs2824 (W Y p) (W R p)]
    [ArtinGaloisNs2824 (W ℚ p) (W Ω p)] [ArtinGaloisNs2824 (W ℚ p) (W Y p)] [ArtinGaloisNs2824 (W ℚ p) (W R p)], ∃ S' : ArtinGaloisNs818 ν (PolynomialRingsNs1156 (W Ω p)) (PolynomialRingsNs1156 (W Y p)) (PolynomialRingsNs1156 (W R p)),
      S'.ConvexMeasureSitesNs2 (PolynomialRingsNs1156 (W ℚ p)) ∧ S'.Full a n e ∧ S'.t = matrixLinearDef_666 _ ∘ S.t ∧ S'.y = matrixLinearDef_666 _ ∘ S.y ∧ S'.x = matrixLinearDef_666 _ ∘ S.x ∧ S'.E n a = IsPolynomialRingsExistsPred102 _ _ (S.E n a)

section
variable {L σ : Type} [Field L] [PolynomialRingsNs1660 L] [Fintype σ] [DecidableEq σ]
def CoreArithmeticNs3170 (W : CoreArithmeticNs2910) (z : σ → L) (s : ℕ) (G : Submodule ℚ L) (I : Finset ℕ) (H : ℕ → Submodule ℚ L) (U : Set L) : Prop :=
  ∀ᶠ p in CombinatoricsGraphNs812, ∀ [ArtinGaloisNs2824 (W ℚ p) (W L p)] C, MatrixLinearNs240 p (matrixLinearDef_666 (W L p) ∘ z) C → ∀ j, ∀ r ∈ I, p = s * j + r →
    ∀ g ∈ IsPolynomialRingsExistsPred102 (W ℚ p) (W L p) G ^ j * IsPolynomialRingsExistsPred102 _ _ (H r), C g ∈ matrixLinearDef_666 (W L p) '' U
def CoreArithmeticNs1746 {L σ : Type} [Field L] [CharZero L] (O : ValuationSubring L) (u : σ → L) (i : σ) : Prop := Over ℚ O ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial {j // j ≠ i} ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun j => u j.1) P) = 1
end
def IsPolynomialRingsEqPred1216 (P : ∀ {L σ : Type} [Field L] [PolynomialRingsNs1660 L] [Fintype σ] [DecidableEq σ], (σ → L) → ℕ → Submodule ℚ L → Finset ℕ → (ℕ → Submodule ℚ L) →
    (Set L → Prop) → Prop) : Prop := ∀ W, PolynomialRingsNs6 W → ∀ (L σ : Type) [Field L] [PolynomialRingsNs1660 L] [Fintype σ] [DecidableEq σ] (z : σ → L) D s G I H,
  MatrixLinearNs718 (k := ℚ) z D → 0 < s → G.FG → (∀ r, (H r).FG) → P z s G I H (CoreArithmeticNs3170 W z s G I H)
def IsNcardExistsPred28 : Prop := IsPolynomialRingsEqPred1216 fun {L _ _ _ _ _} _ _ _ _ _ ArtinGaloisNs636 => ∃ M : Submodule ℚ L, M.FG ∧ ArtinGaloisNs636 M
def IsFinrankLogAbsExistsPred : Prop := IsPolynomialRingsEqPred1216 fun {L _ _ _ _ _} z s G I H ArtinGaloisNs636 => ∀ (M : Submodule ℚ L) O u i D (w : L), M.FG → ArtinGaloisNs636 M → MatrixLinearNs718 (k := ℚ) u D → CoreArithmeticNs1746 O u i →
  w ≠ 0 → (∀ g ∈ G, O.valuation g < O.valuation w) ∨ ((∀ g ∈ G, O.valuation g ≤ O.valuation w) ∧ ∀ r ∈ I, ∀ η ∈ H r,
    O.valuation (η * matrix_linear_eq_lem_128 D z * u i) ^ s < O.valuation w ^ r) → ∀ g ∈ M, O.valuation (g * matrix_linear_eq_lem_128 D z * u i) ^ s < O.valuation w ∨
      ∃ M' < M, ArtinGaloisNs636 M'
def PolynomialRingsNs1500 : Prop := IsPolynomialRingsEqPred1216 fun {L _ _ _ _ _} _ _ _ _ _ ArtinGaloisNs636 => ∀ (M : Submodule ℚ L) (Ω : Type) [Field Ω] [PolynomialRingsNs1660 Ω] [Algebra Ω L] (U : Submodule Ω L),
  M.FG → U.FG → ArtinGaloisNs636 M → ArtinGaloisNs636 U → ArtinGaloisNs636 (M ∩ U)
def MatrixLinearNs84 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] O (u z : σ → L) i D, MatrixLinearNs718 (k := ℚ) u D → CoreArithmeticNs1746 O u i →
  O.valuation (matrix_linear_eq_lem_128 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (matrix_linear_eq_lem_128 D z * u i) < 1)
def IsMatrixLinearExistsPred196 : Prop := ∀ ν a n e (Ω Y R : Type) [Field Ω] [Field Y] [Field R] [PolynomialRingsNs1660 Ω] [PolynomialRingsNs1660 Y] [PolynomialRingsNs1660 R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R]
  (S : ArtinGaloisNs818 ν Ω Y R), S.ConvexMeasureSitesNs2 ℚ → S.Full a n e → ∀ (L : Type) [Field L] [PolynomialRingsNs1660 L] [Algebra Ω L] m (ι : Fin m → R →ₐ[Ω] L) l (X : Fin l → R) (s c l' : ℕ)
  (b : Fin l' → Ω), (∃ D, MatrixLinearNs718 (k := ℚ) (S.Z ι) D) → 0 < s → span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c) → Set.range S.t ⊆ Set.range b →
  (∀ O : ValuationSubring R, Over ℚ O → (∀ j, algebraMap Ω R (b j) ∈ O) → valDef_34 O S.x ^ s ≤ valDef_34 O X) →
  ∃ M : Set L, span Ω M = ∏ i, (S.E n a).map (ι i).toLinearMap ∧ ∀ g ∈ M, ∀ O u i D, MatrixLinearNs718 (k := ℚ) u D → CoreArithmeticNs1746 O u i →
    O.valuation (g * matrix_linear_eq_lem_128 D (S.Z ι) * u i) ^ s < max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, valDef_34 O (ι j ∘ X) ^ a
def IsMatrixLinearEqPred730 : Prop := IsMatrixLinearExistsPred424 → MvpolyPolyAnalyticStruct4 → IsMatrixEventuallyPred2 → ArtinGaloisStruct8 → IsSubmoduleIffPred48 → IsFinrankEventuallyPred2 → IsMatrixLinearEventuallyPred32 → IsNcardExistsPred28 → IsFinrankLogAbsExistsPred → PolynomialRingsNs1500 → MatrixLinearNs84 → IsMatrixLinearExistsPred196
def IsMatrixLinearEqPred1170 : Prop := IsMvpolyPolyMatrixEventuallyPred → IsMatrixLinearExistsPred196 → MatrixDetSumStruct18

end
end MatrixLinearNs2160.MatrixLinearNs718
