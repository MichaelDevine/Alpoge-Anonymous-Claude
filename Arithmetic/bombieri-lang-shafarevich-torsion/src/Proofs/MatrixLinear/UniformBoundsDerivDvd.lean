import Proofs.MatrixLinear.UniformBoundsArtinGaloisNs1316

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {k Ω R L κ τ ι I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
def deriv_dvd_lem (D : κ → R → R) (f : Option κ → R) : R := (Matrix.of fun a b : Option κ => a.elim (f b) fun a => D a (f b)).det
variable (Ω) in
def coreArithmeticDef_62 (x : ι → R) : Submodule Ω R := span Ω (range x)
variable (Ω) in
def ArtinGaloisNs2734 (D : κ → R → R) (x : ι → R) : Submodule Ω R := coreArithmeticDef_62 Ω fun J : Option κ → ι => deriv_dvd_lem D (x ∘ J)
variable (Ω) in
structure MatrixLinearNs1644 (y : κ → R) (D : κ → R → R) (x : ι → R) (θ : R) (e N : ℕ) : Prop where
  mem : insert 1 (range y) ⊆ range x
  top : adjoin Ω (range x) = ⊤
  ne : θ ≠ 0
  pos : 0 < e
  cert : span Ω {θ} * coreArithmeticDef_62 Ω x ^ (N + e * (Fintype.card κ + 1) + 1) ≤ ArtinGaloisNs2734 Ω D x ^ e * coreArithmeticDef_62 Ω x ^ N
variable (Ω) in
def IsMultiplicativeSpectrumPoint (D : κ → R → R) (x : ι → R) (θ : R) (a w : ℕ) : Submodule Ω R := span Ω {θ ^ a} * ArtinGaloisNs2734 Ω D x ^ w * coreArithmeticDef_62 Ω x ^ (a - w * (Fintype.card κ + 1))
def Chain2 (δ : τ → R → R) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (ρ : ℕ) : Prop :=
  ∀ i < ρ, ∀ v ∈ V, ∀ η ∈ K i, v * η ∈ K (i + 1) ∧ ∀ a, δ a v * η ∈ K (i + 1) ∧ v * δ a η ∈ K (i + 1)
variable [Algebra Ω L] [Fintype I] [DecidableEq I]
def Z (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) : τ ⊕ I × κ → L := Sum.elim (algebraMap Ω L ∘ t) fun p => ι p.1 (y p.2)
variable (k) in
def CoreArithmeticNs3170 [Algebra k L] (t : τ → Ω) (y : κ → R) (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, ArtinGaloisNs1316 (k := k) (Z t y ι) D → ArtinGaloisNs636 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
variable {r : ℕ} (ψ : Fin r → R) {Λ : Type} [Fintype Λ] (j : Λ × Fin r → R →ₐ[Ω] L)
def matrix_linear_le_of_matrix_lem_2 : L := ∏ l, (Matrix.of fun a b => j (l, a) (ψ b)).det
variable (k) in
def Φ [Algebra k L] : IntermediateField k L := adjoin k (range fun π : Equiv.Perm (Λ × Fin r) => matrix_linear_le_of_matrix_lem_2 ψ (j ∘ π) / matrix_linear_le_of_matrix_lem_2 ψ j)
variable (Ω) in
def IsArtinGaloisExistsPred242 : Prop := 0 < r ∧ LinearIndependent Ω ψ ∧ adjoin Ω {a | ∃ i i', a = ψ i / ψ i'} = ⊤
end IsCombinatoricsGraphIffPred16
def IsPolynomialRingsEqPred1150 (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D, ArtinGaloisNs k Ω → IsTranscendenceBasis k t → ArtinGaloisNs1316 y D → CoreArithmeticNs184 Ω R → GeneralType Ω R → p Ω R τ κ t y D
def IsMatrixLinearPropPred30 (k Ω R I : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Fintype I]
    (p : ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] ι, MatrixLinearDefsNs2 ι → p L ι
def MatrixLinearStruct70 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k], p k

def IsMatrixLinearExistsPred516 : Prop := IsMatrixLinearEqPred1128 fun Ω R _ _ _ _ _ _ y D => GeneralType Ω R → ∃ (M : ℕ) (x : Fin M → R) (θ : R) (e N : ℕ), MatrixLinearNs1644 Ω y (D ·) x θ e N
def IsCardLePred120 : Prop := IsMatrixLinearEqPred1128 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, MatrixLinearNs1644 Ω y (D ·) x θ e N → GeneralType Ω R ∧
  ∀ a w, w * (Fintype.card κ + 1) ≤ a → ∀ g ∈ IsMultiplicativeSpectrumPoint Ω (D ·) x θ a w, ArtinGaloisNs636 D (e * a + w) (fun _ => 1) g
def IsMatrixLinearEqPred290 : Prop := IsMatrixLinearExistsPred516 → IsCardLePred120 → MvpolyPolyCoeffStruct60 → IsFinrankExistsPred134 → IsTotDegExistsPred4 → IsMatrixLinearEqPred1966 → MatrixLinearNs2428
def IsCardProdExistsPred2 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1150 k fun Ω R _ κ _ _ _ _ _ _ _ _ _ _ t y D => ∀ M (x : Fin M → R) θ e N, MatrixLinearNs1644 Ω y (D ·) x θ e N → ∀ a w, w * (Fintype.card κ + 1) ≤ a →
  ∀ U ≤ IsMultiplicativeSpectrumPoint Ω (D ·) x θ a w, ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), coreArithmeticDef_62 Ω g = U ∧ range t ⊆ range b ∧
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, IsMatrixLinearPropPred30 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, CoreArithmeticNs3170 k t y ι (e * a + w) c b (∏ i, ι i (g (J i)))
def IsMvpolyPolyMatrixEventuallyPred : Prop := IsMatrixLinearEqPred1128 fun Ω R _ _ _ _ _ _ y D => ∀ (ι : Type) [Fintype ι] (x : ι → R), ∃ δ ≠ 0, ∃ (c n : ℕ) (μ : Fin n → R), ∀ m a g,
  ArtinGaloisNs636 D m (fun O => ht x O ^ a) g → δ ^ (m + a + 1) * g ∈ span Ω (insert 1 (range y)) ^ (c * (m + a + 1)) * coreArithmeticDef_62 Ω μ
def FinrankSubmoduleStruct2 : Prop := IsMatrixLinearEqPred1128 fun Ω R κ _ _ _ _ _ y D => ∀ M (x : Fin M → R) θ e N, MatrixLinearNs1644 Ω y (D ·) x θ e N → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) m ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → 0 < m → ∃ (l : ℕ) (K : ℕ → Submodule Ω R), ρ * (Fintype.card κ + 1) ≤ l ∧ Chain2 (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ IsMultiplicativeSpectrumPoint Ω (D ·) x θ (m * l) (i * m)) ∧ ∃ d ∈ coreArithmeticDef_62 Ω x ^ (m * l), d ≠ 0 ∧ θ ^ (m * l) * d ∈ K 0
def IsMvpolyPolyExistsPred294 : Prop := IsMatrixLinearEqPred1128 fun Ω R κ _ _ _ _ _ _ D => ∀ M (x : Fin M → R) l (J : Option κ → Fin M), deriv_dvd_lem (D ·) (x ∘ J) ≠ 0 → ∀ d ∈ coreArithmeticDef_62 Ω x ^ l, d ≠ 0 →
  ∃ l', ∃ d' ∈ coreArithmeticDef_62 Ω x ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.IsHomogeneous (l + l') ∧ d * d' = MvPolynomial.aeval (x ∘ J) P

def IsMvpolyPolyExistsPred142 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), IsArtinGaloisExistsPred242 Ω ψ ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Λ × Fin r) fun _ _ _ _ _ ι => CoreArithmeticNs3170 ArtinGaloisStruct462 t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 ψ ι)
def IsProdEqPred (k : Type) [Field k] : Prop := IsPolynomialRingsEqPred1150 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, ArtinGaloisNs636 D m (fun _ => 1) (ψ i)) ∧
  ∀ n, IsMatrixLinearPropPred30 k Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, CoreArithmeticNs3170 k t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
def IsCoreArithmeticExistsPred514 : Prop := ∀ (Ω L S τ κ : Type) [Field Ω] [Field L] [Field S] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 Ω L] [Algebra ArtinGaloisStruct462 S]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), ArtinGaloisNs ArtinGaloisStruct462 L →
  IsTranscendenceBasis ArtinGaloisStruct462 t → IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : ArtinGaloisStruct462, ∃ h, φ ⟨algebraMap ArtinGaloisStruct462 L c, h⟩ = algebraMap ArtinGaloisStruct462 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  GeneralType (adjoin ArtinGaloisStruct462 (range s)) S → GeneralType Ω L

def IsPolynomialRingsEqPred1598 : Prop := IsMatrixLinearEqPred1128 fun k L σ _ _ _ _ _ z D => ∀ (O : ValuationSubring L) i π D', IsMvpolyPolyValNeZeroPred k O z i → MatrixLinearNs1134 O π → ArtinGaloisNs1316 (k := k) (Function.update z i π) D' →
  (∃ e : ℕ, 0 < e ∧ O.valuation (IsDerivExistsPred14 D' z * π / z i - e) < 1) ∧ ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S) Δ, IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨z j.1, h⟩ = w j) → ArtinGaloisNs1316 (k := k) w Δ → ∀ j (f : O), ∃ h, φ ⟨D j.1 f, h⟩ = Δ j (φ f)
def IsMatrixLinearEqPred1906 : Prop := IsProdEqPred ArtinGaloisStruct462 → ∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F], ArtinGaloisNs ArtinGaloisStruct462 F → IsProdEqPred F
def IsMatrixLinearEqPred1074 : Prop := MatrixLinearStruct70 fun k _ => IsPolynomialRingsEqPred1150 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∀ (O : ValuationSubring R) i₀, IsMvpolyPolyValNeZeroPred k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) →
  ∀ n, IsMatrixLinearPropPred30 k Ω R (Fin (n + 1)) fun L _ _ _ _ ι => let T := {O' : ValuationSubring L | IsMvpolyPolyValNeZeroPred k O' (Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
    (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
    (MatrixLinearNs1134 O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, ArtinGaloisNs1316 (k := k) (Z t y ι) D → ∀ a, WittSubspacePointsNs4 (D a) O' univ)
def IsMatrixLinearEqPred142 : Prop := MatrixLinearStruct70 fun k _ => IsProdEqPred k → IsPolynomialRingsEqPred1150 k fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => GeneralType k Ω → GeneralType k R
def IsMatrixLinearEqPred628 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → (∀ (F : Type) [Field F] [Algebra ArtinGaloisStruct462 F], ArtinGaloisNs ArtinGaloisStruct462 F → IsProdEqPred F) → IsMatrixLinearEqPred142 → IsArtinGaloisEqPred1032
def IsSubmodulePropPred4 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] (r : ℕ), (Fin r → R) → Prop) : Prop :=
  PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ArtinGaloisNs Ω R → CoreArithmeticNs184 Ω R → ∀ r ψ, IsArtinGaloisExistsPred242 Ω ψ → p k Ω R r ψ
def IsMatrixDetCardExistsPred : Prop := IsSubmodulePropPred4 fun k Ω R _ _ _ _ _ r ψ => ∀ (Λ : Type) [Fintype Λ], IsMatrixLinearPropPred30 k Ω R (Λ × Fin r) fun L _ _ _ _ ι => matrix_linear_le_of_matrix_lem_2 ψ ι ≠ 0 ∧
  (∀ (Λ' : Type) [Fintype Λ'] (e : Λ' × Fin r ↪ Λ × Fin r), Φ k ψ (ι ∘ e) ≤ Φ k ψ ι) ∧ (4 ≤ Fintype.card Λ → ∀ e : Option (Fin r) ↪ Λ × Fin r,
    ∃ A : Matrix (Fin r) (Fin r) L, A.det ≠ 0 ∧ (∀ a b, A a b ∈ ⨆ i, (ι (e i)).fieldRange) ∧ ∀ z, ∃ (c : L) (ν : Fin r → L), (∀ a, ν a ∈ Φ k ψ ι) ∧ ι z ∘ ψ = c • A.mulVec ν)
def IsArtinGaloisExistsPred448 : Prop := IsSubmodulePropPred4 fun k Ω R _ _ _ _ _ r ψ => GeneralType Ω R → ∃ s₀, ∀ s ≥ s₀, IsMatrixLinearPropPred30 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
  Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L
def IsMatrixLinearExistsPred568 : Prop := IsPolynomialRingsEqPred1150 ArtinGaloisStruct462 fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ∃ n > 0, IsMatrixLinearPropPred30 ArtinGaloisStruct462 Ω R (Fin n) fun L _ _ _ _ _ =>
  ∃ W : IntermediateField ArtinGaloisStruct462 L, GeneralType ArtinGaloisStruct462 W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def IsPolynomialRingsEqPred1350 : Prop := MvpolyPolyCoeffStruct60 → IsCardValIffPred → MvpolyPolyStruct108 → ArtinGaloisStruct596 → IsTotDegExistsPred4 → IsMatrixLinearEqPred1966 → IsMatrixDetCardExistsPred → IsArtinGaloisExistsPred448 → IsMvpolyPolyExistsPred142 → IsMatrixLinearExistsPred568
def IsMatrixLinearEqPred1120 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → MatrixLinearStruct144 → ArtinGaloisStruct596 → IsMatrixLinearEqPred1446 → CoreArithmeticNs4000 → IsMatrixLinearExistsPred568 → IsArtinGaloisExistsPred374
def IsMatrixLinearEqPred1980 : Prop := IsMatrixLinearExistsPred558 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → IsCoreArithmeticExistsPred514 → IsSurjExistsPred

def MatrixLinearStruct158 : Prop := ∀ (W : Type) [Field W] [CharZero W], GeneralType ℚ W → PolynomialRingsNs1702 ℚ W → Algebra.IsAlgebraic ℚ W
def IsMatrixLinearEqPred790 : Prop := MatrixLinearStruct36 fun Ω R _ _ _ => ∀ [CharZero Ω], PolynomialRingsNs1702 ℚ Ω → PolynomialRingsNs1702 Ω R → CoreArithmeticNs184 Ω R ∧ ∀ C : IntermediateField Ω R, GeneralType Ω C → C = ⊥
def IsMvpolyPolyMemPred : Prop := ∀ (L ι ν μ : Type) [Field L] [Algebra ArtinGaloisStruct462 L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ polyIdealPrimeDef ArtinGaloisStruct462 c,
  ∀ (c' : ι → ArtinGaloisStruct462) (L' : Type) [Field L'] [Algebra ArtinGaloisStruct462 L'] (val_fld_48 : ν → L'), s ∉ polyIdealPrimeDef ArtinGaloisStruct462 c' → polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim c ξ) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim (algebraMap _ L' ∘ c') val_fld_48) →
    (∀ x : ν → ArtinGaloisStruct462, polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim c ξ) ≤ polyIdealPrimeDef ArtinGaloisStruct462 (Sum.elim c' x) → polyIdealPrimeDef ArtinGaloisStruct462 val_fld_48 ≤ polyIdealPrimeDef ArtinGaloisStruct462 x) → GeneralType ArtinGaloisStruct462 (adjoin ArtinGaloisStruct462 (range (val_fld_48 ∘ e))) →
    GeneralType (adjoin ArtinGaloisStruct462 (range c)) (adjoin (adjoin ArtinGaloisStruct462 (range c)) (range (ξ ∘ e)))
def IsConvexMeasureEqPred66 : Prop := IsMatrixLinearEqPred912 → CoreArithmeticNs4000 → IsMatrixLinearEqPred790 → IsMvpolyPolyMemPred → Uniform2
def IsNcardExistsPred10 : Prop := ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → ArtinGaloisStruct462), CutOutInWeight δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ CutOutInWeight B Z
def IsPolynomialRingsExistsPred364 : Prop := IsNcardExistsPred10 → Uniform2 → CombinatoricsGraphNs30
def TensorLiouvilleNs22 : Prop := CombinatoricsGraphNs30 → Count2
def IsMatrixLinearEqPred12 : Prop := GT.IsPolyNatDegIffPred → IsMatrixLinearEqPred912 → Count2 → ArtinGaloisHelpersNs6
end UniformBounds
