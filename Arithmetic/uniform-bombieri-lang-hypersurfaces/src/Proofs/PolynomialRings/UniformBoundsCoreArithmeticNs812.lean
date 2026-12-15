import Proofs.ArtinGalois.UniformBoundsCoeffStruct6

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Filter Module
open Fintype (card)
open DynamicalSetting (ArtinGaloisStruct462)
section IsCombinatoricsGraphIffPred16
variable {F K S β σ κ ι : Type} [Field F] [Field K] [Field S] [Algebra F K] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
structure CoreArithmeticNs812 (x : ι → K) (a X : K) {l : ℕ} (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ) : Prop where
  ne : X ≠ 0 ∧ ∀ j, e j ≠ 0
  mem : X ∈ range x ∧ ∀ j, X * e j ∈ range x
  mon : a = ∏ j, e j ^ δ j ∧ ∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j
def matrixLinearDef_900 (D : κ → Derivation F K K) {l : ℕ} (e : Fin l → K) (h : κ → K) : K := (∏ j, e j) * IsDerivExistsPred14 D h / ∏ i, h i
structure Ab [Algebra F S] [Algebra ArtinGaloisStruct462 S] (s : β → S) (Δ : β ⊕ σ → Derivation ArtinGaloisStruct462 S S) (x : ι → S) (Ψ : ℕ → ℕ → Submodule F S) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ w c w' c', Ψ w c * Ψ w' c' ≤ Ψ (w + w') (c + c')
  wr : ∀ w c f, (∀ o, f o ∈ Ψ w c) → deriv_dvd_lem (Δ <| .inr ·) f ∈ Ψ ((card σ + 1) * w + 1) ((card σ + 1) * c)
  ext : ∀ (v : β ⊕ σ → S) (P : MvPolynomial (β ⊕ σ) ArtinGaloisStruct462) g n r w c, IsDerivExistsPred14 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, (g * ∏ i, v i) ^ n ∈ Ψ (n * w) (n * c) →
    (g * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * IsDerivExistsPred14 Δ v ∈ Ψ (r * w + 1) (r * c) → g * IsDerivExistsPred14 Δ v ∈ Ψ (w + 1) c
def tensor_liouville_le_lem_2 {L : Type} [Field L] {O : ValuationSubring L} (φ : O →+* S) (G : Set L) : Set S := φ '' {g | g.1 ∈ G}
end IsCombinatoricsGraphIffPred16
def ComplexAnalyticNs36 (p : ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra Ω L] [Algebra ArtinGaloisStruct462 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] (O : ValuationSubring L),
    (O →+* S) → (σ → Derivation Ω L L) → (β → S) → (β ⊕ σ → Derivation ArtinGaloisStruct462 S S) → Prop) : Prop :=
  ∀ (Ω L S β σ : Type) [Field Ω] [Field L] [Field S] [Algebra ArtinGaloisStruct462 Ω] [Algebra Ω L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 Ω L] [Algebra ArtinGaloisStruct462 S] [Fintype β] [DecidableEq β] [Fintype σ]
    [DecidableEq σ] (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (y : σ → L) D s y' Δ, ArtinGaloisNs ArtinGaloisStruct462 L → IsTranscendenceBasis ArtinGaloisStruct462 t → ArtinGaloisNs1316 (k := Ω) y D →
    IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl none) → MatrixLinearNs1134 O (algebraMap Ω L (t none)) → Function.Surjective φ → IsLocalHom φ →
    (∀ c : ArtinGaloisStruct462, ∃ h, φ ⟨algebraMap ArtinGaloisStruct462 L c, h⟩ = algebraMap ArtinGaloisStruct462 S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t (some j)), h⟩ = s j) → (∀ j, ∃ h, φ ⟨y j, h⟩ = y' j) →
    ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim s y') Δ → p Ω L S β σ O φ D s Δ
def IsSubmoduleAbsExistsPred60 : Prop := ComplexAnalyticNs36 fun Ω L S _ _ _ _ _ _ _ _ _ _ _ O φ D s Δ => ∀ (F ι : Type) [Field F] [Algebra F S] [Fintype ι] (x : ι → O), range (algebraMap F S) ⊆ tensor_liouville_le_lem_2 φ (range (algebraMap Ω L)) →
  ∃ Ψ : ℕ → ℕ → Submodule F S, Ab s Δ (φ ∘ x) Ψ ∧ ∀ w c, (Ψ w c : Set S) = tensor_liouville_le_lem_2 φ {g | ArtinGaloisNs636 D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}
def IsArtinGaloisIffPred72 (p : ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra ArtinGaloisStruct462 S] [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    [Fintype κ] [DecidableEq κ], (β → S) → (σ → S) → (κ → K) → (κ → Derivation F K K) → (β ⊕ σ ⊕ κ → Derivation ArtinGaloisStruct462 S S) → Prop) : Prop :=
  ∀ (F K S β σ κ : Type) [Field F] [Field K] [Field S] [Algebra ArtinGaloisStruct462 F] [Algebra F K] [Algebra K S] [Algebra F S] [Algebra ArtinGaloisStruct462 S] [IsScalarTower F K S] [IsScalarTower ArtinGaloisStruct462 F S]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] (s : β → F) ξ y D Δ, IsTranscendenceBasis ArtinGaloisStruct462 s → ArtinGaloisNs1316 (k := F) y D →
    ArtinGaloisNs1316 (k := ArtinGaloisStruct462) (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ → p F K S β σ κ (algebraMap F S ∘ s) ξ y D Δ
def MatrixLinearNs1050 {F S σ : Type} [Field F] [Field S] [Algebra F S] [Fintype σ] (U : Submodule F S) (a : S) (ξ : σ → S) (N : ℕ) : Prop := a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → a * ∏ i, ξ i ^ γ i ∈ U
def IsSubmoduleSubsetPred : Prop := IsArtinGaloisIffPred72 fun F K S _ σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a X l e (h : κ → K) δ lam W (ρ : K) w c c₀, Ab s Δ (algebraMap K S ∘ x) Ψ →
  insert 1 (range y) ⊆ range x → adjoin F (range x) = ⊤ → CoreArithmeticNs812 (l := l) x a X e h δ → IsDerivExistsPred14 D h ≠ 0 → 0 < W → MatrixLinearNs1050 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) →
  (∀ v ∈ coreArithmeticDef_62 F x ^ (c + l + 1), algebraMap K S (ρ * v) ∈ Ψ w c₀) → ∀ γ : σ → ℕ, (∀ i, γ i ≤ 1) → ∀ v ∈ coreArithmeticDef_62 F x ^ c,
    algebraMap K S (ρ * (∏ j, e j ^ (δ j / W)) * matrixLinearDef_900 D e h * X ^ (l + 1) * v) * ∏ i, ξ i ^ γ i ∈ Ψ (w + lam + 1) c₀
def IsPolynomialRingsExistsPred436 : Prop := IsMatrixLinearEqPred1128 fun F K κ _ _ _ _ _ _ D => ∀ O : ValuationSubring K, Over F O → ∀ a ≠ (0 : K), ∀ u : κ → K, (∀ i, u i ∈ O) →
  ∃ (l : ℕ) (e : Fin l → K) (h : κ → K) (δ : Fin l → ℤ), CoreArithmeticNs812 (Option.elim · 1 e) a 1 e h δ ∧ (∀ j, e j ∈ O) ∧ IsDerivExistsPred14 D h ≠ 0 ∧ IsDerivExistsPred14 D u / matrixLinearDef_900 D e h ∈ O
def ArtinGaloisNs142 {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] [DecidableEq κ] (y : κ → K) (D : κ → Derivation F K K) {M n : ℕ} (x : Fin M → K) (a : K) (m : ℕ) (g : Fin n → K) : Prop :=
  insert 1 (range y) ⊆ range x ∧ adjoin F (range x) = ⊤ ∧ ∃ (b l : ℕ) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (δ : Fin b → Fin l → ℤ), (∀ i, CoreArithmeticNs812 x a (X i) (e i) (h i) (δ i) ∧
    IsDerivExistsPred14 D (h i) ≠ 0 ∧ ∀ j, X i * g j / matrixLinearDef_900 D (e i) (h i) ^ m ∈ range x) ∧ ∀ c, ∃ N, coreArithmeticDef_62 F x ^ (c + N) ≤ coreArithmeticDef_62 F (X ^ c) * coreArithmeticDef_62 F x ^ N
def IsPolynomialRingsExistsPred192 : Prop := IsMatrixLinearEqPred1128 fun _ K _ _ _ _ _ _ y D => ∀ m > 0, ∀ a ≠ (0 : K), ∀ n (g : Fin n → K), (∀ j, g j ∈ CombinatoricsGraphNs470 D m) → ∃ (M : ℕ) (x : Fin M → K), ArtinGaloisNs142 y D x a m g
def IsSubmoduleExistsPred38 : Prop := IsArtinGaloisIffPred72 fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ => ∀ M (x : Fin M → K) (Ψ : ℕ → ℕ → Submodule F S) a m n (g : Fin n → K) lam W, Ab s Δ (algebraMap K S ∘ x) Ψ →
  ArtinGaloisNs142 y D x a m g → 0 < W → MatrixLinearNs1050 (Ψ (lam * W) 0) (algebraMap K S a) ξ (2 * W + 1) → ∃ c, ∀ J, ∀ f ∈ coreArithmeticDef_62 F g ^ (W * J), algebraMap K S (a ^ (m * J) * f) ∈ Ψ ((lam + 1) * m * W * J) c
def IsPolynomialRingsEqPred1046 (p : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Algebra ArtinGaloisStruct462 k] [Algebra ArtinGaloisStruct462 F], Prop) : Prop :=
  PolynomialRingsNs2322 fun k F K _ _ _ _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k] [Algebra ArtinGaloisStruct462 F] [IsScalarTower ArtinGaloisStruct462 k F], ArtinGaloisNs ArtinGaloisStruct462 k → ArtinGaloisNs k K → CoreArithmeticNs184 k K → p k F K
def IsPolynomialRingsExistsPred90 : Prop := IsPolynomialRingsEqPred1046 fun k F K _ _ _ _ _ _ _ _ => ∀ (U : Set K) N, Box k F U N → ∀ (β κ : Type) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] (s : β → F) (y : κ → K),
  IsTranscendenceBasis ArtinGaloisStruct462 s → IsTranscendenceBasis F y → ∃ (Ω L S σ : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Algebra ArtinGaloisStruct462 Ω) (_ : Algebra k Ω)
    (_ : Algebra Ω L) (_ : Algebra ArtinGaloisStruct462 L) (_ : Algebra k L) (_ : IsScalarTower ArtinGaloisStruct462 Ω L) (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra ArtinGaloisStruct462 S) (_ : IsScalarTower F K S)
    (_ : IsScalarTower ArtinGaloisStruct462 F S) (O : ValuationSubring L) (φ : O →+* S) (t : Option β → Ω) (z : σ → F) (ξ : σ → L) (val_fld_48 : σ → S) (j : K →ₐ[k] L) (a : K),
    WittSubspaceNs64 Ω j ∧ IsTranscendenceBasis k z ∧ (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ ArtinGaloisNs ArtinGaloisStruct462 L ∧ IsTranscendenceBasis ArtinGaloisStruct462 t ∧
    IsMvpolyPolyValNeZeroPred ArtinGaloisStruct462 O (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) (.inl none) ∧ MatrixLinearNs1134 O (algebraMap Ω L (t none)) ∧ Function.Surjective φ ∧ IsLocalHom φ ∧
    (∀ c : ArtinGaloisStruct462, ∃ h, φ ⟨algebraMap ArtinGaloisStruct462 L c, h⟩ = algebraMap ArtinGaloisStruct462 S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧ (∀ i, ∃ h, φ ⟨ξ i, h⟩ = val_fld_48 i) ∧
    (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = tensor_liouville_le_lem_2 φ (range (algebraMap Ω L)) ∧ AlgebraicIndependent K val_fld_48 ∧
    (∀ V : Set K, tensor_liouville_le_lem_2 φ (span Ω (j '' V)) ⊆ span (adjoin F (range val_fld_48)) (algebraMap K S '' V)) ∧
    a ≠ 0 ∧ ∀ γ : σ → ℕ, (∀ i, γ i ≤ N) → algebraMap K S a * ∏ i, val_fld_48 i ^ γ i ∈ tensor_liouville_le_lem_2 φ (span Ω (j '' U))
def IsSurjExistsPred2 : Prop := IsPolynomialRingsEqPred1046 fun k F K _ _ _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D lam W, ArtinGaloisNs1316 (k := k) z D → 0 < W → Box k F (CombinatoricsGraphNs470 D (lam * W) : Set K) (2 * W + 1) →
  (Function.Surjective (algebraMap F K) → ConvexMeasureSitesNs k K (lam + 1)) ∧ (GeneralType k K → ∀ m > 0, ∀ d : ℕ, ConvexMeasureSitesNs F K m → Algebra.trdeg F K = d →
    ∃ w, ∀ J, (W * J + d).choose d ≤ artinGaloisDef_56 F (CombinatoricsGraphNs470 D ((lam + 1) * m * W * J + w) : Set K))
def IsPolynomialRingsEqPred52 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearExistsPred558 → IsMatrixLinearEqPred912 → IsFinrankExistsPred134 → IsSumExistsPred40 → IsArtinGaloisEqPred2246 → IsCardAbsIffPred8 → IsSubmoduleAbsExistsPred60 → IsSubmoduleSubsetPred → IsPolynomialRingsExistsPred192 → IsSubmoduleExistsPred38 → IsPolynomialRingsExistsPred90 → IsSurjExistsPred2
def IsPolynomialRingsNeZeroPred12 : Prop := IsMatrixLinearEqPred1128 fun k K σ _ _ _ _ _ z D => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → ∀ m, ∀ g ≠ 0, ArtinGaloisNs636 D m (fun O => (ht z O)⁻¹) g →
  span (adjoin k (range z)) (CombinatoricsGraphNs470 D ((card σ + 1) * m + 1) : Set K) = ⊤
def IsMatrixLinearExistsPred50 : Prop := ∀ n e : ℕ, ∃ m > 0, MatrixLinearStruct36 fun k K _ _ _ => ∀ z : Fin (n + 1) → K, adjoin k (range z) = ⊤ → Algebra.trdeg k K = n → CoreArithmeticNs184 k K →
  (∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ e ∧ MvPolynomial.aeval z P = 0) → GeneralType k K → ConvexMeasureSitesNs k K m
def IsPolynomialRingsExistsPred322 : Prop := ∀ n : ℕ, ∃ m > 0, MatrixLinearStruct36 fun k K _ _ _ => ∀ [Algebra ArtinGaloisStruct462 k], ArtinGaloisNs ArtinGaloisStruct462 k → CoreArithmeticNs184 k K → Algebra.trdeg k K = n → GeneralType k K → ConvexMeasureSitesNs k K m
def IsPolynomialRingsEqPred1578 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → IsFinrankSubmoduleExistsPred8 → IsSumExistsPred40 → IsCardAbsIffPred8 → IsSurjExistsPred2 → IsPolynomialRingsNeZeroPred12 → IsMatrixLinearExistsPred50 → IsPolynomialRingsExistsPred322
def IsPolynomialRingsEqPred1108 : Prop := MvpolyPolyCoeffStruct60 → IsMatrixLinearEqPred912 → MatrixLinearNs2428 → MatrixLinearStruct144 → IsSumExistsPred40 → IsArtinGaloisEqPred2246 → IsCardAbsIffPred8 → IsSurjExistsPred2 → IsPolynomialRingsNeZeroPred12 → IsPolynomialRingsExistsPred322 → GeneralPosition.Bounded2
def IsArtinGaloisExistsPred578 : Prop := ArtinGaloisStruct382 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, MvPolynomial.aeval ξ P = 0 ↔ ∀ x ∈ X, MvPolynomial.eval x P = 0) → ∀ n (y : Fin n → L), (∀ i, y i ∈ coreArithmeticDef_62 k ξ) → ¬ AlgebraicIndependent k y →
    ∃ P ≠ (0 : MvPolynomial _ k), P.totalDegree ≤ B ∧ MvPolynomial.aeval y P = 0
def IsMvpolyPolyTotDegExistsPred30 : Prop := ∀ N B m : ℕ, ∃ c, IsMatrixLinearEqPred1128 fun k K κ _ _ _ _ _ y D => ∀ ξ : Fin N → K, range y ⊆ range ξ → adjoin k (range ξ) = ⊤ →
  (∀ θ ∈ coreArithmeticDef_62 k ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) k), P.totalDegree ≤ B ∧ MvPolynomial.aeval (Option.elim · θ y) P = 0) →
    ∃ d ≠ 0, ∀ g, ArtinGaloisNs636 D m (fun O => ht ξ O ^ (2 * N * m)) g → d * g ∈ span k (insert 1 (range ξ)) ^ c
def MvpolyPolyTotDegStruct32 : Prop := ArtinGaloisStruct382 fun k _ => ∀ N δ, ∃ B, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X → ∀ e, GeneralPosition.Dominates e X → GeneralPosition.Dominates B X
def IsPolynomialRingsEqPred232 : Prop := MvpolyPolyCoeffStruct60 → IsCardAbsIffPred8 → IsArtinGaloisExistsPred578 → IsMvpolyPolyTotDegExistsPred30 → GeneralPosition.Bounded2 → MvpolyPolyTotDegStruct32
def IsPolynomialRingsEqPred1440 : Prop := MvpolyPolyTotDegStruct32 → GeneralPosition.CombinatoricsGraphNs30 → GeneralPosition.Lang
theorem polynomial_rings_prop_lem_102 (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : IsMatrixLinearExistsPred558) (sub : IsMatrixLinearEqPred912) (matrix_linear_mem_of_mvpoly_poly_lem_134 : IsFinrankExistsPred134) (deriv_norm_integral_le_lem_2 : MatrixLinearNs2428) (sum_iff_lem_44 : MatrixLinearStruct144) (sumDef_528 : IsSumIffPred26) (core_arithmetic_eq_lem_25148 : IsFinrankSubmoduleFrequentlyPred) (matrix_linear_eq_lem_13264 : ArtinDedekindLSeries) (ord : IsContNormAbsExistsPred) (abelian_heights_eq_lem_3072 : IsArtinGaloisExistsPred130) (matrix_linear_eq_lem_3946 : MatrixZmodStruct14) (artin_galois_exists_lem_220 : IsIdealNcardEventuallyPred) (box : IsArtinGaloisEqPred518)
    (matrix_linear_mem_lem_244 : IsSumExistsPred40) (core_arithmetic_eq_lem_20596 : IsArtinGaloisEqPred2246) (matrix_linear_eq_lem_10882 : IsCardAbsIffPred8) (psi : IsSubmoduleAbsExistsPred60) (matrix_linear_eq_lem_1048 : IsSubmoduleSubsetPred) (artin_galois_eq_lem_9700 : IsPolynomialRingsExistsPred192) (matrix_linear_eq_lem_2380 : IsSubmoduleExistsPred38) (core_arithmetic_eq_lem_9736 : IsPolynomialRingsExistsPred90) (tow : IsPolynomialRingsEqPred52) (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) (polynomial_rings_prop_lem_952 : IsMatrixLinearExistsPred50) (hm0 : IsPolynomialRingsEqPred1578) (artin_galois_eq_lem_782 : IsPolynomialRingsEqPred1108) (deg : IsArtinGaloisExistsPred578)
    (core_arithmetic_eq_lem_12294 : IsMvpolyPolyTotDegExistsPred30) (core_arithmetic_lt_lem_330 : IsPolynomialRingsEqPred232) (polynomial_rings_eq_lem_5954 : IsPolynomialRingsEqPred1440) : GeneralPosition.Bounded2 ∧ (GeneralPosition.CombinatoricsGraphNs30 → GeneralPosition.Lang) :=
  have t := tow matrixLinearDef_1116 val_abs_ne_zero_lem_4 sub matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_mem_lem_244 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 psi matrix_linear_eq_lem_1048 artin_galois_eq_lem_9700 matrix_linear_eq_lem_2380 core_arithmetic_eq_lem_9736
  have b := artin_galois_eq_lem_782 matrixLinearDef_1116 sub deriv_norm_integral_le_lem_2 sum_iff_lem_44 matrix_linear_mem_lem_244 core_arithmetic_eq_lem_20596 matrix_linear_eq_lem_10882 t artin_galois_prop_of_mvpoly_poly_lem_186 (hm0 matrixLinearDef_1116 sub (box matrixLinearDef_1116 sumDef_528 core_arithmetic_eq_lem_25148 matrix_linear_eq_lem_13264 ord abelian_heights_eq_lem_3072 matrix_linear_eq_lem_3946 artin_galois_exists_lem_220) matrix_linear_mem_lem_244 matrix_linear_eq_lem_10882 t artin_galois_prop_of_mvpoly_poly_lem_186 polynomial_rings_prop_lem_952)
  ⟨b, polynomial_rings_eq_lem_5954 (core_arithmetic_lt_lem_330 matrixLinearDef_1116 matrix_linear_eq_lem_10882 deg core_arithmetic_eq_lem_12294 b)⟩
end UniformBounds
