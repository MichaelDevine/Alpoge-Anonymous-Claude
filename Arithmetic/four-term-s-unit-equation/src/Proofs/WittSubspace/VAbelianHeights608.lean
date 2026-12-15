module
public import Proofs.AbelianHeights.AbcStatementMvpolyPolyAbs
public import Proofs.CoreArithmetic.AbcStatementSharpInequalityAt
public import Proofs.WittSubspace.Arithmetic2ArtinGalois

@[expose] public section

noncomputable section
namespace Arithmetic2.V
open NumberField Height Module AbcStatement

def abelianHeightsDef_608 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure CoreArithmeticNs62 (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def CoreArithmeticNs62.val {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def infPlaceFinPlaceDef_4 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure PolynomialRingsNs44 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  val_fld_5326 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

attribute [instance] PolynomialRingsNs44.field PolynomialRingsNs44.charZero

def IsWittSubspaceExistsPred298 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, MvpolyPolyDiscrStruct4 d ι κ n s k J₀ Q

def AbelianHeightsStruct214 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def CoreArithmeticNs220 : Prop := ∀ (X : PolynomialRingsNs44) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (deriv_sum_eq_of_coeff_lem : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : CoreArithmeticNs62 X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) ≤ N * μ * w (z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (abelianHeightsDef_608 deriv_sum_eq_of_coeff_lem (u a)))) ≤ μ * w (z.val (abelianHeightsDef_608 X.D (ι ∘ u a ∘ e))))

def PolynomialRingsNs52 (𝒟 : Set ℕ) : Prop := ∀ (X : PolynomialRingsNs44), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, abelianHeightsDef_608 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : CoreArithmeticNs62 X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def IsLogHeightDiscrFinrankExistsPred12 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.matrixDetDef_90 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : CoreArithmeticNs62 P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        infPlaceFinPlaceDef_4 (fun β => z.val (P.matrixDetDef_90 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def IsWittSubspaceExistsPred202 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) →
  ∀ ε > 0, ∃ U : P.PolynomialRingsNs1768 f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => C * (1 + L)

def IsWittSubspaceEqPred266 : Prop := IsWittSubspaceExistsPred298 → ∀ d, PolynomialRingsNs52 {d}
def IsWittSubspaceEqPred664 : Prop := IsWittSubspaceExistsPred298 → PolynomialRingsNs52 Set.univ
def AbelianHeightsNs386 : Prop := AbelianHeightsStruct214 → CoreArithmeticNs220 → ∀ 𝒟, PolynomialRingsNs52 𝒟 → IsLogHeightDiscrFinrankExistsPred12 𝒟 fun C L => C * (1 + L)
def IsMatrixLinearEqPred1614 : Prop := ∀ 𝒟, (IsLogHeightDiscrFinrankExistsPred12 𝒟 fun C L => C * (1 + L)) → IsWittSubspaceExistsPred202 𝒟
def IsWittSubspaceEqPred1230 : Prop := (∀ d, IsLogHeightDiscrFinrankExistsPred12 {d} fun C L => L + C) → IsAbelianHeightsExistsPred258
def IsWittSubspaceEqPred468 : Prop := IsAbelianHeightsExistsPred142 → IsSumLePred70
def IsWittSubspaceEqPred312 : Prop := IsAbelianHeightsExistsPred142 → IsMvpolyPolyAbsExistsPred42
def IsWittSubspaceEqPred68 : Prop := IsSumLePred70 → MvpolyPolyDerivStruct16
def CoreArithmeticNs1992 : Prop := (IsAbelianHeightsExistsPred142 → Uniform2) ∧ (IsAbelianHeightsExistsPred258 → IsCoreArithmeticExistsPred98)

theorem witt_subspace_prop_lem_992 (abelian_heights_prop_lem_146 : IsWittSubspaceExistsPred298) (dual : AbelianHeightsStruct214) (contraction : CoreArithmeticNs220) (gate : IsWittSubspaceEqPred266)
    (core_arithmetic_eq_lem_18102 : AbelianHeightsNs386) (artin_galois_iff_of_mvpoly_poly_lem_72 : IsMatrixLinearEqPred1614) : IsAbelianHeightsExistsPred142 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 _ (core_arithmetic_eq_lem_18102 dual contraction _ (gate abelian_heights_prop_lem_146 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem witt_subspace_prop_lem_924 (abelian_heights_prop_lem_146 : IsWittSubspaceExistsPred298) (dual : AbelianHeightsStruct214) (contraction : CoreArithmeticNs220) (gate : IsWittSubspaceEqPred664)
    (core_arithmetic_eq_lem_18102 : AbelianHeightsNs386) (artin_galois_iff_of_mvpoly_poly_lem_72 : IsMatrixLinearEqPred1614) : IsAbelianHeightsExistsPred188 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := artin_galois_iff_of_mvpoly_poly_lem_72 _ (core_arithmetic_eq_lem_18102 dual contraction _ (gate abelian_heights_prop_lem_146)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end Arithmetic2.V
