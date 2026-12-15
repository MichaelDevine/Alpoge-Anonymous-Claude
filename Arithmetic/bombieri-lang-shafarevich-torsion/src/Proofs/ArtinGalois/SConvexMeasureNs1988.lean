import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.AbelianHeights.MatrixLinearNs2160ConvexMeasurePerm
set_option autoImplicit false

namespace MatrixLinearNs2160.S
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal Matrix
noncomputable section
structure ConvexMeasureNs1988 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (ArtinGaloisNs1316 M Ω)
  hom : Hom I
  polynomial_rings_eq_lem_2166 : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (ArtinGaloisNs1316 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → ArtinGaloisNs1316 M Ω
  artin_galois_eq_lem_1890 : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  matrix_linear_eq_of_mvpoly_poly_lem_274 : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ polyIdealPrimeDef Ω x → valDef_34 O (matrix_linear_exists_lem_20 F x) = valDef_34 O x ^ δ
def MatrixDetSumStruct18 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : ConvexMeasureNs1988 ℚ Ω), ∃ (A : MatrixLinearNs42 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), SchemesCurvesNs954 ℚ D y → CoreArithmeticNs146 Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      MatrixLinearNs2330 D (η * (C.map (algebraMap Ω L) *ᵥ sum_iff_lem_44 (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valDef_34 O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valDef_34 O ((matrix_linear_exists_lem_20 Φ.F)^[ν] (x i)) ^ w a

structure CoreArithmeticNs228 (d : ℕ) (σ : CoreArithmeticNs3364) extends MatrixLinearNs2160.CoreArithmeticNs228 σ where
  K : σ.I → WittSubspaceNs70
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : CoreArithmeticNs3364} {d : ℕ}
def ArtinGaloisNs2632 (K : σ.I → WittSubspaceNs70) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def CoreArithmeticNs228.CoreArithmeticNs3006 (D : CoreArithmeticNs228 d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ polyIdealPrimeDef σ.Q x ∧ (∀ j, ArtinGaloisNs2632 D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, affineHeight ((matrix_linear_exists_lem_20 (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def CoreArithmeticNs228.P (D : CoreArithmeticNs228 d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.CoreArithmeticNs3006 c
structure ArtinGaloisNs2300 (d : ℕ) (σ : CoreArithmeticNs3364) extends toS : CoreArithmeticNs228 d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (ArtinGaloisNs1316 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  artin_galois_exists_of_submodule_lem : ∀ x ∈ toS.P, ∃ c : σ.Q, c • matrix_linear_exists_lem_20 F x ∈ toS.P
  dense : ∀ (G : ArtinGaloisNs1316 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.CoreArithmeticNs3006 1, eval x G ≠ 0
def ArtinGaloisNs2300.IsMatrixLinearExistsPred170 (D : ArtinGaloisNs2300 d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  polyIdealPrimeDef σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valDef_34 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure ArtinGaloisNs636 (d : ℕ) (σ : CoreArithmeticNs3364) extends ArtinGaloisNs2300 d σ where
  tendsto_eq_lem_400 : toArtinGaloisNs2300.IsMatrixLinearExistsPred170
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.convexMeasureDef_2 ω = 0
  one : σ.artinGaloisDef_1432 y.uncurry = 1
  polynomial_rings_prop_lem_664 : CoreArithmeticNs2824 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev ArtinGaloisNs636.E (D : ArtinGaloisNs636 d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev ArtinGaloisNs636.J (D : ArtinGaloisNs636 d σ) : Ideal (ArtinGaloisNs1316 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def ArtinGaloisNs2300.IsTendstoEqPred20 (D : ArtinGaloisNs2300 d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def IsArtinGaloisExistsPred504 : Prop := ¬ ConvexMeasurePermNs → ∃ σ, ∃ D : ArtinGaloisNs2300 1 σ, D.IsTendstoEqPred20
def MatrixLinearNs2598 : Prop := ∀ σ (D : ArtinGaloisNs2300 1 σ), D.IsTendstoEqPred20 → ∃ D : ArtinGaloisNs2300 1 σ, D.IsTendstoEqPred20 ∧ D.IsMatrixLinearExistsPred170
def MvpolyPolyCoeffStruct60 : Prop := ∀ σ (D : ArtinGaloisNs2300 1 σ), D.IsTendstoEqPred20 → D.IsMatrixLinearExistsPred170 → ∃ σ', Nonempty (ArtinGaloisNs636 1 σ')
def IsArtinGaloisExistsPred58 : Prop := ¬ Lang → ∃ d σ, Nonempty (ArtinGaloisNs636 d σ)
def IsPolynomialRingsEqPred270 : Prop := ConvexMeasurePermNs → HeightGap
def MatrixLinearNs796 : Prop := ∀ d σ (D : ArtinGaloisNs636 d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.artinGaloisDef_1432 x ≤ C
def IsMatrixLinearNeZeroPred50 (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : CoreArithmeticNs3364) (K : σ.I → WittSubspaceNs70) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, ArtinGaloisNs2632 K a ∧ σ.artinGaloisDef_1432 ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), SchemesCurvesNs954 ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, IsInfPlaceFinPlaceExistsPred4 D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.IsArtinGaloisEventuallyPred4 (fun u : U => e (IsInfPlaceFinPlaceExistsPred4 D u.1)) (fun u i => e (u.1 i)) (c * H)
def MatrixLinearNs1854 (d : ℕ) : Prop := ∀ σ (D : ArtinGaloisNs636 d σ), ∃ (A : MatrixLinearNs42 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → CoreArithmeticNs146 D.J D.κ x → σ.artinGaloisDef_1432 (C *ᵥ sum_iff_lem_44 (A.P a) x) ≤ C₀
def CoreArithmeticNs3844 (d : ℕ) : Prop := ∀ σ (D : ArtinGaloisNs636 d σ), ∃ (A : MatrixLinearNs42 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : ArtinGaloisNs1316 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, matrix_linear_exists_lem_20 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.artinGaloisDef_1432 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def matrix_linear_le_lem_1954 : Prop := MatrixLinearNs796 → (IsMatrixLinearNeZeroPred50 1 → MatrixLinearNs2160.MatrixDetSumStruct18 → MatrixLinearNs1854 1) ∧ ∀ d, IsMatrixLinearNeZeroPred50 d → MatrixDetSumStruct18 → MatrixLinearNs1854 d
def IsArtinGaloisEqPred320 : Prop := ∀ d, MatrixLinearNs1854 d → CoreArithmeticNs3844 d
def IsPolynomialRingsEqPred1350 : Prop := MatrixLinearNs796 → ∀ d, CoreArithmeticNs3844 d → ∀ σ, IsEmpty (ArtinGaloisNs636 d σ)

theorem artin_galois_prop_of_matrix_det_lem_2 (red : IsArtinGaloisExistsPred504) (norm_integral_eq_of_measurable_lem : MatrixLinearNs2598) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (hb : MatrixLinearNs796) (integralDef_28 : IsMatrixLinearNeZeroPred50 1) (core_arithmetic_eq_lem_8186 : MatrixLinearNs2160.MatrixDetSumStruct18) (core_arithmetic_ne_zero_lem_70 : matrix_linear_le_lem_1954) (cr : IsArtinGaloisEqPred320) (en : IsPolynomialRingsEqPred1350) : ConvexMeasurePermNs :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := norm_integral_eq_of_measurable_lem σ D t
    obtain ⟨σ, ⟨G⟩⟩ := matrixLinearDef_1116 σ D t c
    exact (en hb 1 (cr 1 ((core_arithmetic_ne_zero_lem_70 hb).1 integralDef_28 core_arithmetic_eq_lem_8186)) σ).false G
theorem artin_galois_eq_lem_3982 (red : IsArtinGaloisExistsPred58) (hb : MatrixLinearNs796) (integralDef_28 : ∀ d, IsMatrixLinearNeZeroPred50 d) (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18) (core_arithmetic_ne_zero_lem_70 : matrix_linear_le_lem_1954) (cr : IsArtinGaloisEqPred320) (en : IsPolynomialRingsEqPred1350) : Lang := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((core_arithmetic_ne_zero_lem_70 hb).2 d (integralDef_28 d) core_arithmetic_eq_lem_8186)) σ).false G

end
end MatrixLinearNs2160.S
