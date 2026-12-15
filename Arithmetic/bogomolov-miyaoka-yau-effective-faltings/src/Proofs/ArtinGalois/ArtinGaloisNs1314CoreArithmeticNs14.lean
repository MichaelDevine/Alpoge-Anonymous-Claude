import Proofs.ArtinGalois.ArtinGaloisNs1314ModelCoreArithmetic62

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

structure CoreArithmeticNs14 : Prop where
  k : ArtinGaloisNs206
  abs_exists_lem_148 : MatrixLinearStruct228
  gen : IsAbelianHeightsExistsPred240
  val_fld_3374 : MatrixLinearNs2880
  val_fld_3662 : ConvexMeasureNs1732
  IsLogPrimeEqPred : MatrixLinearNs2612
  flags : MatrixLinearTransportNs
  det_eq_lem_342 : MatrixLinearLocalNs2
  core_arithmetic_eq_lem_6186 : ArtinGaloisNs1554
  val_fld_2028 : ArtinGaloisNs1784
  thin : ArtinGaloisNs2064
  flag : MatrixLinearNs566
  val_fld_134 : MatrixLinearNs820
  twist : ConvexMeasureNs
  val_fld_116 : ArtinGaloisNs974
  mean : ArtinGaloisNs2264
  adapted : MatrixLinearMatrixNs
  frames : ArtinGaloisNs1622
  val_fld_154 : ArtinGaloisNs2658
  span : Span
  ideal : ArtinGaloisNs2.ArtinGaloisNs6
  val_fld_4966 : ArtinGaloisNs302
  val_fld_5120 : ArtinGaloisNs3212
  zeros : ArtinGaloisNs1540
  val_fld_3356 : ArtinGaloisNs2744
  prime_val_lt_lem_2 : ConvexMeasureNs30
  closure : ArtinGaloisNs8
  core_arithmetic_eq_lem_24108 : ArtinGaloisNs2536
  val_fld_6214 : CoreArithmeticNs3938
  bounded : ArtinGaloisNs2.Bounded2
  val_fld_1836 : ArtinGaloisNs1288
  glue : ArtinGaloisNs760
  coreArithmeticDef_1004 : MatrixLinearNs2872
  ideal_det_eq_lem_2 : ArtinGaloisNs490
  matrix_eq_of_mvpoly_poly_lem_14 : MatrixLinearNs666
  val_fld_246 : ArtinGaloisNs2404
  val_fld_1994 : ArtinGaloisNs1370
  vert : IsSumExistsPred80

def PolynomialRingsLinearNs : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ ω, (∀ β ∈ P, M.CoreArithmeticNs2922 b β ω) →
  ∃ N₀ > 0, ∀ N > 0, N₀ ∣ N → ∃ k, WittSubspaceWeightsNs b M P ω N k

def IsArtinGaloisExistsPred438 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ ω N k, WittSubspaceWeightsNs b M P ω N k →
  ∃ la, CoreArithmeticNs2712 b M P ω io la

def IsArtinGaloisLePred26 : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ N G (k : S.CoreArithmeticNs3758 → ℕ), 0 < N → ContainsSpecialLinear X M N G →
  (∀ β, k (S.matrix_linear_eq_lem_3368 β) = k β) → (∀ β, k β ≤ N) → ContainsSpecialLinear X M (N * N) (G ^ N) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 → ∀ q : S.CoreArithmeticNs3758 → F,
    (∀ β, q β = if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then M.par β + ε * M.par (S.matrix_linear_eq_lem_3368 β) else 1) →
      AbsStruct16 M (fun β => G β ^ N * q β ^ k β) ∧ ∀ i, S.d i + 2 < artinGaloisDef_464 M (fun β => G β ^ N * q β ^ k β) i

def ConvexMeasureNs326 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S)
    (P : Finset S.CoreArithmeticNs3758) (G : S.CoreArithmeticNs3758 → F) (k : S.CoreArithmeticNs3758 → ℕ) : Prop := AbsStruct16 M G ∧ (∀ β, 1 ≤ k β) ∧ ∀ ε : F, ε = 1 ∨ ε = -1 →
  ∀ q : S.CoreArithmeticNs3758 → F, (∀ β, q β = if β ∈ P ∨ S.matrix_linear_eq_lem_3368 β ∈ P then M.par β + ε * M.par (S.matrix_linear_eq_lem_3368 β) else 1) →
    AbsStruct16 M (fun β => G β * q β ^ k β) ∧ ∀ i, S.d i + 2 < artinGaloisDef_464 M (fun β => G β * q β ^ k β) i

def CoreArithmeticNs82 : Prop := IsMatrixLinearPropPred74 fun L Ω F _ _ _ _ _ _ X b S M P => ∀ G k, ConvexMeasureNs326 M P G k →
  (∃ J : Finset F, ∀ β V, ArtinGaloisNs1958 M P β V → J.sup V.valuation = V.valuation (G β * matrixDef_400 M P β ^ k β)) ∧
  ∀ β₀, ∃ s : F, ∀ β V, ArtinGaloisNs1958 M P β V →
    (s - if β = β₀ ∨ S.matrix_linear_eq_lem_3368 β = β₀ then G β₀ else 0) / (G β * matrixDef_400 M P β ^ k β) ∈ V

def Lift : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G k, Frames2 E M P io f lam →
  ConvexMeasureNs326 M P G k → ∃ Γ : Finset (IsMultiplicativeSpectrumPoint F ρ), ∀ β V, ArtinGaloisNs1958 M P β V →
    (Γ.sup fun g => V.valuation g.2) = V.valuation (G β * matrixDef_400 M P β ^ k β / M.gen E.X β) ∧
    ∀ g ∈ Γ, g - g.2 • (lam β, 1) ∈ coreArithmeticDef_62 V (G β * matrixDef_400 M P β ^ k β)
      (insert ((matrixDef_400 M P β ^ 2)⁻¹ • up F (mvpoly_poly_coeff_ne_zero_lem P io (1 : Fin ρ → Ω) β)) (linearRecurrenceDef F (1 : Fin ρ → Ω)))

def IsArtinGaloisExistsPred238 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n G k ω la τ,
  Frames2 E M P io f lam → ContainsSpecialLinear E.X M n G → ConvexMeasureNs326 M P G k → CoreArithmeticNs2712 b M P ω io la →
    ∃ d d', ArtinGaloisStruct40 E.X M P τ lam G k io la d d'

def IsArtinGaloisLePred92 : Prop := IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam G (c : L) d,
  Frames2 E M P io f lam → IsMatrixNormSumLePred E b M (t - algebraMap L Ω c) lam → CombinatoricsGraphNs1102 E.X M P (t - algebraMap L Ω c) lam G d →
    (∀ β ∈ P, b ((t - algebraMap L Ω c) * E.κ (io β)) ≤ M.v (S.matrix_linear_eq_lem_3368 β).1 (M.par β)) ∧
    ∀ β (V : ValuationSubring F), (∀ a ∈ M.CoreArithmeticNs16 β, a ∈ V) →
      ((algebraMap Ω F (t - algebraMap L Ω c))⁻¹, 0) ∈ IsAbsExistsPred290 E d ∧
      rho E.κ (lam β, 1) ∈ coreArithmeticDef_62 V (M.gen E.X β) (IsAbsExistsPred290 E d)

def IsArtinGaloisPropPred142 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (_ : Ω)
    (ρ r : ℕ) (_ : Ext Ω F ρ r) (_ : Fin r → F →ₗ[Ω] Ω) (_ : Valuation Ω ℝ≥0) (S : MatrixLinearNs2202 L), ComplexAnalyticNs64 Ω F S →
      Finset S.CoreArithmeticNs3758 → Ω → ℕ → ℕ → Finset (MatrixLinearBaseNs Ω F ρ) → Finset (MatrixLinearBaseNs Ω F ρ) → Prop) : Prop :=
  IsMatrixLinearPropPred50 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P io => ∀ f lam n N G k ω la (c : L) d d', Frames2 E M P io f lam →
    ContainsSpecialLinear E.X M n G → IsMatrixNormSumLePred E b M (t - algebraMap L Ω c) lam → 0 < N → WittSubspaceWeightsNs b M P ω N k → CoreArithmeticNs2712 b M P ω io la →
      ArtinGaloisStruct40 E.X M P (t - algebraMap L Ω c) lam G k io la d d' → p L Ω F t ρ r E ξ b S M P ω n N d d'

def IsArtinGaloisEqPred1362 : Prop := IsArtinGaloisPropPred142 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' => ConvexMeasureNs1540 E n d ∧ ArtinGaloisNs2626 d d ∧ ArtinGaloisNs2626 d d'

def IsArtinGaloisExistsPred62 : Prop := IsArtinGaloisPropPred142 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  (∀ V, MatrixLinearNs622 b V → ConvexMeasureNs1206 t E N b d d' V) ∧ ∃ c : L, ∀ v ∈ core_arithmetic_mem_lem_4 b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def MatrixLinearNs456 : Prop := IsArtinGaloisPropPred142 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∀ y, sumDef_256 E.X b M P ω ξ ≤ y → IsSubmoduleMatrixDetExistsPred4 E b d (∑ β ∈ P, matrixLinearDef_900 (b ω) ^ 2 / M.mvpolyPolySuppDef β) y

def ArtinGaloisNs732 : Prop := IsArtinGaloisPropPred142 fun L Ω F _ _ _ _ _ _ t ρ r E ξ b S M P ω n N d d' =>
  ∃ μ 𝒱, Count2 t E n b d μ 𝒱 (N ^ 2 * ∑ β ∈ P, matrixLinearDef_900 (b ω) ^ 2 / M.mvpolyPolySuppDef β)

def CoreArithmeticNs194 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ m : Matrix (Fin ρ) (Fin ρ) Ω, m.det ≠ 0 →
  ∀ n N (b : ArtinGaloisDefsNs6 L t) d d' y, CoreArithmeticNs3170 L t (E.complex_analytic_eq_lem_4 m) n N b.1 d d' y →
    CoreArithmeticNs3170 L t E n N b.1 (d.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) (d'.image (MatrixLinearBaseNs.complex_analytic_eq_lem_4 m)) y

def IsWittSubspaceLePred48 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) P ω
  N G k y, CoreArithmeticStruct400 E.X b.1 M P → 0 < N → ContainsSpecialLinear E.X M N G → WittSubspaceWeightsNs b.1 M P ω N k → sumDef_256 E.X b.1 M P ω ξ ≤ y →
    ∃ d d', CoreArithmeticNs3170 L t E (N * N) N b.1 d d' y

def CombinatoricsGraphNs704 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ j, E.ArtinGaloisNs22 L t j → ∀ (b b' : ArtinGaloisDefsNs6 L t) n N d d' y,
  b.ConvexMeasureNs1152 j.τ b' → CoreArithmeticNs3170 L t E n N b'.1 d d' y → CoreArithmeticNs3170 L t E n N b.1 (d.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) (d'.image (MatrixLinearBaseNs.matrix_linear_eq_lem_120 j)) y

def CoreArithmeticNs206 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) n N d d' e e' y,
  CoreArithmeticNs3170 L t E n N b.1 d d' y → d ⊆ e → d' ⊆ e' → (∀ i ∈ e, i ∈ d ∨ CombinatoricsGraphNs12 b.1 d i) → (∀ i ∈ e', IsArtinGaloisMemPred46 b.1 d' i) →
    CoreArithmeticNs3170 L t E n N b.1 e e' y

def CoreArithmeticNs3364 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b : ArtinGaloisDefsNs6 L t) n N d d' y (c : Ω), c ≠ 0 →
  CoreArithmeticNs3170 L t E n N b.1 d d' y → CoreArithmeticNs3170 L t E n N b.1 (d.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) (d'.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) y

def WittSubspaceSystemNs : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ : ArtinGaloisDefsNs6 L t) n N d d', 0 < N →
  PolynomialRingsNs232 L t E n N b₀.1 d d' → WittSubspaceNs266 fun b : ArtinGaloisDefsNs6 L t => PolynomialRingsNs232 L t E n N b.1 d d' ∧ ArtinGaloisNs2.PolynomialRingsNs232 L t E n b.1 d

def Bounded2 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (b₀ b₁ : ArtinGaloisDefsNs6 L t) n N d d' e e',
  PolynomialRingsNs232 L t E n N b₀.1 d d' → PolynomialRingsNs232 L t E n N b₁.1 e e' → ∃ A : Finset Ω, ∀ (b : ArtinGaloisDefsNs6 L t) (c c' : Ω), c ≠ 0 →
    b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) → ∀ i ∈ e', IsArtinGaloisMemPred46 b.1 (d'.image (MatrixLinearBaseNs.matrix_linear_le_lem_2338 c)) (i.matrix_linear_le_lem_2338 c')

def Uniform2 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (φ : ArtinGaloisDefsNs6 L t → ℝ) (ε : ℝ), ConvexMeasureNs18 φ →
  (∀ b, IsSumExistsPred50 L E.X b.1 ξ (φ b)) → 0 < ε → ∃ (y : ArtinGaloisDefsNs6 L t → ℝ) (n N : ℕ), 0 < N ∧ ConvexMeasureNs18 y ∧
    integrable_integral_eq_of_tendsto_lem y ≤ integrable_integral_eq_of_tendsto_lem φ + ε ∧ ∀ b, ∃ d d', CoreArithmeticNs3170 L t E n N b.1 d d' (y b)

def IsPrimeSpectrumIdealNormIdealExistsPred50 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (y : ArtinGaloisDefsNs6 L t → ℝ) n N, 0 < N → ConvexMeasureNs18 y →
  (∀ b, ∃ d d', CoreArithmeticNs3170 L t E n N b.1 d d' (y b)) → ∃ d d', ∀ b, CoreArithmeticNs3170 L t E n N b.1 d d' (y b)

def ArtinGaloisNs2320 : Prop := IsMatrixLinearPropPred8 fun L Ω F _ _ _ _ _ _ t ρ r E η ξ => ∀ (z : ArtinGaloisDefsNs6 L t → ℝ) (n : ℕ) d, ConvexMeasureNs18 z →
  ConvexMeasureNs1540 E n d → (∀ b, ∃ z' μ 𝒱, z' ≤ z b ∧ Count2 t E n b.1 d μ 𝒱 z') →
    ConvexMeasureNs2124 L Ω (fun i : d => i.1.g.2) (FewOptimal L t E d (n + 1) z) ∧ ConvexMeasureNs2124 L Ω (fun i : d => i.1.s) (FewOptimal L t E d n 0) ∧
      ConvexMeasureNs2124 L Ω (fun q : E.l => q.1) (FewOptimal L t E d 3 0)

def CoreArithmeticNs144 : Prop := IsArtinGaloisPropPred98 fun L Ω F K _ _ _ _ _ _ _ _ _ t ρ r E B => ∀ (A A' : Derivation ℤ K K) n N d d', 0 < N →
  (∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f)) →
  (∀ b : ArtinGaloisDefsNs6 L t, PolynomialRingsNs232 L t E n N b.1 d d') → ∀ (s : ℕ) (π : Matrix (Fin s) (Fin ρ) Ω) κ'
    (ν' : ArtinGaloisDefsNs6 L t → (Fin s → Ω) → ℝ≥0), MatrixLinearLocalNs ν' (⊤ : Submodule Ω (Fin s → Ω)) →
    (∀ b, ∀ v ∈ core_arithmetic_mem_lem_4 b.1 d, ν' b (π *ᵥ v) ≤ 1) → κ' ᵥ* π = E.κ → IsMatrixExistsPred56 ν' κ' → EffectiveForm L Ω (artinGaloisDef_34 t K E d) ∧
      ∃ P G G' Ψ, CoreArithmeticNs228 A A' κ' ν' P G G' Ψ N (cont_deriv_norm_eq_lem_4 K d) (artinGaloisDef_1328 t K E) ((1 / N : ℚ) • artinGaloisDef_34 t K E d)

def ArtinGaloisNs14 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K],
  (∀ (ι : Type) [Fintype ι] (s : ι → K), AbelianHeightsNs130 (IsSubmoduleIffPred s)) ∧ (∀ D D' : ArtinGaloisNs28 K, AbelianHeightsNs130 D → AbelianHeightsNs130 D' → AbelianHeightsNs130 (D + D')) ∧
  (∀ (q : ℚ) (D : ArtinGaloisNs28 K), 0 ≤ q → AbelianHeightsNs130 D → AbelianHeightsNs130 (q • D)) ∧ ∀ D : ArtinGaloisNs28 K, ∃ D', AbelianHeightsNs130 D' ∧ AbelianHeightsNs130 (D' - D)

def ArtinGaloisStruct : Prop := ∀ (K W : Type) [Field K] [IsAlgClosed K] [AddCommGroup W] [Module K W] (G₁ G₂ : Finset W)
  (D D₁ D₂ : ArtinGaloisNs28 K), AbelianHeightsNs130 (D - D₁) → AbelianHeightsNs130 (D - D₂) → ∃ G : Finset W, ∀ V u u₁ tensorLiouvilleDef_56, GeneralPosition D V u → GeneralPosition D₁ V u₁ →
    GeneralPosition D₂ V tensorLiouvilleDef_56 → polynomial_rings_ne_zero_of_matrix_abs_lem G V = coreArithmeticDef_62 V (u / u₁) G₁ ⊔ coreArithmeticDef_62 V (u / tensorLiouvilleDef_56) G₂

def CoreArithmeticNs202 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ A A', MatrixLinearStruct40 L t x A A' → ∀ (r : ℕ) κ
  (ν : ArtinGaloisDefsNs6 L t → (Fin r → Ω) → ℝ≥0) P G G' Ψ N D PolynomialRingsNs2010 PolynomialRingsNs1076 Q, CoreArithmeticNs228 A A' κ ν P G G' Ψ N D PolynomialRingsNs2010 PolynomialRingsNs1076 → AbelianHeightsNs130 Q →
    AbelianHeightsNs130 (D - PolynomialRingsNs1076 + Q) → ∃ (H H' : _) (D' : _) (k : ℕ), PolynomialRingsNs1658 A A' κ ν P H D' PolynomialRingsNs2010 PolynomialRingsNs1076 ∧
      Sub L Ω H H' D' (D - PolynomialRingsNs1076 + Q + (k : ℚ) • convex_measure_eq_lem_120 K t)

def IsMatrixEqPred56 : Prop := IsArtinGaloisPropPred84 fun L Ω K _ _ _ _ _ t x => ∀ B, ArtinGaloisStruct472 L t x B → (∀ D, AbelianHeightsNs130 D → IsMatrixLinearLePred8 L Ω B D) ∧
  ∀ (r : ℕ) (G G' : Finset (IsMultiplicativeSpectrumPoint K (r + 1))) D D' (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) e M, Sub L Ω G G' D D' →
    IsMatrixEqPred64 ε e → CoreArithmeticNs908 L Ω G e M → IsMatrixLinearLePred8 L Ω B (M (Fin.last r).castSucc - D + D')

def CoreArithmeticNs2342 : Prop := IsMatrixLinearPropPred96 fun L Ω K _ _ _ _ _ t x r ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 => ∀ B z G' D', ArtinGaloisStruct472 L t x B →
  CoreArithmeticNs1444 L t B (D' + PolynomialRingsNs1076) PolynomialRingsNs2010 PolynomialRingsNs1076 z → IsMatrixLinearLePred8 L Ω B D' → Sub L Ω G G' D D' →
  (∀ i, 0 ≤ matrix_linear_eq_lem_192 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B PolynomialRingsNs2010 PolynomialRingsNs2010 ≤ submoduleDef_78 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 + 3 * z

def IsArtinGaloisEqPred1574 : Prop := CoreArithmeticNs14 → PolynomialRingsLinearNs
def IsArtinGaloisEqPred638 : Prop := CoreArithmeticNs14 → IsArtinGaloisExistsPred438
def IsMatrixLinearExistsPred340 : Prop := CoreArithmeticNs14 → IsArtinGaloisLePred26
def IsArtinGaloisEqPred1524 : Prop := CoreArithmeticNs14 → CoreArithmeticNs82
def ArtinGaloisNs1700 : Prop := CoreArithmeticNs14 → Lift
def IsArtinGaloisEqPred2182 : Prop := CoreArithmeticNs14 → CoreArithmeticNs82 → Lift → IsArtinGaloisExistsPred238
def IsArtinGaloisEqPred2212 : Prop := CoreArithmeticNs14 → IsArtinGaloisLePred92
def IsArtinGaloisEqPred1040 : Prop := CoreArithmeticNs14 → IsArtinGaloisEqPred1362
def IsArtinGaloisEqPred2096 : Prop := CoreArithmeticNs14 → IsArtinGaloisLePred92 → IsArtinGaloisExistsPred62
def IsArtinGaloisEqPred468 : Prop := CoreArithmeticNs14 → MatrixLinearNs456
def IsArtinGaloisEqPred1028 : Prop := CoreArithmeticNs14 → ArtinGaloisNs732
def IsMatrixLinearEqPred1400 : Prop := CoreArithmeticNs14 → CoreArithmeticNs194
def IsMatrixLinearEqPred368 : Prop := CoreArithmeticNs14 → CombinatoricsGraphNs704
def IsArtinGaloisEqPred438 : Prop := CoreArithmeticNs14 → CoreArithmeticNs206
def IsSchemesCurvesEqPred110 : Prop := CoreArithmeticNs14 → CoreArithmeticNs3364
def IsWittSubspaceEqPred1080 : Prop := CoreArithmeticNs14 → WittSubspaceSystemNs
def IsWittSubspaceEqPred1540 : Prop := CoreArithmeticNs14 → Bounded2
def CoreArithmeticNs2886 : Prop := CoreArithmeticNs14 → PolynomialRingsLinearNs → IsWittSubspaceLePred48 → CombinatoricsGraphNs704 → Uniform2
def IsMatrixLinearEqPred478 : Prop := CoreArithmeticNs14 → CombinatoricsGraphNs704 → CoreArithmeticNs206 → CoreArithmeticNs3364 → WittSubspaceSystemNs → Bounded2 → IsPrimeSpectrumIdealNormIdealExistsPred50
def IsCoreArithmeticEqPred2730 : Prop := CoreArithmeticNs14 → ArtinGaloisNs2320
def IsArtinGaloisEqPred1388 : Prop := CoreArithmeticNs14 → CoreArithmeticNs144
def IsArtinGaloisEqPred1078 : Prop := ArtinGaloisNs14
def CoreArithmeticNs2392 : Prop := ArtinGaloisStruct
def IsArtinGaloisEqPred354 : Prop := CoreArithmeticNs14 → ArtinGaloisNs14 → ArtinGaloisStruct → CoreArithmeticNs202
def IsArtinGaloisEqPred1246 : Prop := CoreArithmeticNs14 → IsMatrixEqPred56
def WittSubspaceNs1142 : Prop := CoreArithmeticNs14 → IsSubmoduleExistsPred50 → IsSumLePred102 → IsMatrixEqPred56 → CoreArithmeticNs2342

end Arithmetic2.Parshin.ArtinGaloisNs2.ArtinGaloisNs1314
