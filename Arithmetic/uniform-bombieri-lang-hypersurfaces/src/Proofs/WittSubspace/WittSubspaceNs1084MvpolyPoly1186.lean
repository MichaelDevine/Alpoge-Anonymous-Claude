module
public import Proofs.WittSubspace.VAbelianHeights608

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084
open AbcStatement NumberField Height Real Module MvPolynomial

def mvpolyPolyDef_1186 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure CombinatoricsGraphNs30 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  convexMeasureDef_460 : ℕ
  sum_eq_lem_2612 : ℕ
  artin_galois_eq_lem_7100 : Fin convexMeasureDef_460 → Fin (P.M + 1)
  s : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with artin_galois_eq_lem_7100 t = b, mvpolyPolyDef_1186 P b (r t * s t) = den
  c : Fin convexMeasureDef_460 → Fin N → Fin sum_eq_lem_2612 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin convexMeasureDef_460 → Fin sum_eq_lem_2612 → Fin m → Fin P.n → P.K
  expand : ∀ t i, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t) * (f i / P.x (artin_galois_eq_lem_7100 t) ^ k) =
    ∑ a, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (c t i a) * ∏ l, P.matrixDetDef_90 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * u t a l i = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p ∧
    mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p'

def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def IsInfPlaceFinPlaceFinPlaceExistsPred (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure InfPlaceFinPlaceStruct12 {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (schemes_curves_prop_lem_1272 : FinitePlace F → Prop) (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → B)
    (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (IsArtinGaloisLePred110 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_fin_place_finite_hyp_6 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ schemes_curves_prop_lem_1272 w → ∀ l i, w (U (h_fin_place_finite_hyp_6 l w) i) = 1

def IsMvpolyPolyEqZeroPred18 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def MatrixLinearNs736 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.IsSumProdExistsPred2 m k (f i)) → Nonempty (CombinatoricsGraphNs30 P m k f)

def IsInfPlaceExistsPred : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → CombinatoricsGraphNs30 P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.matrixDetDef_90 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDetDef_90 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → Fin n) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → Fin n),
        InfPlaceFinPlaceStruct12 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDetDef_90 (u a)))
          (fun a i => z.val (u a i)) (IsInfPlaceFinPlaceFinPlaceExistsPred P fun b => z.val (P.x b)) IsArtinGaloisLePred110 h_fin_place_finite_hyp_6

def CombinatoricsGraphNs824 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (schemes_curves_prop_lem_1272 : FinitePlace F → Prop)
  (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → B) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | schemes_curves_prop_lem_1272 w}.Finite → InfPlaceFinPlaceStruct12 k R y x J U schemes_curves_prop_lem_1272 IsArtinGaloisLePred110 h_fin_place_finite_hyp_6 →
  logHeight y ≤ k * logHeight x + ∑ l, infPlaceFinPlaceDef_4 J U (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) + m * (∑ᶠ (w) (_ : schemes_curves_prop_lem_1272 w), logNorm w) +
    (m + 2) * finrank ℚ F * log R

def IsFinrankAbsSumExistsPred2 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.IsPrimeSpectrumIdealNormIdealLtPred4 y = (∑ᶠ (w) (_ : IsInfPlaceFinPlaceFinPlaceExistsPred P y w), logNorm w) / finrank ℚ F ∧ 0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | IsInfPlaceFinPlaceFinPlaceExistsPred P y w}.Finite)

def IsWittSubspaceExistsPred18 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), IsLogHeightDiscrFinrankExistsPred12 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.IsSumProdExistsPred2 m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.PolynomialRingsNs1768 f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.LogHeightDiscrFinrankStruct20 m k U d ε fun L => m * (err C L / d) + C'

def IsWittSubspaceEqPred812 : Prop := MatrixLinearNs736 → IsInfPlaceExistsPred → CombinatoricsGraphNs824 → IsFinrankAbsSumExistsPred2 → IsWittSubspaceExistsPred18

def IsWittSubspaceEqPred1462 : Prop := IsFinrankAbsSumExistsPred2 → IsWittSubspaceExistsPred18 → IsMatrixLinearEqPred1614 ∧ IsWittSubspaceEqPred1230

def IsDiscrFinrankAbsExistsPred28 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.IsSumProdExistsPred2 1 0 (f i)) ∧ ∀ U : P.PolynomialRingsNs1768 f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.LogHeightDiscrFinrankStruct20 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical x + err (log |(discr F : ℝ)|)

def IsWittSubspaceEqPred1192 : Prop := IsDiscrFinrankAbsExistsPred28 → CoreArithmeticNs1992

def IsMvpolyPolyExistsPred268 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → IsMvpolyPolyEqZeroPred18 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def MvpolyPolyDerivStruct36 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure ArtinGaloisNs80 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  supp_coeff_eq_zero_of_mvpoly_poly_lem : e 0 = 0
  polynomial_rings_eq_lem_5546 : ∀ b, P.x b = ι (γ b) * z (e b)
  combinatorics_graph_eq_lem_462 : ∀ i, ∃ b, e b = i
  artin_galois_mem_lem_718 : ∀ b c, ι c ∈ P.artin_galois_eq_lem_7100 b
  empty : ∀ j, P.g j = 1
  generic : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.deriv_sum_eq_of_coeff_lem j (z i.succ.castSucc) = if i = j then 1 else 0

def MvpolyPolyDerivStruct26 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (ArtinGaloisNs80 P (rename (Fin.cast (congrArg (· + 2) h)) F))

def MvpolyPolyDerivStruct10 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : ArtinGaloisNs80 P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.IsSumProdExistsPred2 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def IsWittSubspaceEqPred1176 : Prop := IsMvpolyPolyExistsPred268 → MvpolyPolyDerivStruct36 → MvpolyPolyDerivStruct26 → MvpolyPolyDerivStruct10 → IsWittSubspaceEqPred68

theorem witt_subspace_prop_lem_366 (cover : MatrixLinearNs736) (polynomial_rings_prop_of_finrank_lem : IsInfPlaceExistsPred) (sum : CombinatoricsGraphNs824) (count : IsFinrankAbsSumExistsPred2)
    (forms : IsWittSubspaceEqPred812) (core_arithmetic_prop_of_log_lem_18 : IsWittSubspaceEqPred1462) : IsMatrixLinearEqPred1614 ∧ IsWittSubspaceEqPred1230 :=
  core_arithmetic_prop_of_log_lem_18 count (forms cover polynomial_rings_prop_of_finrank_lem sum count)

theorem witt_subspace_eq_lem_486 (pair : IsDiscrFinrankAbsExistsPred28) (glue : IsWittSubspaceEqPred1192) : CoreArithmeticNs1992 := glue pair

theorem witt_subspace_prop_lem_584 (points : IsMvpolyPolyExistsPred268) (prime : MvpolyPolyDerivStruct36) (model : MvpolyPolyDerivStruct26)
    (residue : MvpolyPolyDerivStruct10) (glue : IsWittSubspaceEqPred1176) : IsWittSubspaceEqPred68 := glue points prime model residue

end Arithmetic2.V.WittSubspaceNs1084
