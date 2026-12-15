import Proofs.WittSubspace.ExplicitBoundsMatrixDet90

section

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612

open AbcStatement NumberField Height Real Module MvPolynomial

def mvpolyPolyDef_1186 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.Arithmetic2.V.WittSubspaceNs1084.CombinatoricsGraphNs30 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  convexMeasureDef_460 : ℕ
  sum_eq_lem_2612 : ℕ
  artin_galois_eq_lem_7100 : Fin convexMeasureDef_460 → Fin (P.M + 1)
  s : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin convexMeasureDef_460 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  witt_subspace_lt_lem_162 : 0 < den
  partition : ∀ b, ∑ t with artin_galois_eq_lem_7100 t = b, mvpolyPolyDef_1186 P b (r t * s t) = den
  c : Fin convexMeasureDef_460 → Fin N → Fin sum_eq_lem_2612 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin convexMeasureDef_460 → Fin sum_eq_lem_2612 → Fin m → Fin P.n → P.K
  expand : ∀ t i, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t) * (f i / P.x (artin_galois_eq_lem_7100 t) ^ k) =
    ∑ a, mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (c t i a) * ∏ l, P.matrixDetDef_90 (u t a l)
  prop_fld_1052 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * u t a l i = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p ∧
      mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = mvpolyPolyDef_1186 P (artin_galois_eq_lem_7100 t) p'

def _root_.Arithmetic2.V.WittSubspaceNs1084.logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.Arithmetic2.V.WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.Arithmetic2.V.WittSubspaceNs1084.InfPlaceFinPlaceStruct12 {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (schemes_curves_prop_lem_1272 : FinitePlace F → Prop)
    (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → B) (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (IsArtinGaloisLePred110 l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_fin_place_finite_hyp_6 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ schemes_curves_prop_lem_1272 w → ∀ l i, w (U (h_fin_place_finite_hyp_6 l w) i) = 1

def CombinatoricsGraphNs824 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (schemes_curves_prop_lem_1272 : FinitePlace F → Prop) (IsArtinGaloisLePred110 : Fin m → InfinitePlace F → B)
  (h_fin_place_finite_hyp_6 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | schemes_curves_prop_lem_1272 w}.Finite →
  Arithmetic2.V.WittSubspaceNs1084.InfPlaceFinPlaceStruct12 k R y x J U schemes_curves_prop_lem_1272 IsArtinGaloisLePred110 h_fin_place_finite_hyp_6 →
  logHeight y ≤ k * logHeight x + ∑ l, Arithmetic2.V.infPlaceFinPlaceDef_4 J U (IsArtinGaloisLePred110 l) (h_fin_place_finite_hyp_6 l) +
    m * (∑ᶠ (w) (_ : schemes_curves_prop_lem_1272 w), Arithmetic2.V.WittSubspaceNs1084.logNorm w) + (m + 2) * finrank ℚ F * log R

def IsFinrankAbsSumExistsPred2 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.IsPrimeSpectrumIdealNormIdealLtPred4 y = (∑ᶠ (w) (_ : Arithmetic2.V.WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y w), Arithmetic2.V.WittSubspaceNs1084.logNorm w) /
      finrank ℚ F ∧
    0 ≤ P.IsPrimeSpectrumIdealNormIdealLtPred4 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | Arithmetic2.V.WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P y w}.Finite)

end ExplicitBounds.WittSubspaceNs612
