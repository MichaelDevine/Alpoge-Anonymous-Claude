import Proofs.MatrixLinear.TMatrixLinearNs1734
set_option autoImplicit false
noncomputable section

namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 CoreArithmeticNs1166 WittSubspaceNs304 MatrixLinearNs596 PolynomialRingsNs988 Int CoreArithmeticNs146 CoreArithmeticNs1856 IsPolynomialRingsExistsPred70 deriv_eq_zero_lem)
open CoreArithmeticNs3740 (ArtinGaloisNs842 CutOutInWeight)
open CoreArithmeticNs3740.J (core_arithmetic_iff_lem_556 matrix_linear_lt_lem_86 polynomial_rings_prop_lem_952)
variable {D₀ : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ) (n w₀ : ℕ)

def MatrixLinearNs2008 (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (M : ℕ) : Prop :=
  IsPolynomialRingsNeZeroPred D ∧ D.n ≤ n ∧ IsMatrixPrimeNormExistsPred4 D₀ D ι X X ∧ WittSubspaceNs304 D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def IsMatrixLinearEqPred320 (P : (ℕ → ℕ) → ∀ D : PolynomialRingsNs280, (Fin 2 → CoreArithmeticNs1920 D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, MatrixLinearNs1734 C s → ∀ D ι t M, MatrixLinearNs2008 t₀ n D ι (s 0) t M → P s D t M
def ZilberPinkHolds : Prop := ∃ c : ℕ, ∀ D ι X t M, MatrixLinearNs2008 t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), PolynomialRingsNs852 D M w z ∧
  MatrixLinearNs466 D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → CoreArithmeticNs86 ((X + M + w + B + 2) ^ c : ℕ) (z y)
def IsCoreArithmeticExistsPred60 : Prop := IsMatrixLinearEqPred320 t₀ n fun s D t M => ∀ P, MatrixLinearNs466 D t M (s 2) (s 0) P → ∃ S, CoreArithmeticNs1166 D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def MatrixLinearNs1362 : Prop := IsMatrixLinearEqPred320 t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), PolynomialRingsNs852 D M w z → CoreArithmeticNs40 D M w z (s 1)
def MatrixLinearNs192 : Prop := IsMatrixLinearEqPred320 t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.ArtinGaloisNs1316 M w f ∧ f y ≠ 0) →
  MatrixLinearNs466 D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (S : _), PolynomialRingsNs852 D M w u ∧ CoreArithmeticNs1166 D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ CoreArithmeticNs86 (s 6) (u y)
def IsMvpolyPolyIrredExistsPred : Prop := IsMatrixLinearEqPred320 t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ) (b : IsPolynomialRingsEqPred490 D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.ArtinGaloisNs1316 M k (a · i)) → CoreArithmeticNs40 D M' k' b Δ → M' ∣ M →
  (∀ f, D.ArtinGaloisNs1316 M (k * k') f → Int D.X Set.univ k' f a) → MatrixLinearNs466 D t M (s 5) (s 1) (fun y => CoreArithmeticNs86 (s 6) (a y) ∧ CoreArithmeticNs86 (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ CombinatoricsGraphNs186 (s 7) d ∧ CoreArithmeticNs6 D.X (s 7) d k' k (fun y => ρ • a y) b
def CombinatoricsGraphNs392 : Prop := IsMatrixLinearEqPred320 t₀ n fun s D t M => ∀ w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), w₀ ∣ w → CoreArithmeticNs40 D M w z (s 0) →
  MatrixLinearNs466 D t M (s 5) (s 1) (fun y => CoreArithmeticNs86 (s 6) (z y)) → ∃ β lam, MatrixLinearNs596 D M w z β lam (s 3) (s 7)
def ArtinGaloisNs636 (S : WittSubspaceNs1120) (C : ℕ) (D : PolynomialRingsNs280) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ PolynomialRingsNs988 D M w ((S.C D).θ M) z ∧ ∀ s, MatrixLinearNs1734 C s → Y ≤ s 0 → CoreArithmeticNs40 D M w z (s 1) ∧
    (∃ β lam, MatrixLinearNs596 D M w z β lam (s 4) (s 17)) ∧ ∀ i, MatrixLinearNs466 D t M (s i) (s 2) fun y => CoreArithmeticNs86 (s (i + 10)) (z y)
def CoreArithmeticNs2920 (S : WittSubspaceNs1120) (C : ℕ) : Prop := ∀ D ι Y t M, MatrixLinearNs2008 t₀ n D ι Y t M → ∃ (w r : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ArtinGaloisNs636 w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem MatrixLinearNs2008.mono {D ι X X' t M} (h : MatrixLinearNs2008 t₀ n D ι X t M) (l : X ≤ X') : MatrixLinearNs2008 t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, det_lt_lem_14 c l l, d, e, f, g.trans l, i.trans l⟩
theorem core_arithmetic_exists_lem_1056 (h : MatrixLinearNs1676.IsLinIndepExistsPred22) (c : ArtinGaloisNs842 D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ ZilberPinkHolds t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, abelian_heights_eq_lem_2914, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 polynomial_rings_le_lem_1128 M w B m0 abelian_heights_eq_lem_2914 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, core_arithmetic_iff_lem_556.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    polynomial_rings_ne_zero_lem_172 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem core_arithmetic_eq_lem_10614 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : CoreArithmeticNs3740.IsExpNormExistsPred6) (c : CutOutInWeight D₀ y₀ t₀) : IsCoreArithmeticExistsPred60 t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, _, l, _⟩ P ⟨k, abs_exists_lem_148, v, f, nz, p⟩ => ⟨{y | ArtinGaloisNs2186 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j matrix_det_prod_eq_lem_42 g fg z => schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 polynomial_rings_le_lem_1128 _ _ _ (s 2) _
      (polynomial_rings_prop_lem_952 L.card_abs_eq_lem_4 m0) ?_ (matrix_linear_lt_lem_86 (witt_subspace_eq_lem_688 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.core_arithmetic_mem_lem_6 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem artin_galois_exists_lem_1028 (h : CoreArithmeticNs3740.ArtinGaloisStruct224) (c : CutOutInWeight D₀ y₀ t₀) (p : 0 < w₀) (zp : ZilberPinkHolds t₀ n w₀) : MatrixLinearNs1362 t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, abelian_heights_eq_lem_2914, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 polynomial_rings_le_lem_1128 M m0 abelian_heights_eq_lem_2914
  have e' : ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), PolynomialRingsNs852 D M w z → CoreArithmeticNs40 D M w z (s 1) := fun r z b =>
    core_arithmetic_le_lem_3348 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem core_arithmetic_eq_lem_10492 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (zp : ZilberPinkHolds t₀ n w₀) (polynomial_rings_eq_lem_2330 : IsCoreArithmeticExistsPred60 t₀ n) : MatrixLinearNs192 t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
  have MvpolyPolyCardStruct14 := a.2.2.2.2.2.2.1
  have := q.core_arithmetic_mem_lem_6 0 1
  have := q.core_arithmetic_mem_lem_6 1 2
  have := q.core_arithmetic_mem_lem_6 2 3
  have := q.core_arithmetic_mem_lem_6 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := polynomial_rings_eq_lem_2330 _ (q.mvpolyPolyDef_12 3).deriv_norm_integral_le_lem_2 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.core_arithmetic_eq_lem_264 matrix_linear_le_of_matrix_lem_2 z).core_arithmetic_eq_lem_240 dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, polynomial_rings_ne_zero_lem_172 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem core_arithmetic_exists_lem_452 {D : PolynomialRingsNs280} {r M M' w Δ : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} (e : CoreArithmeticNs40 D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.ArtinGaloisNs1316 M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (core_arithmetic_eq_lem_22044 e m)).elim fun i n =>
  ⟨_, mvpoly_poly_weighted_homog_eq_lem_16 (witt_subspace_eq_lem_1516 (e.polynomial_rings_iff_lem_218 i) d) k, pow_ne_zero k n⟩
theorem core_arithmetic_eq_zero_lem_902 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : CoreArithmeticNs1856) (zp : ZilberPinkHolds t₀ n w₀) (em : MatrixLinearNs1362 t₀ n w₀) (sumDef_606 : MatrixLinearNs192 t₀ n w₀) : IsMvpolyPolyIrredExistsPred t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', sumDef_606⟩ := sumDef_606
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ linear_recurrence_eq_lem_476 d l fa artin_galois_le_lem_2990 convexMeasureDef_96 ia p => ?_⟩
  have MvpolyPolyCardStruct14 := a.2.2.2.2.2.2.1
  have := q.core_arithmetic_mem_lem_6 0 1
  have := q.core_arithmetic_mem_lem_6 1 6
  obtain ⟨w, abs_lt_lem_58, -, e⟩ := em s q.deriv_norm_integral_le_lem_2 D ι t M a
  obtain ⟨r, z, combinatoricsGraphDef_40, -⟩ := zp.choose_spec D ι _ t M a w 0 abs_lt_lem_58
  obtain ⟨r', u, S, bu, polynomial_rings_eq_lem_2330, hp⟩ := sumDef_606 s q.deriv_norm_integral_le_lem_2 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (core_arithmetic_exists_lem_452 artin_galois_le_lem_2990 convexMeasureDef_96 k) p
  obtain ⟨d, ρ, d0, hz, absDef_436⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z combinatoricsGraphDef_40) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) linear_recurrence_eq_lem_476
    artin_galois_le_lem_2990.pos.2.2.2.1 (by omega) (matrix_linear_le_lem_1932 polynomial_rings_eq_lem_2330 (q.p 1 3 (by omega))) fa (fun i => witt_subspace_eq_lem_1516 (artin_galois_le_lem_2990.polynomial_rings_iff_lem_218 i) convexMeasureDef_96) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), artin_galois_le_lem_2990.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (matrix_linear_eq_lem_11158 matrix_linear_le_of_matrix_lem_2 artin_galois_le_lem_2990)
    (fun _ => core_arithmetic_eq_lem_22044 artin_galois_le_lem_2990) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.MatrixLinearNs852.mono hz this, matrix_linear_lt_lem_376 absDef_436 this⟩
theorem val_le_of_submodule_lem_8 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : IsPolynomialRingsExistsPred70) (sumDef_606 : MatrixLinearNs192 t₀ n w₀) : CombinatoricsGraphNs392 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, sumDef_606⟩ := sumDef_606
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  have deriv_norm_integral_le_lem_2 : deriv_eq_zero_lem D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.core_arithmetic_mem_lem_6 0 6
  obtain ⟨r', u, S, bu, polynomial_rings_eq_lem_2330, hp⟩ := sumDef_606 s q.deriv_norm_integral_le_lem_2 D ι t M a (w * (w * (deriv_eq_zero_lem D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact core_arithmetic_exists_lem_452 e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) polynomial_rings_eq_lem_2330
    bu.1 bu.iff hp
  exact ⟨β, lam, mvpoly_poly_eq_lem_244 h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem core_arithmetic_exists_lem_1322 {S : WittSubspaceNs1120} (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (IsSchemesCurvesNeZeroPred10 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S) (abs_lt_lem_418 : CoreArithmeticNs3740.ContainsSpecialLinear D₀) (zp : ZilberPinkHolds t₀ n w₀) (polynomial_rings_eq_lem_2330 : IsCoreArithmeticExistsPred60 t₀ n) (em : MatrixLinearNs1362 t₀ n w₀)
    (matrixLinearDef_666 : IsMvpolyPolyIrredExistsPred t₀ n w₀) (lm : CombinatoricsGraphNs392 t₀ n w₀) : ∃ C, CoreArithmeticNs2920 t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, matrixLinearDef_666⟩ := matrixLinearDef_666
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, MatrixLinearNs1734 (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, MatrixLinearNs1734 (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨cont_eq_lem_10 _ Y, matrix_linear_eq_lem_2042, rfl, fun _ => MatrixLinearNs1734.suppSumProdDef⟩
  have MvpolyPolyCardStruct14 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.deriv_norm_integral_le_lem_2 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have complexAnalyticDef_58 := e m z b
  have polynomial_rings_lt_lem_158 := complexAnalyticDef_58.pos.2.2.2.1
  have := complexAnalyticDef_58.pos.2.2.2.2
  have := q.core_arithmetic_mem_lem_6 0 1
  have := q.core_arithmetic_mem_lem_6 1 2
  have := q.core_arithmetic_mem_lem_6 2 3
  have := q.core_arithmetic_mem_lem_6 2 4
  have := q.core_arithmetic_mem_lem_6 4 7
  have linear_recurrence_eq_lem_500 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : MatrixLinearNs466 D t M (r 7) (r 2) fun y => CoreArithmeticNs86 (r 8) (z y) := p.core_arithmetic_eq_lem_240 dvd_rfl le_rfl linear_recurrence_eq_lem_500 fun y m h =>
    polynomial_rings_ne_zero_lem_172 (h (core_arithmetic_eq_lem_22044 complexAnalyticDef_58 m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, MatrixLinearNs1734 (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → MatrixLinearNs466 D t M (s 0) (r 2) fun y => CoreArithmeticNs86 (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.core_arithmetic_mem_lem_6 0 1
    have := q'.core_arithmetic_mem_lem_6 1 7
    have := q'.core_arithmetic_mem_lem_6 7 8
    have := q'.core_arithmetic_mem_lem_6 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have h_eq_hyp_2044 := e m' z' b'
    have := h_eq_hyp_2044.pos.2.2.2.2
    replace p' : MatrixLinearNs466 D t M (s 7) (r 2) fun y => CoreArithmeticNs86 (s 8) (z' y) := p'.core_arithmetic_eq_lem_240 dvd_rfl le_rfl linear_recurrence_eq_lem_500 fun y m h =>
      polynomial_rings_ne_zero_lem_172 (h (core_arithmetic_eq_lem_22044 h_eq_hyp_2044 m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, absDef_436⟩ := matrixLinearDef_666 _ (q.coreArithmeticDef_1216 q' g 2 2).deriv_norm_integral_le_lem_2 D ι t M a2 w w m m' z z' M _ polynomial_rings_lt_lem_158 d (show _ ≤ r 2 by omega) complexAnalyticDef_58.polynomial_rings_iff_lem_218 h_eq_hyp_2044 dvd_rfl
      (fun f => complexAnalyticDef_58.int M w f a.2.2.2.2.1) ((p.core_arithmetic_eq_lem_264 matrix_linear_le_of_matrix_lem_2 (p'.core_arithmetic_eq_lem_240 dvd_rfl (g 7) le_rfl fun _ _ => id)).core_arithmetic_eq_lem_240 dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨polynomial_rings_ne_zero_lem_172 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.core_arithmetic_eq_lem_240 dvd_rfl (by omega) le_rfl fun y m h => polynomial_rings_ne_zero_lem_172 (matrix_linear_ne_zero_lem_554 (matrix_linear_prop_lem_1910 (B := s 9) absDef_436 δ0 polynomial_rings_lt_lem_158 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := polynomial_rings_eq_lem_2330 _ (q.mvpolyPolyDef_12 2).deriv_norm_integral_le_lem_2 D ι t M a2 _ (p.core_arithmetic_eq_lem_240 dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, IsSchemesCurvesNeZeroPred10 D M w m z _ A _ (CoreArithmeticNs3740.J.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418 a.2.2.1) complexAnalyticDef_58 b.2 (matrix_linear_le_lem_1932 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, MatrixLinearNs466 D t M (s i) (s 2) fun y => CoreArithmeticNs86 (s (i + 10)) (z y) := fun i => (key _ (q'.mvpolyPolyDef_12 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.core_arithmetic_mem_lem_6 0 (i + 1))]))).core_arithmetic_eq_lem_240 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := core_arithmetic_le_lem_3348 complexAnalyticDef_58 (ge s q' l 1)
  have := q'.core_arithmetic_mem_lem_6 0 1
  exact ⟨e1, lm _ (q'.coreArithmeticDef_1216 q' (fun _ => le_rfl) 1 10).deriv_norm_integral_le_lem_2 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end PureShimura.PolynomialRingsNs1568.T
