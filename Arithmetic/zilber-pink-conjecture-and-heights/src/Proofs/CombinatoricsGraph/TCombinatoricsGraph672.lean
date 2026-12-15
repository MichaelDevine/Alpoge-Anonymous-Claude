import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530
import Proofs.CombinatoricsGraph.TLogLe222

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs12 CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 CoreArithmeticNs1166 IsMultiplicativeSpectrumPoint WittSubspaceNs304 IsMatrixMatrixExistsPred24 IsMvpolyPolyExistsPred54 MatrixLinearNs596)
open CoreArithmeticNs3740 (SchemesCurvesNs922 Span MatrixLinearNs974)
open MatrixLinearNs1676.MatrixLinearNs2072 (matrix_linear_eq_lem_4126 combinatorics_graph_eq_lem_24 abelian_heights_le_lem_1046)
open W.LinearRecurrenceNs124 (exp_norm_le_lem_38)
section
variable (D₀ : PolynomialRingsNs280) (y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ) (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ) (n w₀ : ℕ)
def combinatoricsGraphDef_672 := PureShimuraBounds.ArtinGaloisNs2270.norm_le_of_abs_lem_20 fun h : MatrixLinearNs1676.IsLinIndepExistsPred22 ∧ CoreArithmeticNs3740.ArtinGaloisNs842 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def combinatoricsGraphDef_346 (c : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.norm_le_of_abs_lem_20 (fun h : CoreArithmeticNs3740.ArtinGaloisStruct224 ∧ 0 < w₀ ∧ CoreArithmeticNs3740.CutOutInWeight D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def combinatoricsGraphDef_662 (c : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.norm_le_of_abs_lem_20 (fun h : CoreArithmeticNs3740.IsExpNormExistsPred6 ∧ CoreArithmeticNs3740.CutOutInWeight D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def combinatoricsGraphDef_46 (c : ℕ) := PureShimuraBounds.ArtinGaloisNs2270.norm_le_of_abs_lem_20 (fun h : MatrixLinearNs1676.IdealSubmodulePrimeStruct2 ∧ CoreArithmeticNs3740.CutOutInWeight D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def combinatoricsGraphDef_640 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : W.IsPolynomialRingsExistsPred70 => h n
def coreArithmeticDef_244 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsPolynomialRingsExistsPred436 => h n
def MvpolyPolyPrimeStruct24 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : W.IsDetLogAbsExistsPred => h n
def combinatoricsGraphDef_130 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : CoreArithmeticNs3740.IsIdealPrimeExistsPred32 => h n
def combinatoricsGraphDef_320 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1676.IsAbsExistsPred218 => h n
variable {D₀}
def combinatoricsGraphDef_472 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : ZilberPinkHolds t₀ n w₀ => h
def combinatoricsGraphDef_606 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsCoreArithmeticExistsPred60 t₀ n => h
def combinatoricsGraphDef_334 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs1362 t₀ n w₀ => h
def combinatoricsGraphDef_190 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : MatrixLinearNs192 t₀ n w₀ => h
def combinatoricsGraphDef_272 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : IsMvpolyPolyIrredExistsPred t₀ n w₀ => h
def combinatoricsGraphDef_364 := PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 fun h : CombinatoricsGraphNs392 t₀ n w₀ => h
end
theorem abs_exists_lem_378 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {C a : ℕ} (p : C + 6 ≤ submoduleAbsDef_18) (q : a ≤ submoduleAbsDef_18) (k : ℕ) : ∃ c ≤ PureShimuraBounds.A (2 * k + 3) submoduleAbsDef_18, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (cont_eq_lem_10 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ PureShimuraBounds.A 3 submoduleAbsDef_18 from by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun X L l => le_trans (by
      rw [cont_eq_lem_10]; push_cast; linarith [Nat.ceil_lt_add_one l]) (matrix_linear_le_lem_1514 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 2 * k + 3 + 1) abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) u₀) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (artin_galois_prop_lem_222 t 7) (zero_le_one.trans u)
    rw [cont_eq_lem_10, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end PureShimura.PolynomialRingsNs1568.T
namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 CoreArithmeticNs1166 WittSubspaceNs304 MatrixLinearNs596 PolynomialRingsNs988 Int CoreArithmeticNs146 CoreArithmeticNs1856 IsPolynomialRingsExistsPred70 deriv_eq_zero_lem)
open CoreArithmeticNs3740 (ArtinGaloisNs842 CutOutInWeight)
open CoreArithmeticNs3740.J (core_arithmetic_iff_lem_556 matrix_linear_lt_lem_86 polynomial_rings_prop_lem_952)
variable {D₀ : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} {t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ} {n w₀ : ℕ}
theorem combinatorics_graph_exists_lem_62 {submoduleAbsDef_18 : ℕ} (h : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_672 D₀ y₀ t₀ n c w₀) : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_472 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, abelian_heights_eq_lem_2914, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 polynomial_rings_le_lem_1128 M w B m0 abelian_heights_eq_lem_2914 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, core_arithmetic_iff_lem_556.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    polynomial_rings_ne_zero_lem_172 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem combinatorics_graph_exists_lem_326 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (_ : n ≤ submoduleAbsDef_18) (h : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_662 D₀ y₀ t₀ n c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, combinatoricsGraphDef_606 t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun s q D ι t M ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, _, l, _⟩ P ⟨k, abs_exists_lem_148, v, f, nz, p⟩ => ⟨{y | ArtinGaloisNs2186 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j matrix_det_prod_eq_lem_42 g fg z => schemes_curves_eq_zero_of_diff_on_diff_lem matrix_linear_le_of_matrix_lem_2 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 polynomial_rings_le_lem_1128 _ _ _ (s 2) _
      (polynomial_rings_prop_lem_952 L.card_abs_eq_lem_4 m0) ?_ (matrix_linear_lt_lem_86 (witt_subspace_eq_lem_688 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.core_arithmetic_mem_lem_6 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem combinatorics_graph_exists_lem_52 {submoduleAbsDef_18 : ℕ} (h : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_346 D₀ y₀ t₀ n w₀ c) (zp : ZilberPinkHolds t₀ n w₀) : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_334 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, m0, abelian_heights_eq_lem_2914, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 polynomial_rings_le_lem_1128 M m0 abelian_heights_eq_lem_2914
  have e' : ∀ r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), PolynomialRingsNs852 D M w z → CoreArithmeticNs40 D M w z (s 1) := fun r z b =>
    core_arithmetic_le_lem_3348 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem combinatorics_graph_exists_lem_16 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (zp : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_472 t₀ n w₀ c) (polynomial_rings_eq_lem_2330 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_606 t₀ n c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, combinatoricsGraphDef_190 t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun s q D ι t M a w P d l nz p => ?_⟩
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
theorem combinatorics_graph_exists_lem_250 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_488 n c) (zp : ZilberPinkHolds t₀ n w₀) (em : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_334 t₀ n w₀ c)
    (sumDef_606 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_190 t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, combinatoricsGraphDef_272 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, sumDef_606⟩ := sumDef_606
  refine ⟨c + C + C', by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun s q D ι t M a k k' m m' A b M' Δ linear_recurrence_eq_lem_476 d l fa artin_galois_le_lem_2990 convexMeasureDef_96 ia p => ?_⟩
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
theorem combinatorics_graph_exists_lem_300 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (h : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_640 n c) (sumDef_606 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_190 t₀ n w₀ c) : ∃ c ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, combinatoricsGraphDef_364 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, sumDef_606⟩ := sumDef_606
  refine ⟨c + C, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun s q D ι t M a w r z d e p => ?_⟩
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
theorem combinatorics_graph_exists_lem_154 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (IsSchemesCurvesNeZeroPred10 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S) (b₀ : CoreArithmeticNs3740.ContainsSpecialLinear D₀) (zp : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_472 t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ submoduleAbsDef_18)
    (polynomial_rings_eq_lem_2330 : combinatoricsGraphDef_606 t₀ n C₁) (em : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_334 t₀ n w₀ c) (matrixLinearDef_666 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_272 t₀ n w₀ c) (lm : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_364 t₀ n w₀ c) :
    ∃ C ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, C₁ ≤ C ∧ CoreArithmeticNs2920 t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, matrixLinearDef_666⟩ := matrixLinearDef_666
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, fun D ι Y t M a => ?_⟩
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
  refine ⟨w, m, z, d, IsSchemesCurvesNeZeroPred10 D M w m z _ A _ (CoreArithmeticNs3740.J.matrix_linear_mem_of_mvpoly_poly_lem_134 b₀ a.2.2.1) complexAnalyticDef_58 b.2 (matrix_linear_le_lem_1932 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, MatrixLinearNs466 D t M (s i) (s 2) fun y => CoreArithmeticNs86 (s (i + 10)) (z y) := fun i => (key _ (q'.mvpolyPolyDef_12 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.core_arithmetic_mem_lem_6 0 (i + 1))]))).core_arithmetic_eq_lem_240 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := core_arithmetic_le_lem_3348 complexAnalyticDef_58 (ge s q' l 1)
  have := q'.core_arithmetic_mem_lem_6 0 1
  exact ⟨e1, lm _ (q'.coreArithmeticDef_1216 q' (fun _ => le_rfl) 1 10).deriv_norm_integral_le_lem_2 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end PureShimura.PolynomialRingsNs1568.T
namespace PureShimura.PolynomialRingsNs1568.T
open Matrix PureShimura.MatrixLinearNs1772.Q PureShimura.PolynomialRingsNs1568.K
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CombinatoricsGraphNs186 CoreArithmeticNs86 CoreArithmeticNs6 CoreArithmeticNs40 WittSubspaceNs304 MvpolyPolyAnalyticStruct4 IsDetLogAbsExistsPred ComplexAnalyticNs64)
open CoreArithmeticNs3740 (CutOutInWeight)
open CoreArithmeticNs3740.J (core_arithmetic_iff_lem_556)
variable {D₀ : PolynomialRingsNs280} {y₀ : IsPolynomialRingsEqPred490 D₀.n ℝ} {t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : WittSubspaceNs1120}
theorem matrix_linear_exists_of_prime_lem_18 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyAnalyticStruct4 S) (hk : ∃ c ≤ submoduleAbsDef_18, MvpolyPolyPrimeStruct24 n c) (IsIntegralExistsPred : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_46 D₀ y₀ t₀ n c)
    (abs_lt_lem_58 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_320 n c) (cut : CutOutInWeight D₀ y₀ t₀) (matrixLinearDef_666 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_272 t₀ n w₀ c) (_ : C₀ ≤ submoduleAbsDef_18) (tac_step_4 : CoreArithmeticNs2920 t₀ n w₀ S C₀) : ∃ C ≤ PureShimuraBounds.A 5 submoduleAbsDef_18, C₀ ≤ C ∧ ∀ s, MatrixLinearNs1734 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : PolynomialRingsNs280) p q, MatrixLinearNs2008 t₀ n D ι (s 0) t M → ArtinGaloisNs636 w₀ S C₀ D t M (s 0) w z → MatrixLinearNs2008 t₀ n D' ι' (s 0) t' M' →
      ArtinGaloisNs636 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → IsPolynomialRingsNeZeroPred E → E.n = D.n → IsMatrixPrimeNormExistsPred4 D' E p 1 (s 1) →
      (∀ finrank_submodule_exists_of_card_zmod_lem y, WittSubspaceNs304 E p t' finrank_submodule_exists_of_card_zmod_lem → ArtinGaloisNs2186 D' t' (s 11) y → ArtinGaloisNs2186 E finrank_submodule_exists_of_card_zmod_lem (s 12) (coreArithmeticDef_224 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', MatrixLinearNs1734 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 (s' 5) d ∧ ∀ η, E.MatrixLinearNs62 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.ComplexAnalyticNs154 j ∧
            CoreArithmeticNs6 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (coreArithmeticDef_224 (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, IsIntegralExistsPred⟩ := IsIntegralExistsPred
  obtain ⟨c₃, x₃, abs_lt_lem_58⟩ := abs_lt_lem_58
  obtain ⟨C₁, x₄, matrixLinearDef_666⟩ := matrixLinearDef_666
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 artinGaloisDef_678 en bp up q0 lq
  obtain ⟨-, deriv_norm_integral_le_lem_2, h_step_hyp_17070, -, -, -, MvpolyPolyCardStruct14, ln⟩ := a
  obtain ⟨h_le_hyp_9628, h_le_hyp_9062, h_step_hyp_534, ex', h_lt_hyp_1108, -, h_log_card_le_hyp_20, -⟩ := a'
  have := Q.core_arithmetic_mem_lem_6 0 1
  have := Q.core_arithmetic_mem_lem_6 1 2
  have := Q.core_arithmetic_mem_lem_6 2 3
  have := Q.core_arithmetic_mem_lem_6 3 4
  have := Q.core_arithmetic_mem_lem_6 4 5
  have := Q.core_arithmetic_mem_lem_6 5 6
  have := Q.core_arithmetic_mem_lem_6 6 7
  have := Q.core_arithmetic_mem_lem_6 7 12
  have := Q.core_arithmetic_mem_lem_6 12 18
  have := Q.core_arithmetic_mem_lem_6 18 21
  have := Q.core_arithmetic_mem_lem_6 21 23
  have := Q.core_arithmetic_mem_lem_6 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨finrank_submodule_exists_of_card_zmod_lem, h_step_hyp_17430⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_exists_lem_460 D' E p 1 (s 1) t' h_le_hyp_9628 artinGaloisDef_678 bp fun i => (ex' i).2
  have abs_le_lem_1766 : MatrixLinearNs2008 t₀ n E (p * ι') (s 1) finrank_submodule_exists_of_card_zmod_lem 3 := ⟨artinGaloisDef_678, en.trans_le deriv_norm_integral_le_lem_2, det_lt_lem_14 (matrix_linear_prop_of_matrix_lem_84 h_le_hyp_9628 h_step_hyp_534 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (h_step_hyp_17430 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (h_step_hyp_17430 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨h_prime_spectrum_hyp_2, prod_eq_lem_152, prop_fld_264, -, h_step_hyp_42364, mvpolyPolyDef_420⟩ := tac_step_4 E _ _ _ _ abs_le_lem_1766
  obtain ⟨coreArithmeticDef_222, ⟨h_step_hyp_29578, lE, LE⟩, pE⟩ := mvpolyPolyDef_420 _ (Q.mvpolyPolyDef_12 1).deriv_norm_integral_le_lem_2 le_rfl
  obtain ⟨coreArithmeticDef_430, ⟨β, lam, CoreArithmeticNs2332⟩, -⟩ := g.2.2 _ (Q.mvpolyPolyDef_12 1).deriv_norm_integral_le_lem_2 (show s 0 ≤ s 1 by omega)
  obtain ⟨h_step_hyp_36246, -, h_step_hyp_38368⟩ := g'.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl
  obtain ⟨k, abs_exists_lem_148, v, integralDef_28, matrixDef_726, core_arithmetic_eq_lem_15176⟩ : MatrixLinearNs466 E finrank_submodule_exists_of_card_zmod_lem 3 (s 13) (s 3) fun y => CoreArithmeticNs86 (s 23) (prop_fld_264 y) := pE 12
  change CoreArithmeticNs40 E 3 h_prime_spectrum_hyp_2 prop_fld_264 (s 2) at coreArithmeticDef_222
  change CoreArithmeticNs40 D M w z (s 2) at coreArithmeticDef_430
  obtain ⟨A, iA, norm_le_lem⟩ := IsIntegralExistsPred E _ _ finrank_submodule_exists_of_card_zmod_lem artinGaloisDef_678 abs_le_lem_1766.2.1 abs_le_lem_1766.2.2.1 abs_le_lem_1766.2.2.2.1 (E.core_arithmetic_eq_of_matrix_lem_476 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨core_arithmetic_iff_lem_556.2 integralDef_28, matrixDef_726⟩
  replace iA : CoreArithmeticNs3740.MatrixLinearNs974 E (s 4) A := ⟨iA.1, iA.2.1, MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_lem_4126 iA.2.2 (Q.p 3 4 (by omega))⟩
  have abs_exists_lem_12 := bp.2.2.2.2.1
  have polynomialRingsDef_92 := h_step_hyp_17070.2.2.2.2.1
  have bp' : IsMatrixPrimeNormExistsPred4 D' E (A * p) (s 4) (s 4) := det_lt_lem_14 (matrix_linear_prop_of_matrix_lem_84 artinGaloisDef_678 bp (matrix_linear_eq_of_det_abs_lem_2 iA.1 iA.2.2 abs_exists_lem_12)) (by omega) (by omega)
  obtain ⟨q', j₁, witt_subspace_eq_lem_336, core_arithmetic_prop_lem_3842, hj, ideal_zmod_eventually_lem, polynomial_rings_iff_lem_218, it⟩ := abs_lt_lem_58 E D' (A * p) (s 4) abs_le_lem_1766.2.1 artinGaloisDef_678 h_le_hyp_9628 bp'
    (h_step_hyp_534.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace core_arithmetic_prop_lem_3842 := core_arithmetic_prop_lem_3842.trans (Q.p 4 5 (by omega))
  have complexAnalyticDef_42 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [complexAnalyticDef_42] at polynomial_rings_iff_lem_218 it
  generalize D.n / D'.n = e at e0 le polynomial_rings_iff_lem_218 it ⊢
  obtain ⟨-, -, -, h_step_hyp_1430, h_step_hyp_44310⟩ := coreArithmeticDef_222.pos
  obtain ⟨-, -, -, polynomial_rings_lt_lem_158, h_step_hyp_60446⟩ := coreArithmeticDef_430.pos
  obtain ⟨-, -, -, h_le_hyp_8910, h_step_hyp_51664⟩ := h_step_hyp_36246.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have log_sum_prod_exists_lem := Q.m 2 3 (a := e) (b := h_prime_spectrum_hyp_2) (by omega) (by omega)
  have MatrixLinearNs328 : 0 < M' * (3 * q') := by positivity
  have y' := h_step_hyp_534.2.2.2.1 _ cut.matrix_linear_eq_lem_14106.2.2.2
  have sz : MatrixLinearNs466 D' t' (3 * q') (s 11) (s 4) fun y => CoreArithmeticNs86 (s 23) (j₁ y ^ h_prime_spectrum_hyp_2 • prop_fld_264 (coreArithmeticDef_224 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, polynomial_rings_iff_lem_218 3 k v integralDef_28, ⟨_, y', mul_ne_zero (pow_ne_zero _ (ideal_zmod_eventually_lem _ y')) (by
      rwa [matrix_linear_eq_of_matrix_lem_776, ← matrix_linear_eq_of_matrix_lem_776 p])⟩, fun y o nz => matrix_eq_lem_132 (core_arithmetic_eq_lem_15176 _ (by
        rw [matrix_linear_eq_of_matrix_lem_776]
        exact (up finrank_submodule_exists_of_card_zmod_lem y h_step_hyp_17430 o).matrix_linear_eq_lem_120 iA abs_exists_lem_12 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (ideal_zmod_eventually_lem y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, h_eq_hyp_6890, matrix_linear_mem_lem_1776, MatrixLinearNs352⟩ := matrixLinearDef_666 _ (Q.coreArithmeticDef_1216 Q (fun _ => le_rfl) 6 17).deriv_norm_integral_le_lem_2 D' ι' t' (M' * (3 * q')) ⟨h_le_hyp_9628, h_le_hyp_9062,
    det_lt_lem_14 h_step_hyp_534 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', MatrixLinearNs328, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * h_prime_spectrum_hyp_2) w' prod_eq_lem_152 r' (fun y => j₁ y ^ h_prime_spectrum_hyp_2 • prop_fld_264 (coreArithmeticDef_224 (A * p) y)) z' M' _ (mul_pos e0 h_step_hyp_1430) g'.1
    (show _ ≤ s 6 by omega) (fun i => witt_subspace_eq_lem_1516 (polynomial_rings_iff_lem_218 3 h_prime_spectrum_hyp_2 _ (coreArithmeticDef_222.polynomial_rings_iff_lem_218 i)) (dvd_mul_left _ _)) h_step_hyp_36246 (dvd_mul_right _ _)
    (fun f => it 3 h_prime_spectrum_hyp_2 prod_eq_lem_152 prop_fld_264 _ _ w' f coreArithmeticDef_222 MatrixLinearNs328) (((sz.core_arithmetic_eq_lem_240 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).core_arithmetic_eq_lem_264 matrix_linear_le_of_matrix_lem_2
      ((h_step_hyp_38368 11).core_arithmetic_eq_lem_240 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).core_arithmetic_eq_lem_240 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, polynomial_rings_ne_zero_lem_172 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change CombinatoricsGraphNs186 (s 24) d₁ at matrix_linear_mem_lem_1776
  simp only [smul_smul] at MatrixLinearNs352
  obtain ⟨matrix_linear_prop_lem_860, h_step_hyp_57800, h_step_hyp_47378, dA⟩ := MatrixLinearNs1676.MatrixLinearNs2072.matrix_linear_eq_of_det_abs_lem iA.1 abs_exists_lem_12 iA.2.2
  replace h_step_hyp_47378 := h_step_hyp_47378.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', h_eq_hyp_9594⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) h_step_hyp_1430
  obtain ⟨c', -⟩ := matrix_linear_le_lem_368 D'
  obtain ⟨IsSumEqPred54, -⟩ := matrix_linear_le_lem_368 E
  refine ⟨h_prime_spectrum_hyp_2, h_step_hyp_1430, by omega, fun N s' Q' MatrixLinearNs996 l1 sqrtNormIntegralDef => ?_⟩
  have WittSubspaceWeightNs10 : 0 < q * N * matrix_linear_prop_lem_860 := by positivity
  obtain ⟨ν, h_lt_hyp_206, h_step_hyp_33076, co⟩ := mvpoly_poly_tot_deg_exists_lem_18 D E r prod_eq_lem_152 M 3 w h_prime_spectrum_hyp_2 z prop_fld_264 _ _ WittSubspaceWeightNs10 coreArithmeticDef_430 coreArithmeticDef_222 g.2.1 h_step_hyp_42364
  obtain ⟨d₂, h_eq_hyp_630, matrix_linear_ne_zero_lem_38, T1⟩ := hk D E r prod_eq_lem_152 M 3 w h_prime_spectrum_hyp_2 z prop_fld_264 (s 2) β h_step_hyp_29578 lam lE (s 18) _ ν deriv_norm_integral_le_lem_2 (by omega) (by omega)
    (polynomialRingsDef_92.trans (Int.ofNat_le.2 (by omega))) (abs_exists_lem_12.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) WittSubspaceWeightNs10 h_lt_hyp_206 coreArithmeticDef_430 coreArithmeticDef_222
    (mvpoly_poly_eq_lem_244 CoreArithmeticNs2332 (Q.p 2 5 (by omega)) le_rfl) (mvpoly_poly_eq_lem_244 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.core_arithmetic_mem_lem_6 0 1
  have := Q'.core_arithmetic_mem_lem_6 1 2
  have := Q'.core_arithmetic_mem_lem_6 2 3
  have := Q'.core_arithmetic_mem_lem_6 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * matrix_linear_prop_lem_860 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have linear_recurrence_eq_lem_486 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le polynomialRingsDef_92)
    have linear_recurrence_eq_lem_500 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le abs_exists_lem_12)
    generalize (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs = a at h_step_hyp_33076 linear_recurrence_eq_lem_486
    generalize (matrix_linear_mem_lem_2370 E.L ℤ).det.natAbs = b at h_step_hyp_33076 linear_recurrence_eq_lem_500
    have mvpoly_poly_eq_lem_1986 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have polynomial_rings_eq_lem_4406 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have polynomial_rings_eq_lem_3516 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have matrixLinearDef_900 := log_le_lem_222 (b := a * b * (M * 3)) (e := D.n ^ 2) MatrixLinearNs996 q0 h_step_hyp_57800 h_lt_hyp_206 (h_step_hyp_33076.trans_eq (by simp only [mul_assoc])) sqrtNormIntegralDef
    generalize a * b * (M * 3) = c at polynomial_rings_eq_lem_4406 matrixLinearDef_900
    generalize D.n ^ 2 = f at polynomial_rings_eq_lem_3516 matrixLinearDef_900
    have polynomial_rings_exists_lem_690 := Q'.m 1 2 (a := 2 * (q + s' 0 + matrix_linear_prop_lem_860) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + matrix_linear_prop_lem_860) + c) * f = u at polynomial_rings_exists_lem_690 matrixLinearDef_900
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 WittSubspaceWeightNs10) (Nat.one_le_cast.2 h_lt_hyp_206))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl matrixLinearDef_900) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + matrix_linear_prop_lem_860 + u) + 2) (by omega))
  have core_arithmetic_le_lem_1308 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace matrix_linear_mem_lem_1776 := W.MatrixLinearNs852.mono matrix_linear_mem_lem_1776 core_arithmetic_le_lem_1308
  replace matrix_linear_ne_zero_lem_38 := W.MatrixLinearNs852.mono matrix_linear_ne_zero_lem_38 lb
  have h_le_hyp_10052 : ((w' + e * h_prime_spectrum_hyp_2 : ℕ) : ℝ) * s' 3 + (h_prime_spectrum_hyp_2 + w : ℕ) * s' 3 ≤ s' 5 := by
    have mvpoly_poly_eq_lem_1986 := Q'.m 3 4 (a := w' + e * h_prime_spectrum_hyp_2) (b := s' 3) (by omega) (by omega)
    have polynomial_rings_eq_lem_4406 := Q'.m 3 4 (a := h_prime_spectrum_hyp_2 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ h_eq_hyp_630) (pow_ne_zero _ h_eq_hyp_6890), W.MatrixLinearNs852.mono (W.MatrixLinearNs852.mul (W.MatrixLinearNs852.pow matrix_linear_ne_zero_lem_38 _) (W.MatrixLinearNs852.pow matrix_linear_mem_lem_1776 _)) h_le_hyp_10052,
    fun η h_step_hyp_9884 val_fld_6522 => ?_⟩
  have i' := artin_galois_le_lem_3078 h_step_hyp_9884 (MatrixLinearNs1676.MatrixLinearNs2072.det_eq_lem_346 iA.1)
  have d' := artin_galois_exists_lem_330 (mul_pos q0 MatrixLinearNs996) h_step_hyp_57800 val_fld_6522 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have PolynomialRingsNs1402 := matrix_linear_eq_lem_6332 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ h_prime_spectrum_hyp_2) (show CoreArithmeticNs6 D'.X _ d₂ h_prime_spectrum_hyp_2 w
    (fun y => j (coreArithmeticDef_224 (A * p) y) • z (coreArithmeticDef_224 (η * A⁻¹) (coreArithmeticDef_224 (A * p) y))) fun y => prop_fld_264 (coreArithmeticDef_224 (A * p) y) from
      ⟨fun i => polynomial_rings_eq_lem_2402 (T1.1 i) bp'.2.2.2.1, fun i => polynomial_rings_eq_lem_2402 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, h_eq_hyp_9594, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, coreArithmeticDef_224 (η * A⁻¹) (coreArithmeticDef_224 (A * p) y) = coreArithmeticDef_224 (η * p) y := fun y => by
    rw [← matrix_linear_eq_of_matrix_lem_776, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.ConvexMeasureSitesNs.det_mem_lem_28 iA.1)]
  simp only [smul_smul, e1] at PolynomialRingsNs1402
  rw [show h_prime_spectrum_hyp_2 * (e * w) = w * (e * h_prime_spectrum_hyp_2) by ring]
  exact ⟨_, (submoduleMatrixDef D').mul_mem ((submoduleMatrixDef D').smul_mem ((submoduleMatrixDef D').pow_mem hj w) ρ') (polynomial_rings_eq_of_matrix_lem_22 L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 c' IsSumEqPred54
    (L.submodule_abs_mem_lem_16 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    matrix_linear_lt_lem_376 (matrix_linear_prop_lem_196 (matrix_linear_lt_lem_376 PolynomialRingsNs1402 lb) (matrix_linear_lt_lem_376 MatrixLinearNs352 core_arithmetic_le_lem_1308) matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_1776 h_step_hyp_1430 polynomial_rings_lt_lem_158 h_le_hyp_8910 (mul_pos e0 h_step_hyp_1430)) h_le_hyp_10052⟩
theorem combinatorics_graph_prop_lem_174 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (IsSchemesCurvesNeZeroPred10 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S) (mvpoly_poly_tot_deg_exists_lem_18 : MvpolyPolyAnalyticStruct4 S) (cut : CutOutInWeight D₀ y₀ t₀) (ln : n ≤ submoduleAbsDef_18) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_672 D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_346 D₀ y₀ t₀ n w₀ c) (polynomial_rings_eq_lem_2330 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_662 D₀ y₀ t₀ n c)
    (IsIntegralExistsPred : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_46 D₀ y₀ t₀ n c) (la : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_640 n c) (ch : ∃ c ≤ submoduleAbsDef_18, coreArithmeticDef_244 n c) (hk : ∃ c ≤ submoduleAbsDef_18, MvpolyPolyPrimeStruct24 n c)
    (re : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_488 n c) (fa : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_130 n c) (abs_lt_lem_58 : ∃ c ≤ submoduleAbsDef_18, combinatoricsGraphDef_320 n c) : PureShimuraBounds.PolynomialRingsNs78.CoreArithmeticNs3754 S D₀ n (PureShimuraBounds.A 99 submoduleAbsDef_18) := by
  classical
  replace zp := combinatorics_graph_exists_lem_62 zp
  have coeff_exists_lem_24 : ZilberPinkHolds t₀ n w₀ := zp.imp fun _ h => h.2
  replace polynomial_rings_eq_lem_2330 := combinatorics_graph_exists_lem_326 abs_lt_lem_418 matrix_linear_le_of_matrix_lem_2 ln polynomial_rings_eq_lem_2330
  replace em := combinatorics_graph_exists_lem_52 em coeff_exists_lem_24
  have sumDef_606 := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 10) (combinatorics_graph_exists_lem_16 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) matrix_linear_le_of_matrix_lem_2 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 zp) polynomial_rings_eq_lem_2330)
  have matrixLinearDef_666 := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 15) (combinatorics_graph_exists_lem_250 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) matrix_linear_le_of_matrix_lem_2 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 re) coeff_exists_lem_24 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 em) sumDef_606)
  obtain ⟨LinearRecurrenceNs138, xs, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330
  obtain ⟨C₀, x₀, artin_galois_le_lem_820, tac_step_4⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 20) (combinatorics_graph_exists_lem_154 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) matrix_linear_le_of_matrix_lem_2 IsSchemesCurvesNeZeroPred10 cut.matrix_linear_eq_lem_14106.2.1 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 zp) (PureShimuraBounds.ArtinGaloisNs2270.up xs) polynomial_rings_eq_lem_2330 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 em) matrixLinearDef_666
    (PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (combinatorics_graph_exists_lem_300 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) matrix_linear_le_of_matrix_lem_2 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 la) sumDef_606)))
  obtain ⟨C₁, x₁, h_step_hyp_20846, abs_ne_zero_lem_140⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 25) (matrix_linear_exists_of_prime_lem_18 (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) matrix_linear_le_lem_368 matrix_linear_le_of_matrix_lem_2 mvpoly_poly_tot_deg_exists_lem_18 (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 hk) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 IsIntegralExistsPred) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 abs_lt_lem_58) cut (PureShimuraBounds.ArtinGaloisNs2270.mvpoly_poly_le_of_submodule_lem matrixLinearDef_666) x₀ tac_step_4)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using IsCoreArithmeticExistsPred22 cut tac_step_4
  obtain ⟨c, wittSubspaceDef_1026, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 99) (abs_exists_lem_378 (C := C₁ + c₁ + c₂ + n) (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 30) abs_lt_lem_418) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ln) 31)
  refine ⟨c, wittSubspaceDef_1026, r, z, fun D ι X M h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070 M0 LinearRecurrenceNs110 MvpolyPolyCardStruct14 => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.matrix_linear_eq_lem_14106.1 d₀ det_le_lem_26 three_pos dvd_rfl le_add_self
    have q := matrix_linear_eq_lem_2042 (C := C₁ + c₁ + c₂ + n) (Y := PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3 + n + Q₀)
    have l := hc (PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : cont_eq_lem_10 (C₁ + c₁ + c₂ + n) (PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3 + n + Q₀) 31 ≤ (PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : cont_eq_lem_10 (C₁ + c₁ + c₂ + n) (PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3 + n + Q₀) 0 = PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3 + n + Q₀ := rfl
    generalize cont_eq_lem_10 (C₁ + c₁ + c₂ + n) (PureShimuraBounds.PolynomialRingsNs78.det_le_lem_16 D₀ + 3 + n + Q₀) = s at q l s0
    have := q.core_arithmetic_mem_lem_6 0 2
    have := q.core_arithmetic_mem_lem_6 4 14
    have := q.core_arithmetic_mem_lem_6 14 31
    obtain ⟨k, abs_exists_lem_148, v, f, nz, p⟩ := (g.2.2 s q.deriv_norm_integral_le_lem_2 (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := polynomial_rings_eq_lem_2330 _ (q.mvpolyPolyDef_12 2).deriv_norm_integral_le_lem_2 D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.IsMultiplicativeSpectrumPoint D₀ (s 4) y ∧ CoreArithmeticNs86 (s 14) (z D₀ 3 y)) ⟨k, abs_exists_lem_148, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, matrix_linear_le_lem_1932 h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 (h2 y m).2.1 (by omega),
      polynomial_rings_ne_zero_lem_172 (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ wittSubspaceDef_1026 ln
  obtain ⟨s, Q, s0, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ : ∃ s, MatrixLinearNs1734 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', MatrixLinearNs1734 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨cont_eq_lem_10 _ (X + n), matrix_linear_eq_lem_2042, rfl, fun L l =>
    ⟨_, (matrix_linear_eq_lem_2042 (Y := X + n + ⌈L⌉₊)).mvpolyPolyDef_12 24, matrix_linear_eq_lem_2042.suppSumProdDef le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (matrix_linear_eq_lem_2042.core_arithmetic_mem_lem_6 0 24))), hc X L l⟩⟩
  have := Q.core_arithmetic_mem_lem_6 0 1
  have := Q.core_arithmetic_mem_lem_6 1 2
  have := Q.core_arithmetic_mem_lem_6 2 3
  have := Q.core_arithmetic_mem_lem_6 3 4
  have := Q.core_arithmetic_mem_lem_6 4 11
  have := Q.core_arithmetic_mem_lem_6 11 17
  have := Q.core_arithmetic_mem_lem_6 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 0 le_rfl
    have := Q'.core_arithmetic_mem_lem_6 0 7
    rw [add_zero] at core_arithmetic_le_lem_1308
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast core_arithmetic_le_lem_1308)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X h_step_hyp_36044 deriv_norm_integral_le_lem_2 h_step_hyp_17070 M0 LinearRecurrenceNs110 MvpolyPolyCardStruct14
  rw [s0] at a g
  obtain ⟨coreArithmeticDef_430, ⟨β, lam, CoreArithmeticNs2332⟩, -⟩ := g.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl
  refine ⟨⟨w, core_arithmetic_le_lem_3348 coreArithmeticDef_430 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' h_le_hyp_9628 h_step_hyp_534 h_lt_hyp_1108 h_step_hyp_14064 h_log_card_le_hyp_20 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) deriv_norm_integral_le_lem_2 (by omega) coreArithmeticDef_430 β lam (s 17) (Nat.cast_nonneg _)
      (mvpoly_poly_eq_lem_244 CoreArithmeticNs2332 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have convexMeasureDef_642 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ convexMeasureDef_642
    exact ⟨σ, 𝔇, β, h, exp_le_lem_670 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl sqrtNormIntegralDef) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans core_arithmetic_le_lem_1308), h2⟩
  by_cases mvpoly_poly_det_exists_lem_2 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.MatrixLinearNs852.mono W.MatrixLinearNs852.mvpoly_poly_eq_lem (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (mvpoly_poly_det_exists_lem_2 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X h_le_hyp_9628 (mvpoly_poly_det_exists_lem_2.trans deriv_norm_integral_le_lem_2) h_step_hyp_534 h_lt_hyp_1108 h_step_hyp_14064 h_log_card_le_hyp_20
  rw [s0] at a' g'
  obtain ⟨-, -, -, abelianHeightsDef_260, lw⟩ := coreArithmeticDef_430.pos
  obtain ⟨-, -, -, h_step_hyp_36454, lw'⟩ := (g'.2.2 s Q.deriv_norm_integral_le_lem_2 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X deriv_norm_integral_le_lem_2 h_step_hyp_36044 h_le_hyp_9628 h_step_hyp_534.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos mvpoly_poly_det_exists_lem_2 (Nat.pos_of_ne_zero fun z => h_le_hyp_9628.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have complex_analytic_eq_lem_634 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => abs_ne_zero_lem_140 s Q.deriv_norm_integral_le_lem_2 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (det_lt_lem_14 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun finrank_submodule_exists_of_card_zmod_lem y x ⟨l', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ =>
      ArtinGaloisNs2186.mono ((f2 p hp).2.2.2.1 t' finrank_submodule_exists_of_card_zmod_lem _ l' y x mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516) complex_analytic_eq_lem_634) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have val_iff_lem_160 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp val_iff_lem_160
  have mvpoly_poly_eq_lem_1986 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have polynomial_rings_eq_lem_4406 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 h_step_hyp_36454, mul_pos p0 (mul_pos e0 abelianHeightsDef_260), polynomial_rings_eq_lem_4406.trans (by omega), fun N MatrixLinearNs996 => ?_⟩
  obtain ⟨s', Q', l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 _ (Real.log_natCast_nonneg N)
  choose! d d0 mvpoly_poly_tot_deg_le_lem_236 hd using fun p hp => hm p hp N s' Q'.deriv_norm_integral_le_lem_2 MatrixLinearNs996 l1 sqrtNormIntegralDef
  have := Q'.core_arithmetic_mem_lem_6 0 5
  have := Q'.core_arithmetic_mem_lem_6 5 6
  have hT : ∀ T ⊆ 𝓓, CombinatoricsGraphNs186 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.MatrixLinearNs852.mono (W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem T d _ fun p m => mvpoly_poly_tot_deg_le_lem_236 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.MatrixLinearNs852.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have core_arithmetic_le_lem_2090 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) core_arithmetic_le_lem_1308
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow zp μ) core_arithmetic_le_lem_2090, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, h_step_hyp_9884, rfl, val_fld_6522⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := val_iff_lem_160 p hp
  refine (hd p hp η h_step_hyp_9884 val_fld_6522).imp fun j T => ⟨T.1, ?_⟩
  have T1 := matrix_linear_le_lem_570 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have abs_exists_lem_148 := Nat.le_mul_of_pos_left k (m0 p hp)
  have MatrixLinearNs352 := matrix_linear_le_lem_570 (core_arithmetic_eq_lem_12598 T1 (Nat.pos_of_mul_pos_left p0)) (W.MatrixLinearNs852.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le abs_exists_lem_148]) core_arithmetic_le_lem_2090)
  rwa [← pow_add, Nat.sub_add_cancel abs_exists_lem_148, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at MatrixLinearNs352
end PureShimura.PolynomialRingsNs1568.T
