import Proofs.PolynomialRings.PolynomialRingsNs1266Matrix538
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1266
open CoreArithmeticNs1168.K CoreArithmeticNs2522 Matrix Complex MvPolynomial Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : CoreArithmeticNs194 (Fin g)} {κ : ℂ}

def sumMatrixDef_12 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (IsIdealCardAbsExistsPred a l ⬝ᵥ z)) * term Ω a l

theorem polynomial_rings_eq_lem_5538 (h : Ω.IsSymm) (c a : V (Fin g)) :
    mvpoly_poly_eq_lem_4 1 c (CoreArithmeticNs1748 Ω) a = ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) * sumMatrixDef_12 Ω c (convex_measure_exists_lem_240 Ω a) := by
  rw [mvpoly_poly_eq_lem_4, ofReal_one, one_mul, ← matrix_linear_eq_lem_10374 h, exp_norm_sum_eq_lem, sumMatrixDef_12, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [matrix_linear_eq_lem_12612 h c a l]

theorem sum_eq_lem_532 (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_900 s M Ω z b = coreArithmeticDef_2526 b * ∑' l, matrixDef_272 s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z)) * term Ω (IsConvexMeasureExistsPred2 b) l) := by
  rw [matrixDef_900, matrixSumMatrixDef_30, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l := by
    funext j; simp [IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2]
  have k : 2 * (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2 + (fun i => 2 * (l i : ℂ) + (IsConvexMeasureExistsPred2 b).1 i) ⬝ᵥ artinGaloisDef_132 (IsConvexMeasureExistsPred2 b).2 := by
    simp only [dotProduct, IsIdealCardAbsExistsPred, artinGaloisDef_132, IsConvexMeasureExistsPred2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ z + IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [matrixDef_738]
  rw [e, coreArithmeticDef_2526, term, ← matrix_linear_eq_lem_4958, mul_left_comm, ← matrix_linear_eq_lem_4958, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem polynomial_rings_eq_lem_5824 (z : Fin g → ℂ) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_900 0 M Ω z b = coreArithmeticDef_2526 b * sumMatrixDef_12 Ω (IsConvexMeasureExistsPred2 b) z := by
  rw [sum_eq_lem_532, sumMatrixDef_12]
  simp [matrixDef_272]

theorem polynomial_rings_eq_lem_5216 (j : Fin g) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_900 {j} M Ω 0 b = coreArithmeticDef_2526 b * mvpoly_poly_ideal_eq_zero_lem_10 Ω (IsConvexMeasureExistsPred2 b) (some j) := by
  rw [sum_eq_lem_532, exp_norm_sum_eq_lem]
  congr 1
  refine tsum_congr fun l => ?_
  simp [matrixDef_272, IsIdealCardAbsExistsPred, IsConvexMeasureExistsPred2, matrix_linear_ne_zero_lem_322]

theorem matrix_linear_eq_lem_11578 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    mvpoly_poly_ideal_eq_zero_lem_10 Ω (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * mvpoly_poly_ideal_eq_zero_lem_10 Ω a j := by
  rw [exp_norm_sum_eq_lem, exp_norm_sum_eq_lem, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (IsIdealCardAbsExistsPred a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : IsIdealCardAbsExistsPred (a + polynomial_rings_ne_zero_of_matrix_abs_lem l) n = IsIdealCardAbsExistsPred a (n + l.1) := by
    funext i; simp [IsIdealCardAbsExistsPred, polynomial_rings_ne_zero_of_matrix_abs_lem]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + polynomial_rings_ne_zero_of_matrix_abs_lem l).1 i) ⬝ᵥ artinGaloisDef_132 (a + polynomial_rings_ne_zero_of_matrix_abs_lem l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (polynomial_rings_ne_zero_of_matrix_abs_lem l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ artinGaloisDef_132 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, artinGaloisDef_132, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← matrix_linear_eq_lem_4958, ← add_assoc, matrix_linear_eq_lem_4958 _ (2 * _),
    sum_prod_mem_lem_78, mul_one, add_left_comm]

theorem polynomial_rings_eq_lem_2062 (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    mvpoly_poly_eq_lem_4 1 (c + polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * mvpoly_poly_eq_lem_4 1 c (CoreArithmeticNs1748 W) a := by
  have e := core_arithmetic_eq_lem_21730 (Ω := W) (a + c) l none
  rw [core_arithmetic_eq_lem_7624 h, core_arithmetic_eq_lem_7624 h] at e
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  congr 2
  rw [PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l) a]
  push_cast
  ring

theorem polynomial_rings_exists_lem_622 (T : CoreArithmeticNs194 (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : CoreArithmeticNs160 g M) (l : MatrixLinearNs1568 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (IsConvexMeasureExistsPred2 b) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278 = IsConvexMeasureExistsPred2 (s.map b) + polynomial_rings_ne_zero_of_matrix_abs_lem (l b) ∧
      s.phase b = coreArithmeticDef_2526 b * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (IsConvexMeasureExistsPred2 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (s.map b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (l b))) / coreArithmeticDef_2526 (s.map b)) ∧
      ∀ b, CoreArithmeticNs22 (M / 2) (IsConvexMeasureExistsPred2 b) 0 → CoreArithmeticNs22 (M / 2) (IsConvexMeasureExistsPred2 (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.combinatorics_graph_eq_lem_5444
  have h₁ (b : MatrixLinearNs1568 (Fin g) M) : ∃ (b' : MatrixLinearNs1568 (Fin g) M) (l : _), γ.map (IsConvexMeasureExistsPred2 b) = IsConvexMeasureExistsPred2 b' + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨b', l, e⟩ := (((γ.prop_fld_1958 M _ _).2 (matrix_linear_eq_lem_5776 hM dvd_rfl b)).trans
      (γ.map_zero.core_arithmetic_prop_lem_3772 h₂ hM)).convex_measure_eq_zero_lem_962 hM
    exact ⟨b', l, by simpa [core_arithmetic_eq_lem_118, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : CoreArithmeticNs22 1 (γ.map (IsConvexMeasureExistsPred2 b)) (IsConvexMeasureExistsPred2 (σ b)) := ⟨l b, by simp [hσ, core_arithmetic_eq_lem_118]⟩
  refine ⟨⟨σ, fun b => coreArithmeticDef_2526 b * γ.phase (IsConvexMeasureExistsPred2 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (σ b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (l b))) /
    coreArithmeticDef_2526 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ (matrix_linear_eq_lem_5776 hM dvd_rfl b)
    exact ⟨b', combinatorics_graph_eq_lem_5174 ((h₃ b').symm.trans e)⟩
  · have k (b : MatrixLinearNs1568 (Fin g) M) : coreArithmeticDef_2526 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]
    have k' : γ.phase (IsConvexMeasureExistsPred2 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, ← core_arithmetic_eq_lem_118, γ.combinatorics_graph_eq_lem_258 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, combinatorics_graph_eq_lem_5814 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.prop_fld_1958 4 _ _).1 (hq.trans (γ.map_zero.core_arithmetic_prop_lem_3772 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ((γ.prop_fld_1958 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.polynomial_rings_eq_lem_88 hM2 (one_dvd _)).trans
      (((γ.prop_fld_1958 (M / 2) _ _).2 hb).trans (γ.map_zero.core_arithmetic_prop_lem_3772 hE hM2))

theorem polynomial_rings_iff_lem_238 (hM : 0 < M) (h₂ : 2 ∣ M) (b : MatrixLinearNs1568 (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ CoreArithmeticNs22 (M / 2) (IsConvexMeasureExistsPred2 b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using e _ (h j).1
    · simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [IsConvexMeasureExistsPred2, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem] using congrFun (congrArg Prod.snd hl) j)⟩

def IsMatrixMatrixEqPred16 (T : CoreArithmeticNs194 (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  artinGaloisDef_132 (T.map a).1 ⬝ᵥ convex_measure_exists_lem_240 W (T.map a) - artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a

theorem polynomial_rings_eq_of_matrix_lem_102 (h_step_hyp_61992 : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) {a a' : V (Fin g)} (ha : convex_measure_exists_lem_240 Ω a' = I • convex_measure_exists_lem_240 Ω a) :
    IsMatrixMatrixEqPred16 T Ω W a' = -IsMatrixMatrixEqPred16 T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => artinGaloisDef_132 (T.map x).1 ⬝ᵥ convex_measure_exists_lem_240 W (T.map y) - artinGaloisDef_132 x.1 ⬝ᵥ convex_measure_exists_lem_240 Ω y
  have hβ (x y : V (Fin g)) : β x y = (artinGaloisDef_132 (T.map x).1 ᵥ* A - artinGaloisDef_132 x.1) ⬝ᵥ convex_measure_exists_lem_240 Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [matrix_linear_eq_lem_1368 hW (T.map x) (T.map y), matrix_linear_eq_lem_1368 h_step_hyp_61992 x y, T.sym_map]
    ring
  calc IsMatrixMatrixEqPred16 T Ω W a' = β a' a' := rfl
    _ = (artinGaloisDef_132 (T.map a').1 ᵥ* A - artinGaloisDef_132 a'.1) ⬝ᵥ (I • convex_measure_exists_lem_240 Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((artinGaloisDef_132 (T.map a).1 ᵥ* A - artinGaloisDef_132 a.1) ⬝ᵥ (I • convex_measure_exists_lem_240 Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -IsMatrixMatrixEqPred16 T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section CoreArithmeticNs1810
variable {s : CoreArithmeticNs160 g M} {l : MatrixLinearNs1568 (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (IsConvexMeasureExistsPred2 b) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278 = IsConvexMeasureExistsPred2 (s.map b) + polynomial_rings_ne_zero_of_matrix_abs_lem (l b) ∧
      s.phase b = coreArithmeticDef_2526 b * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (IsConvexMeasureExistsPred2 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (s.map b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (l b))) / coreArithmeticDef_2526 (s.map b))
include hs

theorem polynomial_rings_eq_lem_6836 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_900 0 M Ω (convex_measure_exists_lem_240 Ω a) b =
      κ * s.phase b * ex (IsMatrixMatrixEqPred16 T Ω W a) * matrixDef_900 0 M W (convex_measure_exists_lem_240 W (T.map a)) (s.map b) := by
  have e := h.card_exists_lem_116 (IsConvexMeasureExistsPred2 b) a
  rw [(hs b).1, polynomial_rings_eq_lem_2062 hW.1, polynomial_rings_eq_lem_5538 hW.1, polynomial_rings_eq_lem_5538 h_step_hyp_61992.1] at e
  have hq : ex (IsMatrixMatrixEqPred16 T Ω W a) * ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) = ex (artinGaloisDef_132 (T.map a).1 ⬝ᵥ convex_measure_exists_lem_240 W (T.map a)) := by
    rw [← matrix_linear_eq_lem_4958, IsMatrixMatrixEqPred16, sub_add_cancel]
  rw [← hq] at e
  have n0 : coreArithmeticDef_2526 (s.map b) ≠ 0 := PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _
  rw [polynomial_rings_eq_lem_5824, polynomial_rings_eq_lem_5824, (hs b).2]
  apply mul_left_cancel₀ (matrix_linear_ne_zero_lem_362 (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))
  field_simp
  linear_combination (coreArithmeticDef_2526 b) * e

theorem polynomial_rings_eq_lem_5928 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) (b : MatrixLinearNs1568 (Fin g) M) :
    matrixDef_668 M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : convex_measure_exists_lem_240 X (0 : V (Fin g)) = 0 := by
    funext i; simp [convex_measure_exists_lem_240, artinGaloisDef_132, mulVec, dotProduct]
  have e := polynomial_rings_eq_lem_6836 hs h h_step_hyp_61992 hW 0 b
  rw [map_zero, p0, p0, IsMatrixMatrixEqPred16, map_zero, p0, p0, dotProduct_zero, sub_zero, matrix_linear_ne_zero_lem_322,
    mul_one] at e
  rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, e, CoreArithmeticNs160.null, matrixDef_668,
    combinatorics_graph_eq_of_matrix_lem_98]
  ring

theorem sum_eq_of_matrix_lem_58 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) (e : MatrixLinearNs1568 (Fin g) M) (j : Fin g) :
    matrixDef_900 {j} M Ω 0 e = κ * s.phase e * ∑ i, matrixDef_900 {i} M W 0 (s.map e) * A i j := by
  have n0 : coreArithmeticDef_2526 (s.map e) ≠ 0 := PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _
  rw [polynomial_rings_eq_lem_5216, h.sum_eq_lem_1662 h_step_hyp_61992 hW hA, (hs e).1]
  simp only [matrix_linear_eq_lem_11578, polynomial_rings_eq_lem_5216, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem polynomial_rings_eq_of_matrix_lem_88 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, convex_measure_exists_lem_240 W (T.map a) = A *ᵥ convex_measure_exists_lem_240 Ω a) (c : MatrixLinearNs1568 (Fin g) M × MatrixLinearNs1568 (Fin g) M) (z : Fin g → ℂ) :
    matrixDef_900 0 M Ω z c.1 * matrixDef_900 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (matrixDef_900 0 M W (A *ᵥ z) (s.map c.1) * matrixDef_900 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  obtain ⟨a, rfl⟩ : ∃ a, convex_measure_exists_lem_240 Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', convex_measure_exists_lem_240 Ω a' = I • convex_measure_exists_lem_240 Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := polynomial_rings_eq_lem_6836 hs h h_step_hyp_61992 hW a c.1
  have e2 := polynomial_rings_eq_lem_6836 hs h h_step_hyp_61992 hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (IsMatrixMatrixEqPred16 T Ω W a) * ex (IsMatrixMatrixEqPred16 T Ω W a') = 1 := by
    rw [polynomial_rings_eq_of_matrix_lem_102 h_step_hyp_61992.1 hW.1 hA ha', ← matrix_linear_eq_lem_4958, add_neg_cancel, matrix_linear_ne_zero_lem_322]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * matrixDef_900 0 M W (A *ᵥ convex_measure_exists_lem_240 Ω a) (s.map c.1) *
    matrixDef_900 0 M W (I • (A *ᵥ convex_measure_exists_lem_240 Ω a)) (s.map c.2)) * k

end CoreArithmeticNs1810

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1266
