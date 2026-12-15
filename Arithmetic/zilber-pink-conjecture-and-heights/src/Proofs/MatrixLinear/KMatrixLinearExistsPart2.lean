import Proofs.ArtinGalois.KIdealMem216
import Proofs.TensorLiouville.MatrixLinearNs796LinePolynomialRings562
import Proofs.MatrixLinear.OptimalSubvarietiesMatrixLinearNs2262
import Proofs.ArtinGalois.CoreArithmeticNs3844MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.K
open MvPolynomial Finset MatrixLinearNs2372 MatrixLinearNs2372.CurveReduction OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796 Matrix
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
open OptimalSubvarieties.MatrixLinearNs1842 (MatrixLinearSizeNs)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106)
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

variable {g r M : ℕ}

theorem matrix_linear_exists_lem_1326 (h2 : 2 ∣ M) (h : 0 < M) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (z : Fin g → ℂ) : ∃ c, MatrixLinearSizeNs M τ c z ≠ 0 := by
  obtain ⟨q, rfl⟩ := h2
  obtain ⟨m, hm⟩ := OptimalSubvarieties.CoreArithmeticNs3844.core_arithmetic_exists_lem_952 hτ ((((2 * q : ℕ) : ℂ))⁻¹ • CoreArithmeticNs4000.submoduleDef_248 0) z
  rw [← OptimalSubvarieties.CoreArithmeticNs3844.det_eq_lem_278 (by omega)] at hm
  obtain ⟨p, k, -, e⟩ := OptimalSubvarieties.CoreArithmeticNs3844.zmodZmodDef h (0 + (q : ℤ) • m)
  rw [OptimalSubvarieties.CoreArithmeticNs3844.polynomial_rings_eq_lem_206]
  exact ⟨p, right_ne_zero_of_mul ((e τ z).symm.trans_ne hm)⟩

theorem mvpoly_poly_prop_lem_360 (h4 : 4 ∣ M) (h : 0 < M) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (h0 : ∀ c, OptimalSubvarieties.co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c)
    {N d : ℕ} (MatrixLinearNs996 : 0 < N) (hz : MatrixLinearNs1842.hasDerivDef_8 M ^ N = 1) (hd : N + 4 + 2 ^ (g + g) ≤ d) {s : ℂ} (s0 : s ≠ 0)
    {S : Option (tensorLiouvilleDef_74 g r M) → ℂ} (S0 : S none = MatrixLinearNs1842.hasDerivDef_8 M) (S1 : ∀ k, S (some k) = s * OptimalSubvarieties.co M T k) (p : complexAnalyticDef_106 r)
    (e : p.1.1 ≠ p.1.2) : (∃ c, S (some (some p, c)) ≠ 0) ∧ ∃ t ≠ 0, ∀ c,
      ∃ A Q : MvPolynomial (Option (Fin 3 × MatrixLinearNs1568 g M)) ℤ, MatrixLinearNs1270 A d (2 ^ d) ∧ MatrixLinearNs1270 Q d (2 ^ d) ∧ aeval (S ∘ det_eq_lem_342 p) A ≠ 0 ∧
        t * (S (some (some p, c)) * aeval (S ∘ det_eq_lem_342 p) A) = aeval (S ∘ det_eq_lem_342 p) Q := by
  have h2 : 2 ∣ M := .trans ⟨2, rfl⟩ h4
  have d0 := le_of_add_le_left hd
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  have v0 : ∀ c, S (det_eq_lem_342 p (some (0, c))) = s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := fun c => (S1 _).trans (congrArg _ (h0 c))
  have v : ∀ o c, S (some (o, c)) = s * (MatrixLinearSizeNs M (tau_2 T) c (coeff_exists_lem_24 T o) * ex (core_arithmetic_eq_lem_166 T o)) := fun o c => by rw [S1, complex_analytic_eq_lem_226 hT.1]
  have v1 : ∀ c, S (det_eq_lem_342 p (some (1, c))) = _ := v (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have v2 : ∀ c, S (det_eq_lem_342 p (some (2, c))) = _ := v (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have v3 := v (some p)
  have matrix_linear_le_lem_1238 : S (det_eq_lem_342 p none) = MatrixLinearNs1842.hasDerivDef_8 M := S0
  rw [show coeff_exists_lem_24 T (some p) = coeff_exists_lem_24 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) + coeff_exists_lem_24 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) by
    rw [coeff_exists_lem_24, coeff_exists_lem_24, coeff_exists_lem_24, ← mulVec_add]
    refine congrArg _ (_root_.funext fun j => ?_)
    by_cases a : j = p.1.1
    · simp [polynomialRingsDef_562, OptimalSubvarieties.suppCoeffDef, a, e]
    · simp [polynomialRingsDef_562, OptimalSubvarieties.suppCoeffDef, a]] at v3
  have x := fun o => CoreArithmeticNs4000.torus_fourier_ne_zero_lem_4 (core_arithmetic_eq_lem_166 T o)
  have x1 := x (some ⟨(p.1.1, p.1.1), le_rfl⟩)
  have core_arithmetic_le_lem_5742 := x (some ⟨(p.1.2, p.1.2), le_rfl⟩)
  have core_arithmetic_le_lem_5916 := x (some p)
  clear x v
  generalize ex (core_arithmetic_eq_lem_166 T (some p)) = core_arithmetic_le_lem_1308, ex (core_arithmetic_eq_lem_166 T (some ⟨(p.1.1, p.1.1), le_rfl⟩)) = l1,
    ex (core_arithmetic_eq_lem_166 T (some ⟨(p.1.2, p.1.2), le_rfl⟩)) = sqrtNormIntegralDef, coeff_exists_lem_24 T (some ⟨(p.1.1, p.1.1), le_rfl⟩) = z,
    coeff_exists_lem_24 T (some ⟨(p.1.2, p.1.2), le_rfl⟩) = w at *
  obtain ⟨b, hb⟩ := matrix_linear_exists_lem_1326 h2 h hτ (z - w)
  obtain ⟨q, hq, -⟩ := OptimalSubvarieties.CoreArithmeticNs3844.IsSubmoduleIffPred h4 h hτ 0
  refine ⟨(matrix_linear_exists_lem_1326 h2 h hτ (z + w)).imp fun c a => (v3 c).trans_ne (mul_ne_zero s0 (mul_ne_zero a core_arithmetic_le_lem_5916)),
    2 ^ g * MatrixLinearSizeNs M (tau_2 T) b (z - w) * (s * l1 ^ 2 * sqrtNormIntegralDef ^ 2 / core_arithmetic_le_lem_1308), mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hb)
      (div_ne_zero (mul_ne_zero (mul_ne_zero s0 (pow_ne_zero _ x1)) (pow_ne_zero _ core_arithmetic_le_lem_5742)) core_arithmetic_le_lem_5916), fun c => ?_⟩
  obtain ⟨u, hu, u1⟩ := OptimalSubvarieties.CoreArithmeticNs3844.IsSubmoduleIffPred h4 h hτ (OptimalSubvarieties.CoreArithmeticNs3844.linearRecurrenceDef_38 c + OptimalSubvarieties.CoreArithmeticNs3844.linearRecurrenceDef_38 b + OptimalSubvarieties.CoreArithmeticNs3844.linearRecurrenceDef_38 q)
  obtain ⟨n, y, hy⟩ := OptimalSubvarieties.CoreArithmeticNs3844.core_arithmetic_eq_lem_1810 g M h4 h c b q u fun i => by
    have := u1 i
    simp only [Pi.add_apply, OptimalSubvarieties.CoreArithmeticNs3844.linearRecurrenceDef_38] at this
    omega
  refine ⟨X (some (0, q)) * X (some (0, u)), ∑ η, X none ^ (n η % N) * (X (some (1, y η 0)) * X (some (1, y η 1)) *
    X (some (2, y η 2)) * X (some (2, y η 3))), ((MatrixLinearNs1270.X _).mul (MatrixLinearNs1270.X _)).mono (by omega) (by
      rw [mul_one]; exact one_le_pow₀ one_le_two), (MatrixLinearNs1270.core_arithmetic_prop_lem_8 univ (D := d) (B := 1) fun η _ => (((MatrixLinearNs1270.X _).pow _).mul
      ((((MatrixLinearNs1270.X _).mul (MatrixLinearNs1270.X _)).mul (MatrixLinearNs1270.X _)).mul (MatrixLinearNs1270.X _))).mono (by have := Nat.mod_lt (n η) MatrixLinearNs996; omega) (by simp)).mono
      le_rfl ?_, ?_, ?_⟩
  · rw [mul_one]
    have : (univ : Finset (artinGaloisDef_1040 g → Fin 2)).card ≤ 2 ^ d :=
      le_trans (le_of_eq (by simp)) ((le_of_add_le_right hd).trans Nat.lt_two_pow_self.le)
    exact_mod_cast this
  · simp only [map_mul, aeval_X, Function.comp_apply, v0]
    exact mul_ne_zero (mul_ne_zero s0 hq) (mul_ne_zero s0 hu)
  · simp only [map_sum, map_mul, map_pow, aeval_X, Function.comp_apply, v0, v1, v2, v3, matrix_linear_le_lem_1238, ← pow_eq_pow_mod _ hz]
    have := congrArg (s ^ 4 * l1 ^ 2 * sqrtNormIntegralDef ^ 2 * ·) (hy _ hτ z w)
    simp only [mul_sum] at this
    refine Eq.trans (by field_simp) (this.trans (sum_congr rfl fun η _ => by ring))

theorem card_eq_lem_528 (n : ℕ) : 2 * Fintype.card (complexAnalyticDef_106 n) = n * (n + 1) := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Nat.choose_two_right, Fintype.card_fin,
    Nat.add_sub_cancel, mul_comm (n + 1), Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd]

def IsMatrixLinearExistsPred136 : Prop := ∀ g M b, CoreArithmeticNs1418.CoreArithmeticNs3170 g M b → ∀ c₀ : MatrixLinearNs1568 g M, ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 → ∃ p ∈ absDef_314 g,
  matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M p c₀ ≠ 0 ∧ ∃ j : complexAnalyticDef_106 g → MatrixLinearNs1568 g M, AlgebraicIndependent ℚ (artin_galois_eq_lem_56 M c₀ p ∘ j)

theorem polynomial_rings_exists_of_mvpoly_poly_lem {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (r : ℕ) : ∃ T ∈ absDef_574 g r, tau_2 T = τ := by
  have e : tau_2 ((fromBlocks τ 0 0 0).submatrix finSumFinEquiv.symm finSumFinEquiv.symm : ArtinGaloisNs1088 (g + r)) = τ := by
    ext i j; simp [tau_2]
  exact ⟨_, ⟨(IsSymm.fromBlocks h.1 transpose_zero isSymm_zero).submatrix _, (congrArg (· ∈ absDef_314 g) e).mpr h⟩, e⟩

theorem core_arithmetic_eq_lem_14142 (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (cut : CoreArithmeticNs1418.Q.MvpolyPolyCardStruct40) (gp : IsMatrixLinearExistsPred136) (dq : ComplexAnalyticNs108.PolynomialRingsStruct336) (artin_galois_le_lem_818 : OptimalSubvarieties.IsMatrixLinearIffPred6) (cl : OptimalSubvarieties.CoreArithmeticNs2082) (rk : OptimalSubvarieties.IsFinrankSubmoduleAbsLePred)
    (gc : OptimalSubvarieties.IsComplexAnalyticExistsPred40) (mvpoly_poly_eq_lem_1986 : OptimalSubvarieties.WittSubspaceNs1172) : IsMvpolyPolyExistsPred112 := by
  intro g M lv r R scheme_eq_lem_284 c₀
  classical
  have G := artinGaloisDef_1108 g M lv
  have MatrixLinearNs1222 := G.pure.1.1
  by_cases h0 : ∃ T ∈ absDef_574 g r, OptimalSubvarieties.co M T c₀ ≠ 0
  swap
  · exact ⟨{1}, fun _ h => ⟨mem_singleton.1 h ▸ MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _) (one_le_pow₀ one_le_two),
      fun T a b => absurd ⟨T, a, b⟩ h0⟩, fun x h => absurd (h 1 (mem_singleton_self _)) (by simp)⟩
  obtain ⟨T₀, t1, t2⟩ := h0
  obtain ⟨𝔭, -, hp⟩ := (artin_galois_le_lem_818 g r).2.1
  obtain ⟨-, ⟨T, hT, c1, c2⟩, -, matrix_linear_eq_lem_12938⟩ := cl g r M _ _ G.good 𝔭 T₀ (hp T₀ t1).1
  rw [(hp T₀ t1).2.1] at hT c2 matrix_linear_eq_lem_12938
  rw [(hp T₀ t1).2.2] at c1
  have M0 := MatrixLinearNs1222.nat_deg_exists_lem_2
  have h4 : 4 ∣ M := MatrixLinearNs1222.polynomial_rings_prop_lem_952.2.1
  have MatrixLinearNs996 : 0 < 8 * M ^ 2 := by positivity
  have hz : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2) = 1 := by
    rw [MatrixLinearNs1842.hasDerivDef_8, show (8 * M ^ 2 : ℂ) = (8 * M ^ 2 : ℕ) by simp, ex, ← Complex.exp_nat_mul, mul_left_comm,
      mul_one_div_cancel (Nat.cast_ne_zero.2 MatrixLinearNs996.ne'), mul_one, Complex.exp_two_pi_mul_I]
  have nu : ∀ T ∈ absDef_574 g r, ∀ c, OptimalSubvarieties.co M T (none, c) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T) c := fun T a c =>
    (((mvpoly_poly_eq_lem_1986 g r).1 T a).2.2.2 M (none, c)).2
  obtain ⟨s, s0, hs⟩ := mvpoly_poly_eq_zero_lem_94 c2 (mem_algebraicClosure_iff.2 (.of_pow MatrixLinearNs996 (hz ▸ isAlgebraic_one)) : MatrixLinearNs1842.hasDerivDef_8 M ∈ F.AlgebraicNumbers)
  have ind : ∀ {σ : Type} [Fintype σ] (k : tensorLiouvilleDef_74 g r M) (j : σ → tensorLiouvilleDef_74 g r M), ∀ T' ∈ absDef_574 g r, OptimalSubvarieties.co M T' k ≠ 0 →
      (AlgebraicIndependent ℚ fun i => OptimalSubvarieties.co M T' (j i) / OptimalSubvarieties.co M T' k) →
        AlgebraicIndependent ℚ fun o : Option σ => s * OptimalSubvarieties.co M T (o.elim k j) := fun {σ} _ k j T' a b c => by
    obtain ⟨t, ht⟩ := artin_galois_eq_lem_2952 c
    refine artin_galois_prop_of_mvpoly_poly_lem_122 (fun f v => ?_) ht
    have := hs (rename (fun o : Option σ => some (o.elim k j)) f) (by rw [aeval_rename]; exact v) T' a (t / OptimalSubvarieties.co M T' k)
    rw [aeval_rename] at this
    exact (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp [b, div_mul_eq_mul_div, mul_div_assoc])).trans this
  obtain ⟨q, witt_subspace_eq_lem_336, -⟩ := OptimalSubvarieties.CoreArithmeticNs3844.IsSubmoduleIffPred h4 M0 hT.2 0
  have core_arithmetic_exists_lem_182 := (nu T hT q).trans_ne witt_subspace_eq_lem_336
  have matrix_linear_ne_zero_lem_334 : OptimalSubvarieties.co M T ≠ 0 := fun e => core_arithmetic_exists_lem_182 (congrFun e _)
  obtain ⟨j, hj⟩ := ((rk _ _ F.AlgebraicNumbers _ _ matrix_linear_ne_zero_lem_334 matrix_linear_ne_zero_lem_334).1 _ core_arithmetic_exists_lem_182 _).1 c1.ge
  have core_arithmetic_le_lem_4728 := ArtinGaloisNs2896.MatrixLinearNs1980.card_le_lem_658 (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) fun k => s * OptimalSubvarieties.co M T k)
    (fun o : Option _ => some (o.elim (none, q) j)) (ind _ j T hT core_arithmetic_exists_lem_182 (hj.restrictScalars (algebraMap ℚ F.AlgebraicNumbers).injective))
  obtain ⟨τ, p1, p2, f, hf⟩ := gp g M _ MatrixLinearNs1222 q _ hT.2 witt_subspace_eq_lem_336
  obtain ⟨T', core_arithmetic_ne_zero_lem_70, rfl⟩ := polynomial_rings_exists_of_mvpoly_poly_lem p1 r
  have core_arithmetic_le_lem_2850 := ind (none, q) (fun i => (none, f i)) T' core_arithmetic_ne_zero_lem_70 ((nu T' core_arithmetic_ne_zero_lem_70 q).trans_ne p2) (by simp only [nu T' core_arithmetic_ne_zero_lem_70]; exact hf)
  have hR := MatrixLinearNs1222.matrix_linear_mem_of_mvpoly_poly_lem_134.mono scheme_eq_lem_284.1
  have l := fun j n (h : n ≤ 65536) => Le.core_arithmetic_eq_lem_126 (j := j) (R := R) h
  have a := fun j n (h : n ≤ R) => Le.coreArithmeticDef_56 (j := j) h
  have g1 : g ≤ R := le_of_add_le_left scheme_eq_lem_284.2
  have r1 : r ≤ R := le_of_add_le_right scheme_eq_lem_284.2
  have n0 : Le 5 R (8 * M ^ 2 + 4 + 2 ^ (g + g)) := (((l 2 8 (by norm_num)).mul ((a 0 M (MatrixLinearNs1222.le.1.trans scheme_eq_lem_284.1)).pow
    (l 0 2 (by norm_num)))).add (l 3 4 (by norm_num))).add ((l 1 2 (by norm_num)).pow ((a 0 g g1).add (a 0 g g1))).mono
  have n1 := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (((l 5 1 (by norm_num)).add n0).add n0.mono).mono
  have polynomial_rings_not_lem_24 := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (((((a 0 r r1).mul (a 0 r r1)).add (l 1 1 (by norm_num))).mul
    (a 2 _ (MatrixLinearNs1222.le.2.trans scheme_eq_lem_284.1))).add (l 3 1 (by norm_num))).mono
  have convexMeasureDef_106 : E 5 (E 2 (E 1 R)) ≤ E 9 R := by rw [CoreArithmeticNs1418.abs_le_lem_1444, CoreArithmeticNs1418.abs_le_lem_1444]; exact CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R
  have polynomial_rings_le_lem_1608 := scheme_eq_lem_284.1.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)
  have polynomial_rings_le_lem_1756 : 65536 ≤ E 9 R := hR.E 9
  have abelianHeightsDef_526 := MatrixLinearNs1222.witt_subspace_eq_lem_578
  have r2 := G.rel
  obtain ⟨𝓔, e1, e2⟩ := mvpoly_poly_eq_zero_lem_14 cut (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) fun k => s * OptimalSubvarieties.co M T k) (hR.E 1) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_option]
    refine le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp)))
      (le_of_eq (by simp [two_mul])))) polynomial_rings_not_lem_24) fun L _ _ _ y hy => (artin_galois_prop_of_mvpoly_poly_lem_374 (g := g) (f := fun o : Option (complexAnalyticDef_106 g) => o.elim q f)
      (by convert core_arithmetic_le_lem_2850 using 2 with o; cases o <;> rfl) MatrixLinearNs996 (by generalize 2 ^ (g + g) = t at n1; omega) hz
      (fun c => (abelianHeightsDef_526 fun o => o.elim c fun o => o.elim q f).imp fun P v => ⟨v.1, polynomial_rings_eq_lem_2022 v.2.1 polynomial_rings_le_lem_1608, by
        simp only [Option.elim_some, nu T hT]; exact v.2.2 _ hT.2 s⟩)
      (fun o c => (r2 (fun o => o.elim q f) c).imp fun P v => ⟨v.1, polynomial_rings_eq_lem_2022 v.2.1 polynomial_rings_le_lem_1608, by
        have := v.2.2 _ hT.2 (coeff_exists_lem_24 T o) s (s * ex (core_arithmetic_eq_lem_166 T o))
        refine Eq.trans (congrArg (aeval · P) (_root_.funext ?_)) this
        rintro (i | i)
        · exact congrArg (s * ·) (nu T hT _)
        · exact (congrArg (s * ·) (complex_analytic_eq_lem_226 hT.1 o (c i))).trans ((mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _))⟩)
      n1 (mvpoly_poly_prop_lem_360 h4 M0 hT (nu T hT) MatrixLinearNs996 hz le_rfl s0 rfl fun _ => rfl) hy).trans (le_trans (by
        have d1 := card_eq_lem_528 g
        have d2 := card_eq_lem_528 r
        have d3 : (g + r) * (g + r + 1) = g * (g + 1) + r * (r + 1) + 2 * (r * g) := by ring
        rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
        omega) core_arithmetic_le_lem_4728)
  generalize E 5 (E 2 (E 1 R)) = R', E 9 R = R'' at *
  refine ⟨insert (X (some c₀) - 1) 𝓔, forall_mem_insert _ _ _ |>.2 ⟨⟨((MatrixLinearNs1270.X _).core_arithmetic_prop_lem_12 (MatrixLinearNs1270.mvpoly_poly_eq_lem.mono (Nat.zero_le _)
    le_rfl)).mono (by omega) (by rw [one_add_one_eq_two]; exact le_self_pow₀ one_le_two (by omega)),
    fun T₁ _ v => by simp [F.linear_recurrence_le_lem, v]⟩, fun P v => ⟨polynomial_rings_eq_lem_2022 (e1 P v).1 convexMeasureDef_106, fun T₁ w _ => Eq.trans (congrArg
      (fun x => aeval (fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) x) P) (_root_.funext fun k => div_eq_inv_mul _ _))
      (hs P (e1 P v).2 T₁ w _)⟩⟩, fun x hx off => ?_⟩
  have one : x c₀ = 1 := sub_eq_zero.1 (by simpa using hx _ (mem_insert_self _ _))
  obtain ⟨T₁, w, t, -, rfl⟩ := matrix_linear_eq_lem_12938 x off fun k P h z => by
    refine (Submodule.span_le (p := (RingHom.ker (eval x)).restrictScalars ℂ)).2 ?_
      (dq _ _ (absDef_574 g r) (OptimalSubvarieties.co M) (Subfield.closure {MatrixLinearNs1842.hasDerivDef_8 M}) (Cardinal.mk_le_aleph0_iff.1
        ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))) (fun σ u p v =>
          (gc g r M M0 MatrixLinearNs1222.galois_mem_lem_4 σ (by
            rw [MatrixLinearNs2372.CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) (u _ (Subfield.subset_closure rfl))) p v).imp
            fun _ w => w.elim fun _ w => w.2) k P h z)
    rintro Q ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩
    obtain ⟨b, matrix_linear_eq_lem_4104, P, hP⟩ := finrank_exists_of_card_abs_lem core_arithmetic_eq_lem_20322
    refine (mul_eq_zero.1 ((hP x).symm.trans (e2 _ (fun f v => hx f (mem_insert_of_mem v)) P ?_))).resolve_left matrix_linear_eq_lem_4104
    rw [hP]
    exact mul_eq_zero_of_right _ ((MatrixLinearNs2372.CoreArithmeticNs3844.matrix_linear_eq_lem_136 u1 s _).trans (mul_eq_zero_of_right _ (wittMvpolyPolyDef_84 T hT)))
  have v : OptimalSubvarieties.co M T₁ c₀ ≠ 0 := right_ne_zero_of_mul_eq_one one
  exact ⟨T₁, w, v, _root_.funext fun k => (div_eq_inv_mul _ _).trans
    (congrArg (· * _) (eq_inv_of_mul_eq_one_left one).symm)⟩

end ArtinGaloisNs298.K
