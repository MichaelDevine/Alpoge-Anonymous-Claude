import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112
import Proofs.CoreArithmetic.KCoreArithmeticEqPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix SchemesCurvesGaloisNs4 CoreArithmeticNs1650.K

def coreArithmeticDef_2238 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def coreArithmeticDef_1894 (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def coreArithmeticDef_28 (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def IsCoreArithmeticEqPred2860 (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * coreArithmeticDef_2238 N g B i
  let u' := fun i => M / N * coreArithmeticDef_1894 N g B i
  let l := coreArithmeticDef_2238 (N * M) g L
  let l' := coreArithmeticDef_1894 (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (coreArithmeticDef_28 (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem core_arithmetic_eq_of_sum_lem_72 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem core_arithmetic_eq_lem_19640 (b : MatrixLinearNs1568 (Fin g) s) (i : Fin g) :
    coreArithmeticDef_2238 s g (artinGaloisDef_1424 b) i = b.1 i ∧ coreArithmeticDef_1894 s g (artinGaloisDef_1424 b) i = b.2 i :=
  ⟨congrArg (fun c : MatrixLinearNs1568 (Fin g) s => (c.1 i : ℕ)) ((primeDef_258 g s).symm_apply_apply b),
    congrArg (fun c : MatrixLinearNs1568 (Fin g) s => (c.2 i : ℕ)) ((primeDef_258 g s).symm_apply_apply b)⟩

theorem core_arithmetic_eq_lem_1670 {f f' : ℕ → ℕ} (b : MatrixLinearNs1568 (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    coreArithmeticDef_28 s g f f' = artinGaloisDef_1424 b := by
  simp [coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, artinGaloisDef_1424, finFunctionFinEquiv_apply, h]

theorem core_arithmetic_iff_of_matrix_lem [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) {W : ℕ → ℕ → ℂ}
    (coreArithmeticDef_2130 : ∀ r : MatrixLinearNs1568 (Fin g) M, matrixMatrixDef_44 M Ω r = W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g (artinGaloisDef_1424 r))
      (coreArithmeticDef_1894 M g (artinGaloisDef_1424 r))) 0) (l : MatrixLinearNs1568 (Fin g) (N * M)) (b : MatrixLinearNs1568 (Fin g) N) :
    IsCoreArithmeticEqPred2860 g N M (ex (1 / M ^ 2)) W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b) ↔
      core_arithmetic_nonempty_lem N Ω (core_arithmetic_eq_lem_118 M (up l)) b = W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : MatrixLinearNs1568 (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have mvpoly_poly_exists_lem_126 (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [mvpoly_poly_exists_lem_126, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : core_arithmetic_eq_lem_118 M (up l) + IsConvexMeasureExistsPred2 b = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := coreArithmeticDef_2130 r
  simp only [coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, core_arithmetic_eq_lem_19640] at col
  simp only [IsCoreArithmeticEqPred2860, coreArithmeticDef_28, core_arithmetic_eq_of_sum_lem_72, core_arithmetic_eq_lem_19640, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (matrix_linear_ne_zero_lem_362 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (matrix_linear_ne_zero_lem_362 _)), witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, e, complex_analytic_eq_lem_492 h, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← mul_assoc,
    ← artin_galois_eq_lem_10166, mul_right_comm, power, power, ← artin_galois_eq_lem_10166, matrixMatrixDef_44]
  congr 2
  simp only [sym, dotProduct, IsConvexMeasureExistsPred2, mvpoly_poly_exists_lem_126, core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem core_arithmetic_eq_lem_68 [NeZero M] {ζ : AlgebraicNumbers} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgebraicNumbers →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem computable_ne_zero_lem_2 : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicNumbers) (y : ℕ → AlgebraicNumbers),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g j) (coreArithmeticDef_1894 M g j)) 0) →
    (IsArtinGaloisExistsPred12 (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (artinGaloisDef_1424 l) (artinGaloisDef_1424 b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((CoreArithmeticNs1482 fun b => y (primeDef_258 g M b) ≠ 0) ∧
        ComplexAnalyticNs60 ζ (D (g + M)) (T (g + M)) fun b => y (primeDef_258 g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, IsCoreArithmeticEqPred2860 g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := core_arithmetic_ne_zero_of_computable_lem
  obtain ⟨A, hA, -, card_sum_le_lem_160⟩ := MatrixLinearNs718.sum_prod_eq_zero_of_computable_mono_lem_2
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ h_dvd_hyp_98 hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : MatrixLinearNs1568 (Fin g) M) : CoreArithmeticNs1748 Ω (PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 c)) = matrixMatrixDef_44 M Ω c :=
    congrArg _ (by ext <;> simp [IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072])
  have rule {e : AlgebraicNumbers →+* ℂ} {κ ζ} (inf_place_fld_8 : κ ≠ 0) (L B) :
      IsCoreArithmeticEqPred2860 g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ IsCoreArithmeticEqPred2860 g N M ζ W L B := by
    simp only [IsCoreArithmeticEqPred2860]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' inf_place_fld_8, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, inf_place_fld_8, w⟩ => ?_, fun ⟨ζ, p, ⟨core_arithmetic_ne_zero_lem_632, mvpoly_poly_exists_lem_76⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := core_arithmetic_eq_lem_7780 e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : MatrixLinearNs1568 (Fin g) M) : matrixMatrixDef_44 M Ω r = κ * e (W (coreArithmeticDef_28 (N * M) g (coreArithmeticDef_2238 M g (artinGaloisDef_1424 r))
        (coreArithmeticDef_1894 M g (artinGaloisDef_1424 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, show IsConvexMeasureExistsPred2 (0 : MatrixLinearNs1568 (Fin g) N) = 0 by ext <;> simp [IsConvexMeasureExistsPred2], ← core_arithmetic_eq_lem_1670 (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (core_arithmetic_eq_lem_19640 r),
        ← core_arithmetic_eq_lem_1670 (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (CoreArithmeticNs1748 Ω) (witt_eq_of_prime_lem_20 r)).trans (.trans (b := CoreArithmeticNs1748 Ω (core_arithmetic_eq_lem_118 M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, coreArithmeticDef_28, ex] using this
    have v (r : MatrixLinearNs1568 (Fin g) M) : CoreArithmeticNs1748 Ω (PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 r)) = κ * e (y (primeDef_258 g M r)) := by
      rw [val, hy _ (primeDef_258 g M r).2]
      exact col r
    refine ⟨_, core_arithmetic_eq_lem_68.2 ⟨e, z⟩, ⟨fun b => (MatrixLinearNs718.polynomial_rings_ne_zero_of_matrix_lem_4 (h_dvd_hyp_98.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := card_sum_le_lem_160 g M l (.trans (by decide) (h_dvd_hyp_98.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, CoreArithmeticNs1650.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [MatrixLinearNs718.matrixDef_726, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => inf_place_fld_8))
    · obtain ⟨l, hl⟩ := (primeDef_258 g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (primeDef_258 g N).surjective ⟨B, hB⟩
      obtain rfl : artinGaloisDef_1424 l = L := congrArg Fin.val hl
      obtain rfl : artinGaloisDef_1424 b = B := congrArg Fin.val hb
      exact (rule inf_place_fld_8 _ _).1 (z ▸ (core_arithmetic_iff_of_matrix_lem hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := core_arithmetic_eq_lem_68.1 p
  obtain ⟨κ, Ω, inf_place_fld_8, h, v⟩ := null g M AlgebraicNumbers e ζ z (h_dvd_hyp_98.trans hM) M₀ _ core_arithmetic_ne_zero_lem_632 fun l le x hx => mvpoly_poly_exists_lem_76 l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, inf_place_fld_8, fun l b => (core_arithmetic_iff_of_matrix_lem (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (primeDef_258 g M r).2)))) l b).1 (z ▸ (rule inf_place_fld_8 _ _).2 (w _ (primeDef_258 g _ l).2 _ (primeDef_258 g _ b).2))⟩

end CoreArithmeticNs2522
