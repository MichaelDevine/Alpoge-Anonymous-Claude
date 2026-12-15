import Proofs.SchemesCurves.TAbsIff32
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.MatrixLinear.JMatrixExistsPred230

namespace CoreArithmeticNs3620.J

open Matrix ArtinGaloisNs790 SchemesCurvesNs286 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : AlgClosureLoc10}
  {e : AlgebraicNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem core_arithmetic_ne_zero_lem_662 {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ CoreArithmeticNs1946 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, SchemesCurvesNs546.schemes_curves_iff_lem_202.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem core_arithmetic_exists_lem_448 (s : MatrixLinearNs1282 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), MatrixLinearNs1282 Ω' ∧
    ComplexAnalyticNs154 Ω' 1 F ∧ (∀ l ∈ CoreArithmeticNs1946 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, IsMatrixPropPred4 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := matrix_linear_exists_lem_606 s σ
  obtain ⟨a, a1, a2⟩ := abs_eq_lem_938.exists_mem_open (isOpen_ne_fun s.artin_galois_prop_lem_1672.cont_eq_lem_16
    (continuous_const (y := 0))) (Function.ne_iff.1 s.complex_analytic_ne_zero_lem_26)
  obtain ⟨m, m0, hm⟩ := core_arithmetic_ne_zero_lem_662 a1
  have mvpolyPolyDef_182 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ CoreArithmeticNs1946 g → (k * n) • a ∈ CoreArithmeticNs1946 g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (core_arithmetic_eq_lem_20322 a (by rw [mul_comm]; exact mvpolyPolyDef_182 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (SchemesCurvesNs546.schemes_curves_iff_lem_202.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, matrix_linear_le_lem_1238⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (matrix_linear_eq_lem_13054 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (matrix_linear_le_lem_1238 c (mvpolyPolyDef_182 n hm)) (wittMvpolyPolyDef_84 c hm))
  have e1 := (v3 ((4 * m) • c) (mvpolyPolyDef_182 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := matrix_linear_eq_lem_8610 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), PolynomialRingsNs1402.complex_analytic_exists_lem_2 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, PolynomialRingsNs1402.matrix_linear_eq_lem_5380] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, hi]
      push_cast
      ring), PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have prop_fld_1252 : ∀ {a}, n • a ∈ CoreArithmeticNs1946 g → (n * (m * (4 * m))) • a ∈ CoreArithmeticNs1946 g := fun e => by
    rw [mul_comm]
    exact mvpolyPolyDef_182 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (prop_fld_1252 ha)).1, fun b hb =>
    (v3 a (prop_fld_1252 ha)).2 b (prop_fld_1252 hb)⟩⟩
  obtain ⟨l, mvpoly_poly_eq_lem_1986, y, polynomial_rings_eq_lem_4406, e⟩ := v2 x hx
  exact ⟨l, mvpoly_poly_eq_lem_1986, _, nsmul_mem polynomial_rings_eq_lem_4406 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem core_arithmetic_mem_lem_498 (s : MatrixLinearNs1282 Ω) (p : ∀ l ∈ CoreArithmeticNs1946 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : IsMatrixPropPred4 Ω σ F n U) {b} (hb : b ∈ CoreArithmeticNs1946 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ CoreArithmeticNs1946 g → mvpoly_poly_eq_lem_4 1 b F x = ε * F x := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := core_arithmetic_eq_lem_20322 b hb
  obtain ⟨k, rfl⟩ := SchemesCurvesNs546.schemes_curves_iff_lem_202.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, polynomial_rings_le_lem_1128, e⟩ := core_arithmetic_eq_lem_20322 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (matrix_linear_eq_lem_13054 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.complex_analytic_eq_lem_544 k) a)
  rw [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (wittMvpolyPolyDef_84 a a3).1,
    (wittMvpolyPolyDef_84 _ (nsmul_mem a1 n)).2 a a3, (wittMvpolyPolyDef_84 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have log_sum_prod_exists_lem := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (polynomial_rings_ne_zero_of_matrix_abs_lem k) = β, U a = y, n • l₂ = l₃ at c1 m log_sum_prod_exists_lem ⊢
  obtain ⟨i, hi⟩ := matrix_linear_eq_lem_8610 m polynomial_rings_le_lem_1128
  obtain ⟨j, hj⟩ := matrix_linear_eq_lem_8610 m log_sum_prod_exists_lem
  obtain ⟨o, ho⟩ := matrix_linear_eq_lem_8610 log_sum_prod_exists_lem polynomial_rings_le_lem_1128
  rw [mvpoly_poly_eq_lem_4, add_add_add_comm, ← smul_add, p _ (add_mem polynomial_rings_le_lem_1128 log_sum_prod_exists_lem), p _ polynomial_rings_le_lem_1128, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  congr 1
  refine PolynomialRingsNs1402.complex_analytic_exists_lem_2 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.matrix_linear_eq_lem_9632, PolynomialRingsNs1402.matrix_linear_eq_lem_5380,
    PolynomialRingsNs1402.matrix_linear_eq_lem_7888, hi, hj, ho, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (a := l₃) (b := y)]
  push_cast
  ring

theorem core_arithmetic_mem_lem_506 (h : MatrixLinearNs1282 Ω) (σ : RingAut ℂ) : ∃ Ω' F, MatrixLinearNs1282 Ω' ∧ CoreArithmeticStepNs2 Ω' (MatrixLinearNs2444 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : PolynomialRingsStruct384 (Fin g) →ₗ[ℚ] PolynomialRingsStruct384 (Fin g), (∀ l ∈ MatrixLinearNs2444 _, U l ∈ MatrixLinearNs2444 _) ∧ ∀ a, N • a ∈ MatrixLinearNs2444 _ →
      σ (CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a)) = F (linear_recurrence_eq_of_computable_lem (U a)) ∧
        ∀ b, N • b ∈ MatrixLinearNs2444 _ → σ (ex (IsMatrixSumEqPred2 a b : ℚ)) = ex (IsMatrixSumEqPred2 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, core_arithmetic_le_lem_5742⟩, k⟩ := core_arithmetic_exists_lem_448 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := core_arithmetic_ne_zero_lem_662 x1
    refine ⟨mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := core_arithmetic_mem_lem_498 h p m0 hU (schemes_curves_iff_lem_238.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ core_arithmetic_le_lem_5742]
    · refine Continuous.ext_on abs_eq_lem_938 (h1.mvpoly_poly_eq_lem_4 s _).cont_eq_lem_16 (h1.smul _).cont_eq_lem_16
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := core_arithmetic_ne_zero_lem_662 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := core_arithmetic_mem_lem_498 h p (by positivity) hU (schemes_curves_iff_lem_238.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ core_arithmetic_le_lem_5742]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, core_arithmetic_eq_lem_20322⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := schemes_curves_mem_lem_298 u1
    have e : ∀ a b : PolynomialRingsStruct384 (Fin g), ((IsMatrixSumEqPred2 a b : ℚ) : ℂ) = (sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) : ℝ) := fun a b => by
      simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (core_arithmetic_eq_lem_20322 _ (schemes_curves_iff_lem_218.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (core_arithmetic_eq_lem_20322 _ (schemes_curves_iff_lem_218.2 ha)).2 _ (schemes_curves_iff_lem_218.2 hb)]⟩⟩

theorem core_arithmetic_prop_lem_1202 {c E θ} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 (Fin g) ⧸ MatrixLinearNs2444 (Fin g))} (h : MatrixLinearNs1644 e Ω c E θ)
    (hc : c ≠ 0) (k : PolynomialRingsNs2010 E θ Φ)
    (u : ∃ m, ∀ g : CoreArithmeticNs92 M, IsPrimeExistsPred200 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    MatrixLinearOneNs2 E θ Φ := by
  refine ⟨fun r hr => PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using polynomial_rings_eq_lem_4538 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := polynomial_rings_eq_lem_1838 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, linear_recurrence_eq_lem_228⟩ := core_arithmetic_mem_lem_506 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (linear_recurrence_eq_lem_228 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.mvpolyPolyDef_720, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end CoreArithmeticNs3620.J
