import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRings94
import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.CoreArithmetic.CoreArithmeticNs1678CoreArithmeticNe
import Proofs.CoreArithmetic.KConvexMeasureNs1594

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : PolynomialRingsStruct384 n → k} {a a' b b' : PolynomialRingsStruct384 n}

theorem core_arithmetic_prop_of_matrix_lem_116 {e : AlgebraicNumbers →+* ℂ} {Ω c} {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} (h : MatrixLinearNs1644 e Ω c E θ) : CombinatoricsGraphNs470 E θ :=
  ⟨PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) (CoreArithmeticNs1678.core_arithmetic_ne_zero_lem_758 h) (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using polynomial_rings_eq_lem_4538 h.sg (r := 2) two_ne_zero), CoreArithmeticNs1678.sum_prod_prop_of_card_lem_2 h⟩

theorem CombinatoricsGraphNs470.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : PolynomialRingsStruct384 n → R} {c : k} (c₀ : c ≠ 0)
    (h : CombinatoricsGraphNs470 (fun t => f (E t)) fun a => c * f (θ a)) : CombinatoricsGraphNs470 (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨PolynomialRingsNs1700.matrix_linear_prop_of_mvpoly_poly_lem i φ c₀ h.matrixDef_210, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : MatrixLinearNs1568 n 2, E (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j)) * ∏ i, θ (a i + polynomialRingsDef_1072 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.norm_sum_exists_of_card_lem a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem combinatorics_graph_exists_lem_470 (h : PolynomialRingsNs1700 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_312 h _ t).1, ← PolynomialRingsNs458.polynomial_rings_eq_lem_2226 h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem combinatorics_graph_eq_lem_3646 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem combinatorics_graph_exists_lem_330 (h : PolynomialRingsNs1700 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ MatrixLinearNs2444 n) :
    ∃ (c : MatrixLinearNs1568 n m) (t : ℚ), θ a = E t * θ (polynomialRingsDef_1072 c) := by
  obtain ⟨c, e⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (polynomialRingsDef_1072 c) a).symm).trans (h.convex_measure_exists_lem_240 _ _ e)⟩

theorem card_sum_exists_lem_12 (h : CombinatoricsGraphNs470 E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : MatrixLinearNs1568 n m → MatrixLinearNs1568 n 2 → MatrixLinearNs1568 n m) (w : MatrixLinearNs1568 n m → MatrixLinearNs1568 n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (polynomialRingsDef_1072 t) ^ 4 = ∑ b, E (w t b) * (θ (polynomialRingsDef_1072 (s t b)) * θ (polynomialRingsDef_1072 b) ^ 3) := by
  choose s w e using fun (x : MatrixLinearNs1568 n m) (b : MatrixLinearNs1568 n 2) =>
    combinatorics_graph_exists_lem_330 h.matrixDef_210 z (a := 2 • polynomialRingsDef_1072 x + polynomialRingsDef_1072 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 z x) 2) (PolynomialRingsNs2200.up d (PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 two_ne_zero b)))
  refine ⟨s, fun t b => IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (2 • polynomialRingsDef_1072 t) + w t b, fun t => ?_⟩
  have := h.norm_sum_exists_of_card_lem ![2 • polynomialRingsDef_1072 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • polynomialRingsDef_1072 t, 0, 0, 0] : Fin 4 → PolynomialRingsStruct384 n) j = 2 • polynomialRingsDef_1072 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • polynomialRingsDef_1072 t = polynomialRingsDef_1072 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.matrixDef_210.even,
    show 2 • polynomialRingsDef_1072 t - polynomialRingsDef_1072 t = polynomialRingsDef_1072 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.matrixDef_210.add]
  ring

theorem combinatorics_graph_exists_of_sum_lem_8 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem card_exists_of_sum_lem_2 {K T : Type} [Field K] [Fintype T] {X : T → K} {a : MatrixLinearNs1568 n 2 → K}
    {s : T → MatrixLinearNs1568 n 2 → T} {w : T → MatrixLinearNs1568 n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨combinatorics_graph_exists_of_sum_lem_8 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using combinatorics_graph_exists_of_sum_lem_8 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem combinatorics_graph_ne_zero_lem_508 (a : PolynomialRingsStruct384 n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ MatrixLinearNs2444 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have MatrixLinearNs996 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ MatrixLinearNs2444 n := PolynomialRingsNs458.polynomial_rings_iff_lem_140.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 MatrixLinearNs996, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem CombinatoricsGraphNs470.le (h : CombinatoricsGraphNs470 E θ) (v : AbsoluteValue k ℝ) (a : PolynomialRingsStruct384 n) :
    (∃ b : MatrixLinearNs1568 n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (polynomialRingsDef_1072 b))) ∧
      (IsNonarchimedean v → ∃ b : MatrixLinearNs1568 n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (polynomialRingsDef_1072 b))) := by
  obtain ⟨N, z, l⟩ := combinatorics_graph_ne_zero_lem_508 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := card_sum_exists_lem_12 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := combinatorics_graph_exists_lem_330 h.matrixDef_210 z' (PolynomialRingsNs2200.up (dvd_mul_left N 2) l)
  have := card_exists_of_sum_lem_2 (X := fun t => θ (polynomialRingsDef_1072 t)) (a := fun b => θ (polynomialRingsDef_1072 b)) e v
    (fun t b => combinatorics_graph_eq_lem_3646 v (combinatorics_graph_exists_lem_470 h.matrixDef_210 _)) c
  rwa [u, mul_left_comm, map_mul, combinatorics_graph_eq_lem_3646 v (combinatorics_graph_exists_lem_470 h.matrixDef_210 _), one_mul]

theorem sum_exists_lem_72 (h : CombinatoricsGraphNs470 E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → PolynomialRingsStruct384 n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ MatrixLinearNs2444 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.norm_sum_exists_of_card_lem fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨polynomialRingsDef_1072 b, PolynomialRingsNs458.polynomial_rings_ne_zero_lem_242 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem CombinatoricsGraphNs470.coreArithmeticDef_62 (h : CombinatoricsGraphNs470 E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : CoreArithmeticNs1482 fun b : MatrixLinearNs1568 n r => θ (polynomialRingsDef_1072 b) ≠ 0) : IsMultiplicativeSpectrumPoint θ := by
  let P : PolynomialRingsStruct384 n → Prop := fun a => ∃ b, 2 • b ∈ MatrixLinearNs2444 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have artin_galois_le_lem_2234 : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, core_arithmetic_le_lem_5742⟩ ⟨y, core_arithmetic_le_lem_1694, y2⟩
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := sum_exists_lem_72 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742, y2, (h.matrixDef_210.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem core_arithmetic_le_lem_1694 x1) mvpoly_poly_eq_lem_1986
    · convert polynomial_rings_eq_lem_4406 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ MatrixLinearNs2444 n → ∃ b, 4 • b ∈ MatrixLinearNs2444 n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 z (PolynomialRingsNs2200.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨polynomialRingsDef_1072 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ artin_galois_le_lem_2234 (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ MatrixLinearNs2444 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have matrix_linear_le_lem_512 : ∀ {b}, 4 • b ∈ MatrixLinearNs2444 n → P b := fun {b} l => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert artin_galois_le_lem_2234 (artin_galois_le_lem_2234 (p0 core_arithmetic_le_lem_5742) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 core_arithmetic_le_lem_5742) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, core_arithmetic_le_lem_5742⟩
    have := sum_exists_lem_72 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [core_arithmetic_le_lem_5742, f2, (h.matrixDef_210.even _).trans_ne f2, f2]) 0
    convert artin_galois_le_lem_2234 (matrix_linear_le_lem_512 (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end CoreArithmeticNs1650.K

end
