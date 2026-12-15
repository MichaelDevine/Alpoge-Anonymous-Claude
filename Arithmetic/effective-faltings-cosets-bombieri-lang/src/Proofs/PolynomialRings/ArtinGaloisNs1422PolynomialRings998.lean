import Mathlib.NumberTheory.Height.MvPolynomial
import Proofs.PolynomialRings.PolynomialRingsNs24IdealPrimeStruct4
import Proofs.CombinatoricsGraph.ArtinGaloisNs1422PolynomialRingsNs1338
import Proofs.CombinatoricsGraph.TorusFourierNs22SumProdMatrix

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : WittSubspaceStruct296 n → k} {a a' b b' : WittSubspaceStruct296 n}

theorem polynomial_rings_prop_lem_998 {e : artinGaloisDef_782 →+* ℂ} {Ω c} {E : ℚ →
    artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782} (h : MatrixStruct30 e Ω c E θ) :
    PolynomialRingsNs1338 E θ :=
  ⟨ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem e.injective (RingHom.id _) (combinatorics_graph_ne_zero_lem_76 h) (by
    simpa only [h.ex, ← h.mvpolyPolyDef_720] using schemes_curves_eq_lem_1198 h.sg (r := 2) two_ne_zero),
      sum_prod_prop_of_card_lem h⟩

theorem PolynomialRingsNs1338.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k}
    (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : WittSubspaceStruct296 n → R} {c : k} (c₀ : c ≠ 0)
    (h : PolynomialRingsNs1338 (fun t => f (E t)) fun a => c * f (θ a)) :
      PolynomialRingsNs1338 (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨ArtinGaloisNs1016.matrix_linear_prop_of_mvpoly_poly_lem i φ c₀ h.matrixDef_210, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : CoreArithmeticStruct10 n 2, E (wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j)) * ∏ i,
        θ (a i + wittSubspaceDef_624 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.norm_sum_exists_of_card_lem a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem polynomial_rings_ne_zero_lem_382 (h : ArtinGaloisNs1016 2 E θ) (t : ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (complex_analytic_ne_zero_lem_28 h _ t).1, ← matrix_linear_eq_lem_7392 h t.num,
    ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem polynomial_rings_eq_lem_4556 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K}
    (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem polynomial_rings_exists_lem_324 (h : ArtinGaloisNs1016 2 E θ) {m : ℕ} (z : m ≠ 0)
    (l : m • a ∈ submoduleMatrixPrimeDef n) :
    ∃ (c : CoreArithmeticStruct10 n m) (t : ℚ), θ a = E t * θ (wittSubspaceDef_624 c) := by
  obtain ⟨c, e⟩ := complex_analytic_mem_lem_92 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (wittSubspaceDef_624 c) a).symm).trans (h.convex_measure_exists_lem_240 _ _ e)⟩

theorem card_sum_exists_lem_8 (h : PolynomialRingsNs1338 E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : CoreArithmeticStruct10 n m → CoreArithmeticStruct10 n 2 → CoreArithmeticStruct10 n m) (w : CoreArithmeticStruct10 n m → CoreArithmeticStruct10 n 2 →
      ℚ), ∀ t,
      2 ^ Fintype.card n * θ (wittSubspaceDef_624 t) ^ 4 = ∑ b,
        E (w t b) * (θ (wittSubspaceDef_624 (s t b)) * θ (wittSubspaceDef_624 b) ^ 3) := by
  choose s w e using fun (x : CoreArithmeticStruct10 n m) (b : CoreArithmeticStruct10 n 2) =>
    polynomial_rings_exists_lem_324 h.matrixDef_210 z (a := 2 • wittSubspaceDef_624 x + wittSubspaceDef_624 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (matrix_linear_mem_lem_1900 z x) 2)
        (complex_analytic_mem_lem_52 d (matrix_linear_mem_lem_1900 two_ne_zero b)))
  refine ⟨s, fun t b => wittSubspaceDef_194 (wittSubspaceDef_624 b) (2 • wittSubspaceDef_624 t) + w t b,
    fun t => ?_⟩
  have := h.norm_sum_exists_of_card_lem ![2 • wittSubspaceDef_624 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • wittSubspaceDef_624 t, 0, 0, 0] : Fin 4 →
    WittSubspaceStruct296 n) j = 2 • wittSubspaceDef_624 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • wittSubspaceDef_624 t = wittSubspaceDef_624 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.matrixDef_210.even,
    show 2 • wittSubspaceDef_624 t - wittSubspaceDef_624 t = wittSubspaceDef_624 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.matrixDef_210.add]
  ring

theorem polynomial_rings_exists_of_sum_lem_2 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B]
    {X : T → K} {a : B → K}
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

theorem card_exists_of_sum_lem {K T : Type} [Field K] [Fintype T] {X : T →
    K} {a : CoreArithmeticStruct10 n 2 → K}
    {s : T → CoreArithmeticStruct10 n 2 → T} {w : T → CoreArithmeticStruct10 n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨polynomial_rings_exists_of_sum_lem_2 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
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
  · simpa only [one_mul] using polynomial_rings_exists_of_sum_lem_2 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem polynomial_rings_ne_zero_lem_104 (a : WittSubspaceStruct296 n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleMatrixPrimeDef n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have MatrixLinearNs996 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ submoduleMatrixPrimeDef n :=
    matrix_linear_iff_lem_1168.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 MatrixLinearNs996, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem PolynomialRingsNs1338.card_exists_lem_6 (h : PolynomialRingsNs1338 E θ) (v : AbsoluteValue k ℝ)
    (a : WittSubspaceStruct296 n) :
    (∃ b : CoreArithmeticStruct10 n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v
      (θ (wittSubspaceDef_624 b))) ∧
      (IsNonarchimedean v → ∃ b : CoreArithmeticStruct10 n 2,
        v (2 ^ Fintype.card n * θ a) ≤ v (θ (wittSubspaceDef_624 b))) := by
  obtain ⟨N, z, l⟩ := polynomial_rings_ne_zero_lem_104 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := card_sum_exists_lem_8 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ :=
    polynomial_rings_exists_lem_324 h.matrixDef_210 z' (complex_analytic_mem_lem_52 (dvd_mul_left N 2) l)
  have := card_exists_of_sum_lem (X := fun t => θ (wittSubspaceDef_624 t)) (a := fun b =>
    θ (wittSubspaceDef_624 b)) e v
    (fun t b => polynomial_rings_eq_lem_4556 v (polynomial_rings_ne_zero_lem_382 h.matrixDef_210 _)) c
  rwa [u, mul_left_comm, map_mul,
    polynomial_rings_eq_lem_4556 v (polynomial_rings_ne_zero_lem_382 h.matrixDef_210 _), one_mul]

theorem sum_exists_lem_24 (h : PolynomialRingsNs1338 E θ) (t : (2 : k) ≠ 0) (c : Fin 4 →
    WittSubspaceStruct296 n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ submoduleMatrixPrimeDef n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.norm_sum_exists_of_card_lem fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i
    (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨wittSubspaceDef_624 b, matrix_linear_mem_lem_1900 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem PolynomialRingsNs1338.polynomial_rings_prop_lem_1570 (h : PolynomialRingsNs1338 E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r)
    (z : r ≠ 0)
    (s : IsCombinatoricsGraphExistsPred14 fun b : CoreArithmeticStruct10 n r => θ (wittSubspaceDef_624 b) ≠ 0) :
      IsCombinatoricsGraphExistsPred44 θ := by
  let P : WittSubspaceStruct296 n → Prop := fun a => ∃ b, 2 • b ∈ submoduleMatrixPrimeDef n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have artin_galois_le_lem_2234 : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, core_arithmetic_le_lem_5742⟩ ⟨y, core_arithmetic_le_lem_1694, y2⟩
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ :=
      sum_exists_lem_24 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5742, y2, (h.matrixDef_210.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem core_arithmetic_le_lem_1694 x1) mvpoly_poly_eq_lem_1986
    · convert polynomial_rings_eq_lem_4406 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ submoduleMatrixPrimeDef n → ∃ b, 4 • b ∈ submoduleMatrixPrimeDef n ∧ θ (a + b) ≠ 0 :=
    fun a l => by
    obtain ⟨c, e⟩ := complex_analytic_mem_lem_92 z (complex_analytic_mem_lem_52 d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨wittSubspaceDef_624 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ artin_galois_le_lem_2234 (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ submoduleMatrixPrimeDef n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have matrix_linear_le_lem_512 : ∀ {b}, 4 • b ∈ submoduleMatrixPrimeDef n → P b := fun {b} l => by
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert artin_galois_le_lem_2234 (artin_galois_le_lem_2234 (p0 core_arithmetic_le_lem_5742) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 core_arithmetic_le_lem_5742) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, core_arithmetic_le_lem_5742⟩
    have := sum_exists_lem_24 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [core_arithmetic_le_lem_5742, f2, (h.matrixDef_210.even _).trans_ne f2, f2]) 0
    convert artin_galois_le_lem_2234 (matrix_linear_le_lem_512 (b := (2 : ℚ)⁻¹ • (x - f)) (by
      convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : artinGaloisDef_1604}
  {ε : artinGaloisDef_782 →+* PadicAlgCl p} {E : ℚ → artinGaloisDef_782} {θ θ' : WittSubspaceStruct296 n → artinGaloisDef_782}
  {τ : primeDef_158 L}

theorem polynomial_rings_exists_lem_584 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : WittSubspaceStruct296 n}
    (h : m • a ∈ submoduleMatrixPrimeDef n) :
    ∃ (b : CoreArithmeticStruct10 n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : WittSubspaceStruct296 n → k},
      PolynomialRingsNs1338 E θ →
      θ a = E s * θ (wittSubspaceDef_624 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ :=
    matrix_linear_iff_lem_1168.1 (show (m * c) • a ∈ submoduleMatrixPrimeDef n by
      rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := matrix_linear_mem_lem_2218 z e
  exact ⟨b, _, fun k =>
    (congrArg _ (add_sub_cancel _ _).symm).trans (k.matrixDef_210.convex_measure_exists_lem_240 (wittSubspaceDef_624 b) _ l)⟩

theorem norm_eq_lem_316 (h : PolynomialRingsNs1338 E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [matrix_linear_eq_lem_3160 h.matrixDef_210]
    | succ N ih => rw [pow_succ, ih, ← h.matrixDef_210.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    matrix_linear_eq_lem_7392 h.matrixDef_210] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

section
variable {R : Subring artinGaloisDef_782} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔
    ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem norm_exists_lem_244 : (2 : F) ≠ 0 :=
  fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem polynomial_rings_eq_of_norm_lem_14 (h : PolynomialRingsNs1338 E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : artinGaloisDef_782}
    (m0 : m ≠ 0)
    (b : ∀ b : CoreArithmeticStruct10 n r, ‖ε (θ (wittSubspaceDef_624 b) / m)‖ ≤ 1) :
      ∃ ϑ : WittSubspaceStruct296 n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    norm_exists_lem_244 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ :=
    (h.card_exists_lem_6 ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ :=
    polynomial_rings_exists_lem_584 z ((by
      norm_num : 2 ∣ 8).trans d) (matrix_linear_mem_lem_1900 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow,
    norm_eq_lem_316 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem polynomial_rings_eq_lem_1908 (f : IsPrimePropPred8 ε q τ.1) (y : R) :
    ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : artinGaloisDef_782) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem polynomial_rings_exists_lem_208 {ι : Type} (h_ne_zero_hyp_1186 : q ≠ 0) (f : IsPrimePropPred8 ε q τ.1)
    {x x' : ι →
    R} {κ : artinGaloisDef_782}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_mem_hyp_2270 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := polynomial_rings_eq_lem_1908 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_mem_hyp_2270⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := polynomial_rings_eq_lem_1908 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_mem_hyp_2270⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

theorem polynomial_rings_ne_zero_lem_364 (h : PolynomialRingsNs1338 E θ) (d : 8 ∣ r) (z : r ≠ 0)
    (u : IsPrimePropPred2 ε fun b : CoreArithmeticStruct10 n r => θ (wittSubspaceDef_624 b)) :
    ∃ (m : artinGaloisDef_782) (ϑ : WittSubspaceStruct296 n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧
      IsCombinatoricsGraphExistsPred14 fun b : CoreArithmeticStruct10 n r => ρ (ϑ (wittSubspaceDef_624 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, IsMatrixLinearLePred76⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := polynomial_rings_eq_of_norm_lem_14 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact IsMatrixLinearLePred76 b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (wittSubspaceDef_624 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem polynomial_rings_eq_lem_2868 {R : Subring artinGaloisDef_782} {F : Type} [Field F] (ρ : R →+* F)
    (h : PolynomialRingsNs1338 E θ) {e : ℚ → R} {ϑ : WittSubspaceStruct296 n → R}
    {m : artinGaloisDef_782} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    PolynomialRingsNs1338 (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  PolynomialRingsNs1338.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open ExplicitBounds.PolynomialRingsNs24
open Matrix Module

noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {e : artinGaloisDef_782 →+* ℂ} {ε : ℚ → artinGaloisDef_782}

theorem polynomial_rings_prop_of_prime_lem_22 {L : artinGaloisDef_1604} {p q : ℕ} [Fact p.Prime]
    {ι : artinGaloisDef_782 →+* PadicAlgCl p} {γ : primeDef_158 L} (f : IsPrimePropPred8 ι q γ.1)
    (r : ℕ) : IsPrimePropPred8 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surj_norm_iff_of_prime_lem ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := polynomial_rings_eq_lem_1908 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem norm_eq_lem_122 [NormedField k] [IsUltrametricDist k] {E : ℚ →
    k} {θ : WittSubspaceStruct296 n → k} (h : PolynomialRingsNs1338 E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, CombinatoricsGraphNs654 a → ∃ b,
      2 • b ∈ submoduleMatrixPrimeDef n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : CoreArithmeticStruct10 n 4, θ (a + wittSubspaceDef_624 b) ≠ 0) (a : WittSubspaceStruct296 n) :
      ∃ b : CoreArithmeticStruct10 n 4, ‖θ (a + wittSubspaceDef_624 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : CoreArithmeticStruct10 n 4 =>
    ‖θ (A + wittSubspaceDef_624 i)‖
  have IsMatrixLinearLePred76 (A β) (m : 4 • β ∈ submoduleMatrixPrimeDef n) :
    ‖θ (A + β)‖ ≤ ‖θ (A + wittSubspaceDef_624 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := combinatorics_graph_exists_lem_390 E m
    simpa [matrixLinearDef_910, u] using (congrArg norm (e θ h.matrixDef_210 A)).trans_le (by
      simpa [matrixLinearDef_910, u] using hν A i)
  have m := fun i : CoreArithmeticStruct10 n 4 => matrix_linear_mem_lem_1900 four_ne_zero i
  have up {A A'} (l : A - A' ∈ submoduleMatrixPrimeDef n) :
    ‖θ (A + wittSubspaceDef_624 (ν A))‖ ≤ ‖θ (A' + wittSubspaceDef_624 (ν A'))‖ := by
    convert IsMatrixLinearLePred76 A' (A - A' + wittSubspaceDef_624 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem
      (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := polynomial_rings_ne_zero_lem_104 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ :=
    Finite.exists_min fun c : CoreArithmeticStruct10 n N =>
    ‖θ (wittSubspaceDef_624 c + wittSubspaceDef_624 (ν (wittSubspaceDef_624 c)))‖
  have lo (A) (o : N • A ∈ submoduleMatrixPrimeDef n) :
    ‖θ (wittSubspaceDef_624 c + wittSubspaceDef_624 (ν (wittSubspaceDef_624 c)))‖ ≤ ‖θ
    (A + wittSubspaceDef_624 (ν A))‖ :=
    (complex_analytic_mem_lem_92 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • wittSubspaceDef_624 c) (smul_comm N 2 (wittSubspaceDef_624 c) ▸ nsmul_mem
    (matrix_linear_mem_lem_1900 z c) 2)
  generalize wittSubspaceDef_624 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-wittSubspaceDef_624 (ν (2 • B))) (CombinatoricsGraphNs654.mvpoly_poly_eq_lem_14 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize wittSubspaceDef_624 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ submoduleMatrixPrimeDef n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.norm_sum_exists_of_card_lem ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ),
    -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t,
    show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by
      module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + wittSubspaceDef_624 (ν B))‖ :=
    (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + wittSubspaceDef_624 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := combinatorics_graph_mem_lem_298 (matrix_linear_mem_lem_1900 two_ne_zero b)
      have x₃ := combinatorics_graph_mem_lem_298 x₁
      have matrix_linear_eq_lem_8260 (γ) (o : 4 • γ ∈ submoduleMatrixPrimeDef n) :
        ‖θ (-(B + γ) + wittSubspaceDef_624 b)‖ ≤ ‖θ (B + wittSubspaceDef_624 (ν B))‖ := by
        rw [← h.matrixDef_210.even, show -(-(B + γ) + wittSubspaceDef_624 b) = B + (γ - wittSubspaceDef_624 b) by
          abel]
        exact IsMatrixLinearLePred76 _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := IsMatrixLinearLePred76 B (β - δ - x + wittSubspaceDef_624 b) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := matrix_linear_eq_lem_8260 (β - δ + x) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := matrix_linear_eq_lem_8260 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem polynomial_rings_prop_lem_1984 [Field k] {E : ℚ → k} {θ : WittSubspaceStruct296 n → k} (h : PolynomialRingsNs1338 E θ)
    (t : (2 : k) ≠ 0) (s : IsCombinatoricsGraphExistsPred44 θ)
    (ne : ∀ a, ∃ b : CoreArithmeticStruct10 n 4, θ (a + wittSubspaceDef_624 b) ≠ 0) : IsWittSubspaceExistsPred124 2 θ :=
      fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (wittSubspaceDef_624 i) ⟨2, matrix_linear_mem_lem_1900 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ :=
    sum_exists_lem_24 h t ![-a + wittSubspaceDef_624 i, -a + wittSubspaceDef_624 i,
    wittSubspaceDef_624 i + x, -(wittSubspaceDef_624 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.matrixDef_210.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end
