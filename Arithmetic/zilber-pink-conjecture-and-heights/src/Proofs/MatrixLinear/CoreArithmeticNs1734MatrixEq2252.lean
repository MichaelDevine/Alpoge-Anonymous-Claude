import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixMem252

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p n : ℕ}
theorem matrix_eq_lem_2252 (α β : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (α * β) = CoreArithmeticNs3762.coeff_deg_sum_mem_lem α * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem matrix_mem_lem_142 : CoreArithmeticNs3762.coeff_deg_sum_mem_lem (1 : CoreArithmeticNs1920 n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_iff_lem_102 (k : ℕ) (α : CoreArithmeticNs1920 n ℚ) : matrix_linear_prop_lem_860 p ((k : ℚ) • α) = (k : PolynomialRingsNs402 p) • matrix_linear_prop_lem_860 p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (coeff_sum_mem_lem_80 p).mapMatrix k α
theorem matrix_linear_iff_lem_100 {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} : IsNormLePred52 1 a 0 ↔ ∀ q, CoreArithmeticNs816 q 1 a := by simp [norm_le_lem_270]
theorem matrix_mem_lem_120 (t : IsPolynomialRingsEqPred490 D.n ℚ) : ad D.L (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p t) = matrix_linear_prop_lem_860 p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, coreArithmeticDef_2748, matrix_linear_prop_lem_860, Matrix.sum_apply]
theorem matrix_linear_eq_lem_12422 {t : IsPolynomialRingsEqPred490 D.n ℚ} {θ : CoreArithmeticNs1920 D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} (a : Lie.MatrixLinearNs34 D.L g)
    (f : g *ᵥ coreArithmeticDef_2748 p t = coreArithmeticDef_2748 p t) : g * matrix_linear_prop_lem_860 p θ = matrix_linear_prop_lem_860 p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← matrix_mem_lem_120, a.2, f]
  | algebraMap r =>
    rw [show matrix_linear_prop_lem_860 p (algebraMap ℚ (CoreArithmeticNs1920 D.n ℚ) r) = scalar _ (coeff_sum_mem_lem_80 p r) from diagonal_map (map_zero (coeff_sum_mem_lem_80 p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show matrix_linear_prop_lem_860 p (x + y) = matrix_linear_prop_lem_860 p x + matrix_linear_prop_lem_860 p y from map_add (coeff_sum_mem_lem_80 p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [matrix_eq_lem_1392, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem submodule_eq_zero_lem_42 {U : MatrixLinearNs1520 D.n} {θ : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ matrixLinearDef_666 U) (h : ∀ a ∈ U, θ *ᵥ a = a) : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem matrix_linear_eq_zero_lem_782 {a b : IsPolynomialRingsEqPred490 D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem matrix_linear_eq_of_prime_lem_2 (hp : p.Prime) (h3 : 3 < p) {u : ℕ → CoreArithmeticNs1920 n ℤ} {γ : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (hu : MatrixLinearNs2860 u γ) {t : IsPolynomialRingsEqPred490 n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ coreArithmeticDef_2748 p (submoduleDef_248 t) = coreArithmeticDef_2748 p (submoduleDef_248 t) := by
  let Z : CoreArithmeticNs1920 n ℤ := .of fun i _ => t i
  have : γ * matrix_linear_prop_lem_860 p (matrixMatrixDef_106 Z) = matrix_linear_prop_lem_860 p (matrixMatrixDef_106 Z) := matrix_eq_of_prime_lem_26 hp h3 fun M l => norm_le_lem_270.2 fun q => by
    refine ((norm_le_lem_270.1 (hu M l.1 l.2.2) q).matrix_det_eq_zero_lem_2 (core_arithmetic_le_lem_1774 (norm_nonneg _)) (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) (core_arithmetic_eq_lem_18032 Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine matrix_eq_lem_1392 _ _ ▸ matrix_eq_lem_1324 _ _ ▸ norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [matrixMatrixDef_106, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem matrix_linear_exists_of_coprime_lem_2 {α : CoreArithmeticNs1920 n ℚ} {A : CoreArithmeticNs1920 n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : matrixMatrixDef_106 A = (d : ℚ) • α)
    (h : ∀ q : primeDef_186 p, CoreArithmeticNs816 q 1 (matrix_linear_prop_lem_860 p α)) : ∃ B, matrixMatrixDef_106 B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => norm_lt_lem_68 (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem matrix_eq_lem_2158 (k : ℕ) (A : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 ((k : ℤ) • A) = (k : ℚ) • matrixMatrixDef_106 A := Matrix.ext fun i j => by
  simp only [matrixMatrixDef_106, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem CoreArithmeticNs3878.det_eq_of_matrix_lem_82 {N N' : ℕ} {α β : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3878 N α) (h' : CoreArithmeticNs3878 N' β) : CoreArithmeticNs3878 (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 matrix_linear_eq_lem_4104, det_mul α β ▸ mul_ne_zero a1 mvpoly_poly_eq_lem_1986, A * A', B' * B,
    by rw [matrix_eq_lem_1324, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [matrix_eq_lem_1324, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem CoreArithmeticNs3878.core_arithmetic_eq_lem_90 {N : ℕ} {α β : CoreArithmeticNs1920 n ℚ} (h : CoreArithmeticNs3878 N α) (e : β * α = 1) : CoreArithmeticNs3878 N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem CoreArithmeticNs2324.pow {N : ℕ} {η : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (h : CoreArithmeticNs2324 N η) (m : ℕ) : CoreArithmeticNs2324 (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (matrix_linear_iff_lem_100.1 h.2.2.1 q).pow m,
    matrix_linear_iff_lem_100.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (matrix_linear_iff_lem_100.1 h.2.2.2 q).pow m⟩
theorem polynomial_rings_exists_of_coprime_lem {d N : ℕ} {δ : CoreArithmeticNs1920 D.n ℚ} (h : CoreArithmeticNs3762.ArtinGaloisNs3002 D D d δ) (h' : CoreArithmeticNs3878 N δ) : CoreArithmeticNs3762.ArtinGaloisNs3002 D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {δ : CoreArithmeticNs1920 n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, CoreArithmeticNs816 q 1 a ∧ CoreArithmeticNs816 q 1 a') (hd : d.Coprime p)
  (deriv_norm_integral_le_lem_2 : CoreArithmeticNs3878 d δ) (h : matrix_linear_prop_lem_860 p δ * a = a * η)
include e h in
theorem matrix_eq_lem_1112 : matrix_linear_prop_lem_860 p δ = val_lt_lem_128 e (mul_eq_one_comm.1 e) η := by
  rw [show val_lt_lem_128 e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd deriv_norm_integral_le_lem_2 h
theorem matrix_prop_of_submodule_lem_4 (hη : CoreArithmeticNs2324 N η) : CoreArithmeticNs3878 N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := deriv_norm_integral_le_lem_2
  have k : ∀ {α : CoreArithmeticNs1920 n ℚ} {A z}, matrixMatrixDef_106 A = (d : ℚ) • α → matrix_linear_prop_lem_860 p α = a * z * a' → IsNormLePred52 1 ((N : PolynomialRingsNs402 p) • z) 0 →
      ∃ B, matrixMatrixDef_106 B = (N : ℚ) • α := fun hA e' c => matrix_linear_exists_of_coprime_lem_2 hd h0 (by rw [matrix_eq_lem_2158, hA, smul_comm]) fun q => by
    rw [matrix_iff_lem_102, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 c q)).polynomial_rings_eq_of_matrix_lem_20 (ha q).2
  obtain ⟨A', hA'⟩ := k hA (matrix_eq_lem_1112 e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (matrix_prime_eq_of_det_lem h1 (by
    rw [matrix_eq_lem_1112 e h]
    exact (map_mul (val_lt_lem_128 e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem matrix_linear_prop_lem_304 (hη : CoreArithmeticNs1372 N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := deriv_norm_integral_le_lem_2
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : CoreArithmeticNs1920 n ℤ →ₗ[ℤ] CoreArithmeticNs1920 n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := matrix_linear_exists_of_coprime_lem_2 (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [matrix_eq_lem_2158, matrix_eq_lem_1064, matrix_eq_lem_2158, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [matrix_iff_lem_102, matrix_eq_lem_2774, matrix_iff_lem_102, matrix_eq_lem_1112 e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (PolynomialRingsNs402 p), ← Nat.cast_smul_eq_nsmul (PolynomialRingsNs402 p)]
      exact ((ha q).1.polynomial_rings_eq_of_matrix_lem_20 (matrix_linear_iff_lem_100.1 (h2 k) q)).polynomial_rings_eq_of_matrix_lem_20 (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • matrixMatrixDef_106 B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd deriv_norm_integral_le_lem_2 in
theorem nat_deg_le_lem_38 (q : primeDef_186 p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : CoreArithmeticNs1920 n ℚ →+* CoreArithmeticNs1920 n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((val_lt_lem_128 (mul_eq_one_comm.1 e) e).comp (coeff_sum_mem_lem_80 p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * matrix_linear_prop_lem_860 p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem CoreArithmeticNs1372.pow {N : ℕ} {η : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} (h : CoreArithmeticNs1372 N η) (m : ℕ) : CoreArithmeticNs1372 (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p}
theorem PolynomialRingsNs6.matrixDef_10 {P : ArtinGaloisNs1088 e} {y a E} (h : PolynomialRingsNs6 P ⟨y, a, E⟩) (E' : ArtinGaloisNs1316 e) : PolynomialRingsNs6 P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, matrix_linear_eq_lem_9940, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, matrix_linear_eq_lem_9940, matrix_mem_lem_142, Matrix.mul_one]⟩, a2⟩
theorem matrix_linear_exists_lem_692 {Z : ArtinGaloisNs1088 e} {η j} {𝔱 : MatrixLinearNs1520 D.n} (h : Eq (Z.core_arithmetic_eq_lem_134 η) (Z.matrix_linear_exists_lem j)) (z : Z.a * Z.a⁻¹ = 1) (ta : combinatoricsGraphDef_604 Z.a 𝔱 η) :
    ∃ β, LinearRecurrenceNs20 D 𝔱 β ∧ matrix_linear_prop_lem_860 p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have matrix_linear_eq_lem_9940 : matrix_linear_prop_lem_860 p β * Z.a = Z.a * η := (congrArg (matrix_linear_prop_lem_860 p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← matrix_eq_lem_1392, e1, convex_measure_eq_lem_3208, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => inj_eq_lem_356 (p := p) ?_⟩, matrix_linear_eq_lem_9940⟩
  have := ta x hx
  rwa [← matrix_linear_eq_lem_9940, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, core_arithmetic_eq_lem_22026] at this
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_11322 {e : Loc p} {Λ ϱ} (h : e.WittSubspaceNs24 Λ ϱ) : e.WittSubspaceNs24 ⊤ ϱ :=
  ⟨tensor_liouville_le_lem_202 le_top le_rfl h.1, h.2.1, fun τ a => ⟨tensor_liouville_le_lem_202 le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.convexMeasureDef_16 (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.polynomial_rings_eq_lem_2 {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.convexMeasureDef_16 b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.val_iff_lem_8 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.sum_le_lem_288 {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.polynomial_rings_exists_of_coeff_lem_6 {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem log_le_lem_612 (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end PureShimura.CoreArithmeticNs1734
