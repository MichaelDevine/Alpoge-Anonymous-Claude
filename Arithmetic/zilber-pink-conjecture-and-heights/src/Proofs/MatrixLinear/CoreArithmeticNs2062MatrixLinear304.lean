import Proofs.MatrixLinear.QMatrixLinearEq
import Proofs.CoreArithmetic.LinearRecurrenceNs94NormLeMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832.Q PureShimura.SchemesCurvesNs.LinearRecurrenceNs94
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (matrixMatrixDef_106 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 matrix_norm_iff_of_prime_lem CoreArithmeticNs3900)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 ContainsSpecialLinear)
variable {D : PolynomialRingsNs280} {p d n i : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {𝔱 : MatrixLinearNs1520 D.n}

theorem matrix_linear_prop_lem_304 (hp : p.Prime) (v : CoreArithmeticNs226 p) {z : ℤ} (k : ℕ) : ∀ x : ℚ, p ^ k * x = z → (x : ℂ) ∈ v.V → ∃ y : ℤ, x = y := by
  induction k with
  | zero => exact fun x h _ => ⟨z, by simpa using h⟩
  | succ k j =>
    intro x h m
    obtain ⟨y, e⟩ := j (p * x) (by rw [← h]; ring) (by push_cast; exact mul_mem (natCast_mem _ p) m)
    by_cases c : (p : ℤ) ∣ y
    · obtain ⟨y, rfl⟩ := c
      exact ⟨y, mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by exact_mod_cast e)⟩
    have a := prime_val_mem_of_coprime_lem (v := v) hp ((Nat.Prime.coprime_iff_not_dvd hp).2 (mt Int.natCast_dvd.2 c)).symm
    have b : (y.natAbs : ℂ) = p * (y.sign * x) := by
      rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, ← Rat.cast_intCast y, ← e]; push_cast; ring
    rw [b, map_mul] at a
    exact (a.not_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 (mul_mem (intCast_mem _ _) m)))).elim
def sum_lt_lem_10 (V : ValuationSubring ℂ) (n : ℕ) : Subring (CoreArithmeticNs1920 n ℚ) := (MatrixLinearNs2048 V n).comap (Rat.castHom ℂ).mapMatrix
theorem core_arithmetic_eq_zero_lem_70 (A : CoreArithmeticNs1920 n ℤ) : matrixMatrixDef_106 A ∈ sum_lt_lem_10 V n := matrix_linear_mem_lem_2090 A
theorem mvpolyPolyIdealDef_138 {c : ℚ} {X : CoreArithmeticNs1920 n ℚ} (h : (c : ℂ) ∈ V) (k : X ∈ sum_lt_lem_10 V n) : c • X ∈ sum_lt_lem_10 V n := matrix_linear_iff_lem_822.2 fun a b =>
  (Rat.cast_mul c (X a b)).symm.subst (motive := (· ∈ V)) (mul_mem h (matrix_linear_iff_lem_822.1 k a b))
theorem polynomial_rings_eventually_lem_74 (hp : p.Prime) (c : d.Coprime p) (k : ℕ) : ((k / d : ℚ) : ℂ) ∈ v.V := (v.V.valuation_le_one_iff _).1 (by
  push_cast; rw [map_div₀, prime_val_mem_of_coprime_lem hp c, div_one]; exact (v.V.valuation_le_one_iff _).2 (natCast_mem _ k))
theorem artinGaloisDef_1432 (hp : p.Prime) (v : CoreArithmeticNs226 p) (core_arithmetic_ne_zero_lem_70 : Nat.Coprime 3 p) {u w : ℕ → CoreArithmeticNs1920 n ℤ} {α α' θ θ' β : CoreArithmeticNs1920 n ℚ} {A₁ A₂ T₁ T₂ B : CoreArithmeticNs1920 n ℤ}
    (l : CoreArithmeticNs2200 u w α β) (matrix_linear_eq_lem_2250 : CoreArithmeticNs3900 u) (mvpolyPolyDef_574 : CoreArithmeticNs3900 w) (complexAnalyticDef_128 : MatrixLinearNs774 3 (w 3) 1) (u1 : ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1)
    (core_arithmetic_iff_lem_206 : ∀ N, 0 < N → ∃ U, MatrixLinearNs774 N (u N * U) 1) (a₁ : matrixMatrixDef_106 A₁ = ((p ^ i : ℕ) : ℚ) • α) (a₂ : matrixMatrixDef_106 A₂ = ((p ^ i : ℕ) : ℚ) • α') (matrix_linear_eq_lem_2192 : α * α' = 1)
    (t₁ : matrixMatrixDef_106 T₁ = (d : ℚ) • θ) (t₂ : matrixMatrixDef_106 T₂ = (d : ℚ) • θ') (c : d.Coprime p)
    (b : (d : ℚ) • (θ - matrixMatrixDef_106 (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • matrixMatrixDef_106 B) (η : Eqv p 3 (α * (θ * α' * θ')) 1) :
    ∃ G, matrixMatrixDef_106 G = β * (θ * α' * θ') ∧ MatrixLinearNs774 3 G 1 := by
  obtain ⟨d₀, A₀, B₀, d0, a₀, b₀, l⟩ := l
  obtain ⟨e, d₁, c₁, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0.ne' p hp.ne_one
  replace c₁ := ((Nat.Prime.coprime_iff_not_dvd hp).2 c₁).symm
  have mvpoly_poly_eq_lem_294 : ∀ {k : ℕ}, k.Coprime p → 0 < k := fun h => Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using h))
  have z₁ : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mvpoly_poly_eq_lem_294 c₁).ne'
  have z : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (mvpoly_poly_eq_lem_294 c).ne'
  have zp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have k : ∀ N, 0 < N → ∃ W, matrixMatrixDef_106 (w N) * α = β * matrixMatrixDef_106 (u N) + ((N : ℚ) / (p ^ e * d₁)) • matrixMatrixDef_106 W := fun N h => (matrix_eq_lem_2266 (l N h)).imp fun W t => by
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 A₀ = _ from a₀, show matrixMatrixDef_106 B₀ = _ from b₀, mul_smul_comm, smul_mul_assoc, ← smul_sub] at t
    rw [div_eq_inv_mul, mul_smul, ← t, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity), add_sub_cancel]
  have matrix_det_ne_zero_of_lin_indep_lem_4 : β = ((p : ℚ) ^ e * d₁)⁻¹ • matrixMatrixDef_106 B₀ := by rw [show matrixMatrixDef_106 B₀ = _ from b₀, Nat.cast_mul, Nat.cast_pow, inv_smul_smul₀ (by positivity)]
  have h1 : Eqv p 3 (β * (θ * α' * θ')) 1 := by
    have cN := (core_arithmetic_ne_zero_lem_70.mul_left c₁).mul_left (c.pow_left 2)
    obtain ⟨W, t⟩ := k _ (mvpoly_poly_eq_lem_294 cN)
    obtain ⟨W', t'⟩ := matrix_eq_lem_2266 (u1 _ cN)
    refine tensor_liouville_eq_lem_122 (tensor_liouville_eq_lem_148 ⟨e + i, (B₀ * W' + W) * (T₁ * A₂ * T₂), ?_⟩) (tensor_liouville_eq_lem_122 (convex_measure_eq_lem_458 (matrix_linear_eq_lem_3676 (w (3 * d₁ * d ^ 2))) η)
      (by rw [mul_one, ← matrix_eq_lem_350]; exact coprime_eq_lem_22 ((core_arithmetic_iff_lem_420 mvpolyPolyDef_574 (mvpoly_poly_eq_lem_294 cN) ⟨d₁ * d ^ 2, by ring⟩).1 complexAnalyticDef_128)))
    rw [← mul_assoc _ α, ← sub_mul, t, sub_eq_iff_eq_add.1 t', matrix_eq_lem_350, show CoreArithmeticNs3762.matrixMatrixDef_106 _ = (matrixMatrixDef_106 (B₀ * W') + matrixMatrixDef_106 W) * matrixMatrixDef_106 (T₁ * A₂ * T₂) from
      (matrix_eq_lem_1324 _ _).trans (congrArg (· * _) ((Int.castRingHom ℚ).mapMatrix.map_add _ _)), matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_1324, t₁, t₂, a₂, mul_add β,
      mul_one, add_right_comm, add_sub_cancel_right, matrix_det_ne_zero_of_lin_indep_lem_4]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, smul_add, smul_smul]
    congr 2 <;> (push_cast; field_simp; ring)
  have h2 : β * (θ * α' * θ') ∈ sum_lt_lem_10 v.V n := by
    have MatrixLinearNs996 := pow_pos hp.pos (e + (2 * i + 1))
    obtain ⟨W, t⟩ := k _ MatrixLinearNs996
    obtain ⟨U, s⟩ := core_arithmetic_iff_lem_206 _ MatrixLinearNs996
    obtain ⟨W₂, s⟩ := matrix_eq_lem_2266 s
    obtain ⟨W₃, r⟩ := matrix_eq_lem_2266 (matrix_linear_eq_lem_2250 _ _ MatrixLinearNs996 (pow_dvd_pow p (Nat.le_add_left (2 * i + 1) e)))
    set U₀ := matrixMatrixDef_106 (u (p ^ (e + (2 * i + 1))))
    set w₀ := w (p ^ (e + (2 * i + 1)))
    replace t : β * U₀ = matrixMatrixDef_106 w₀ * α - (((p ^ (2 * i + 1) : ℕ) : ℚ) / d₁) • matrixMatrixDef_106 W := by
      rw [t, eq_sub_iff_add_eq]; congr 2; push_cast; field_simp; ring
    have q : ((p ^ i : ℕ) : ℚ) • β = (matrixMatrixDef_106 w₀ * matrixMatrixDef_106 A₁ - (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • matrixMatrixDef_106 W) * matrixMatrixDef_106 U -
        (((p ^ (3 * i + 1) : ℕ) : ℚ) / d₁) • (matrixMatrixDef_106 B₀ * matrixMatrixDef_106 W₂) := by
      rw [matrix_eq_lem_1324, matrix_eq_lem_350, sub_eq_iff_comm] at s
      rw [← mul_one β, ← s, mul_sub, ← mul_assoc, t, a₁, show matrixMatrixDef_106 B₀ = _ from b₀]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, smul_sub, smul_smul]
      congr 2; congr 1
      all_goals (push_cast; field_simp; ring)
    have y : θ = U₀ + (p ^ (2 * i + 1) : ℚ) • ((((1 : ℕ) : ℚ) / d) • matrixMatrixDef_106 B + matrixMatrixDef_106 W₃) := by
      rw [smul_add, smul_comm, ← b, ← Nat.cast_pow, ← r, smul_smul, Nat.cast_one, one_div_mul_cancel z, one_smul]; abel
    have : β * (θ * α' * θ') = (matrixMatrixDef_106 w₀ - (((p ^ (i + 1) : ℕ) : ℚ) / d₁) • (matrixMatrixDef_106 W * matrixMatrixDef_106 A₂) + (((p : ℕ) : ℚ) / (1 : ℕ)) •
        (((p ^ i : ℕ) : ℚ) • β * ((((1 : ℕ) : ℚ) / d) • matrixMatrixDef_106 B + matrixMatrixDef_106 W₃) * matrixMatrixDef_106 A₂)) * ((((1 : ℕ) : ℚ) / d) • matrixMatrixDef_106 T₂) := by
      generalize (((1 : ℕ) : ℚ) / d) • matrixMatrixDef_106 B + matrixMatrixDef_106 W₃ = X at y
      rw [t₂, smul_smul _ (d : ℚ), Nat.cast_one, one_div_mul_cancel z, one_smul, ← mul_assoc, ← mul_assoc, y, mul_add, t, add_mul, sub_mul,
        mul_assoc _ α, matrix_linear_eq_lem_2192, mul_one, a₂]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 3; congr 1
      all_goals (push_cast; field_simp; ring)
    rw [this, q]
    exact mul_mem (add_mem (sub_mem (core_arithmetic_eq_zero_lem_70 _) (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp c₁ _) (mul_mem (core_arithmetic_eq_zero_lem_70 _) (core_arithmetic_eq_zero_lem_70 _)))) (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp (Nat.coprime_one_left p) _)
      (mul_mem (mul_mem (sub_mem (mul_mem (sub_mem (mul_mem (core_arithmetic_eq_zero_lem_70 _) (core_arithmetic_eq_zero_lem_70 _)) (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp c₁ _) (core_arithmetic_eq_zero_lem_70 _))) (core_arithmetic_eq_zero_lem_70 _)) (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp c₁ _)
        (mul_mem (core_arithmetic_eq_zero_lem_70 _) (core_arithmetic_eq_zero_lem_70 _)))) (add_mem (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp c _) (core_arithmetic_eq_zero_lem_70 _)) (core_arithmetic_eq_zero_lem_70 _))) (core_arithmetic_eq_zero_lem_70 _)))) (mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp c _) (core_arithmetic_eq_zero_lem_70 _))
  obtain ⟨j, Z, t⟩ := id h1
  choose G hG using fun a b => matrix_linear_prop_lem_304 hp v (z := 3 * Z a b) j _ ((congrFun₂ t a b).trans (by simp)) (matrix_linear_iff_lem_822.1 ((sum_lt_lem_10 v.V n).sub_mem h2 (one_mem _)) a b)
  have : matrixMatrixDef_106 (of G + 1) = β * (θ * α' * θ') := ((Int.castRingHom ℚ).mapMatrix.map_add _ _).trans
    (eq_sub_iff_add_eq.1 (Matrix.ext fun a b => (hG a b).symm.trans (by rw [map_one])))
  exact ⟨_, this, coprime_eq_lem_40 core_arithmetic_ne_zero_lem_70 (by rwa [this, matrix_eq_lem_350])⟩
theorem det_eq_lem_142 {G : CoreArithmeticNs1920 D.n ℤ} (h : D.Hom D (matrixMatrixDef_106 G)) (c : MatrixLinearNs774 3 G 1) : D.MatrixLinearNs62 D (matrixMatrixDef_106 G) := ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2
  (Ne.isUnit fun z => by
    have := congrArg det (matrix_norm_iff_of_prime_lem.1 c)
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, map_one, det_one,
      Int.cast_eq_zero.1 ((Int.cast_det G).trans z), map_zero] at this
    exact absurd this (by decide)))).trans (Fintype.card_fin _), rfl, h⟩
theorem matrix_linear_prop_of_prime_coprime_lem (fn : IsZetaLseriesExistsPred2) (hp : p.Prime) {C : D.LinearRecurrenceNs6} {σ c u δ} (n : C.SchemesCurvesNs244 σ c c u) (h : D.Hom D δ) (f : mvpoly_poly_eq_lem_4 δ c = c)
    (u1 : ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1) : CoreArithmeticNs2200 u u δ δ := by
  obtain ⟨β, -, ⟨d, A, B, d0, a, -, l⟩, -⟩ := fn D D C C σ δ c c c u u h n (f.symm ▸ n : C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 δ c) c u)
  obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun i j => by
    have c := u1 (p * ((A - B) i j).natAbs + 1) (by simp)
    have := core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 (matrix_eq_lem_450 c) artin_galois_eq_lem_6518) (core_arithmetic_dvd_lem_168 (l _ (Nat.succ_pos _)) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 c))
    rw [Matrix.one_mul, Matrix.mul_one] at this
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (this i j) (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp.pos)))
  exact ⟨d, A, A, d0, a, a, l⟩
theorem prod_mem_lem_382 (t1 : IsMatrixLinearEqPred1402) {C : D.LinearRecurrenceNs6} {σ c u} (b : ContainsSpecialLinear D c 𝔱) (n : C.SchemesCurvesNs244 σ c c u) : ∀ a ∈ 𝔱, MatrixLinearNs806.PolynomialRingsNs1332 u a a := fun a m => by
  have e : submoduleDef_248 (fun i => (((∏ i, (a i).den : ℕ) : ℚ) * a i).num) = ((∏ i, (a i).den : ℕ) : ℚ) • a := funext fun i =>
    Rat.coe_int_num_of_den_eq_one (linear_recurrence_dvd_of_coprime_supp_lem (by simp) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  refine ⟨_, _, _, Finset.prod_pos fun i _ => (a i).pos, e, e, fun N h i => t1 D C σ c u n _ ?_ N i h⟩
  rw [e]
  refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0) ?_ (by simp [sum_eq_zero_lem_176])
    (fun _ _ _ _ s t => by rw [matrix_linear_eq_lem_7480, add_mulVec, s, t, add_zero]) (fun _ _ _ s => by rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, s, smul_zero]) b.1.2.2
  rintro _ ⟨x, r, rfl⟩
  have : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) = (ad D.L ℚ x).map (Rat.castHom ℝ) := by ext; simp [ad, matrix_linear_prop_of_prime_lem_26, Matrix.sum_apply]
  exact funext fun j => (this ▸ ((Rat.castHom ℝ).map_mulVec _ _ j).symm :
    _ = Rat.castHom ℝ _).trans (by rw [(b.2.1 x).1 r _ (𝔱.smul_mem _ m)]; simp)
theorem submodule_eq_lem_62 {θ : CoreArithmeticNs1920 D.n ℚ} (h : ∀ a ∈ 𝔱, θ *ᵥ a = a) {x} (m : x ∈ core_arithmetic_le_lem 𝔱) : coeff_deg_sum_mem_lem θ *ᵥ x = x :=
  (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem θ).mulVecLin .id)).2 (by
    rintro _ ⟨a, r, rfl⟩
    exact funext fun j => by simpa [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℂ) (congrFun (h a r) j)) m
theorem sum_eq_lem_2018 {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 n ℂ)) (a : ∀ i j, IsAlgebraic ℚ (e i j)) : ∃ N : ι → Fin n → ℂ,
    (∀ i b, IsAlgebraic ℚ (N i b)) ∧ ∀ (Δ : CoreArithmeticNs1920 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  let M : CoreArithmeticNs1920 n AlgebraicNumbers := of fun b j => ⟨e (ε.symm j) b, mem_algebraicClosure_iff.2 (a _ _)⟩
  have u := (isUnit_iff_isUnit_det ((algebraMap AlgebraicNumbers ℂ).mapMatrix M)).1 (linearIndependent_cols_iff_isUnit.1
    (e.linearIndependent.comp _ ε.symm.injective))
  rw [← RingHom.map_det] at u
  refine ⟨fun i b => M⁻¹ (ε i) b, fun i b => mem_algebraicClosure_iff.1 (M⁻¹ (ε i) b).2, fun Δ a b => ?_⟩
  conv_lhs => rw [← mul_one Δ, ← map_one (algebraMap AlgebraicNumbers ℂ).mapMatrix, ← mul_nonsing_inv M (Ne.isUnit fun z => u.ne_zero
    (by rw [z, map_zero])), map_mul, ← mul_assoc, mul_apply, ← ε.sum_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun j => (Δ *ᵥ e j) a * _) (ε.symm_apply_apply i)
theorem val_lt_lem_226 {A : CoreArithmeticNs1920 n ℂ} {x : IsPolynomialRingsEqPred490 n ℂ} (h : ∀ a b, V.valuation (A a b) < 1) (k : ∀ a, x a ∈ V) (a) : V.valuation ((A *ᵥ x) a) < 1 :=
  V.valuation.map_sum_lt (s := .univ) (f := fun b => A a b * x b) one_ne_zero fun b _ => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_lt_of_le (h a b) ((V.valuation_le_one_iff _).2 (k b)))
theorem val_lt_of_det_lem {A P : CoreArithmeticNs1920 n ℂ} {l : Fin n → ℂ} {ω : ℂ} (u : P.det ≠ 0) (e : A * P = P * diagonal l)
    (h : ∀ b c, V.valuation (A b c - if b = c then ω else 0) < 1) (j) : V.valuation (l j - ω) < 1 := by
  obtain ⟨b, -, m⟩ := Finset.univ.exists_max_image (fun b => V.valuation (P b j)) ⟨j, Finset.mem_univ _⟩
  have z : P b j ≠ 0 := fun z => u (det_eq_zero_of_column_eq_zero j fun a => by simpa [z] using m a (Finset.mem_univ _))
  have := val_lt_lem_226 (A := of fun b c => A b c - if b = c then ω else 0) (x := fun a => P a j / P b j) h (fun a =>
    (V.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (m a (Finset.mem_univ _)) zero_le)) b
  have e := congrFun₂ e b j
  rw [mul_diagonal, mul_apply] at e
  convert this using 2
  simp [mulVec, dotProduct, sub_mul, ← mul_div_assoc, sub_div, ← Finset.sum_div, e, z]
variable (ρ : ArtinGaloisNs2632 D 𝔱)
theorem mvpoly_poly_weighted_homog_le_lem_2 (k) : ad D.L ℂ (Complex.I • mvpoly_poly_eq_lem_10 D.y₀) *ᵥ ρ.e k = (if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [ρ.matrix_linear_eq_lem_1488, sum_mem_lem_2116, sum_mulVec]
  simp only [ρ.wt, ← Finset.sum_smul]
  split_ifs with h
  · obtain ⟨j, h⟩ := h; simp [← h]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun z => h ⟨j, z⟩]
theorem cont_eq_lem_72 (k) : D.artinGaloisDef_152 D.y₀ *ᵥ ρ.e k = (-Complex.I * if k.1 ∈ Set.range ρ.J then 1 - (k.2.1 : ℂ) else 0) • ρ.e k := by
  rw [mul_smul, ← mvpoly_poly_weighted_homog_le_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_smul]; simp [PolynomialRingsNs280.artinGaloisDef_152]
theorem coreArithmeticDef_26 {k : Fin ρ.r × Fin 3} (h : k.1 ∉ Set.range ρ.J) : IsAbsIffPred30 D (ρ.e k) := fun y m => by
  obtain ⟨Ω, c, s⟩ := core_arithmetic_eq_lem_8082 (e := ρ.e) ρ.wt fun σ => if σ = k.1 then 1 else 0
  have q : Ω * Ω = Ω := matrix_eq_lem_776 ρ.e fun j => by rw [← mulVec_mulVec, s, mulVec_smul, s]; split_ifs <;> simp
  have matrix_linear_eq_lem_2250 : ∀ y ∈ D.X, D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := fun y m => matrix_linear_eq_lem_2648 (connectedComponentIn_subset _ _ m)
  have z : ∀ y ∈ D.X, (1 + Ω * D.artinGaloisDef_152 y ^ 2) * (Ω * D.artinGaloisDef_152 y) = 0 := fun y m => by
    rw [add_mul, one_mul, mul_assoc, ← mul_assoc _ Ω, ← ((show Commute Ω (D.artinGaloisDef_152 y) from c _).pow_right 2).eq, mul_assoc, ← pow_succ, matrix_linear_eq_lem_2250 y m,
      ← mul_assoc, q, mul_neg, add_neg_cancel]
  have matrix_linear_eq_lem_2184 : ∀ y ∈ D.X, (1 + Ω * D.artinGaloisDef_152 y ^ 2) * (1 + Ω * D.artinGaloisDef_152 y ^ 2) = 1 + Ω * D.artinGaloisDef_152 y ^ 2 := fun y m => by
    rw [mul_add, mul_one, add_eq_left]; nth_rw 2 [pow_two]; rw [← mul_assoc Ω, ← mul_assoc, z y m, zero_mul]
  let f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ := fun y => (1 + Ω * D.artinGaloisDef_152 y ^ 2).det
  have : det _ = det _ := isPreconnected_connectedComponentIn.constant_of_mapsTo (f := f)
    (Set.toFinite ({0, 1} : Set ℂ)).isDiscrete (Continuous.continuousOn (by unfold f PolynomialRingsNs280.artinGaloisDef_152 ad mvpoly_poly_eq_lem_10; fun_prop)) (fun y m =>
      IsIdempotentElem.iff_eq_zero_or_one.1 ((det_mul _ _).symm.trans (congrArg det (matrix_linear_eq_lem_2184 y m)))) m
    (mem_connectedComponentIn D.mem)
  have z₀ : Ω * D.artinGaloisDef_152 D.y₀ = 0 := matrix_eq_lem_776 ρ.e fun j => by
    rw [← mulVec_mulVec, cont_eq_lem_72, mulVec_smul, s, zero_mulVec]
    by_cases t : j.1 = k.1
    · rw [t, if_neg h, mul_zero, zero_smul]
    · rw [if_neg t, zero_smul, smul_zero]
  rw [pow_two (D.artinGaloisDef_152 D.y₀), ← mul_assoc, z₀, zero_mul, add_zero, det_one] at this
  have := ((isUnit_iff_isUnit_det _).2 (this ▸ isUnit_one)).mul_right_eq_zero.1 (z y m)
  rw [← one_smul ℂ (ρ.e k), ← if_pos (t := (1 : ℂ)) (e := 0) (rfl : k.1 = k.1), ← s, mulVec_mulVec, PolynomialRingsNs280.artinGaloisDef_152, ← c]
  exact (congrArg (· *ᵥ _) this).trans (zero_mulVec _)
theorem matrix_linear_eq_lem_6526 {g g' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2814 D.L g) (e : g * g' = 1) {σ} {l l' : ℂ} (h : g *ᵥ ρ.e (σ, 0) = l • ρ.e (σ, 0))
    (h' : g *ᵥ ρ.e (σ, 2) = l' • ρ.e (σ, 2)) : l * l' = 1 := by
  have z : ρ.e (σ, 0) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ρ.e (σ, 2) ≠ 0 := fun z => ρ.e.ne_zero (σ, 0) ((nondegenerate_of_det_ne_zero
    (det_ne_zero_lem_14 (R := ℂ) D.mem)).eq_zero_of_ortho fun w => (toLinearMap₂'_apply' _ _ w).symm.trans (LinearMap.congr_fun (ρ.e.ext
      (f₂ := 0) fun ⟨τ, t⟩ => by
      have := matrix_eq_lem_1636 (L := D.L) (ρ.e (σ, 1)) (ρ.e (σ, 0)) (ρ.e (τ, t))
      rw [ρ.wt, ρ.wt, smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero] at this
      rw [toLinearMap₂'_apply']
      refine this.elim (fun q => ?_) id
      obtain rfl | r := eq_or_ne σ τ
      · fin_cases t
        · norm_num at q
        · norm_num at q
        · exact z
      · simp [r] at q) w))
  have := congrArg (fun K => ρ.e (σ, 0) ⬝ᵥ K *ᵥ ρ.e (σ, 2)) (a.matrix_linear_mem_lem_2370 e)
  simp only [← mulVec_mulVec] at this
  rw [dotProduct_mulVec _ gᵀ, vecMul_transpose, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul] at this
  exact (mul_eq_right₀ z).1 this
theorem fin {U g g' : CoreArithmeticNs1920 D.n ℂ} {l : Fin ρ.r → ℂ} {ω : ℂ} (ev : ∀ k a, ρ.e k a ∈ V) (c : ∀ a b, V.valuation ((U - g) a b) < 1)
    (a : MatrixLinearNs2814 D.L g) (e : g * g' = 1) (f : ∀ σ, g *ᵥ ρ.e (σ, 1) = ρ.e (σ, 1)) (h : ∀ σ, g *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0))
    (w : ∀ j, V.valuation (l (ρ.J j) - ω) < 1) (abelianHeightsDef_260 : V.valuation ω = 1)
    (o : ∀ x, (∀ a, x a ∈ V) → IsAbsIffPred30 D x → ∀ a, V.valuation (((1 - U) *ᵥ x) a) < 1) (k b) :
    V.valuation (((U - (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) *ᵥ ρ.e k) b) < 1 := by
  have q : ∀ t : ℂ, D.artinGaloisDef_152 D.y₀ *ᵥ ρ.e k = (-Complex.I * t) • ρ.e k → (1 + (ω - 1) • D.pm D.y₀ + (ω⁻¹ - 1) • D.mvpoly_poly_coeff_ne_zero_lem D.y₀) *ᵥ ρ.e k =
      (1 + (ω - 1) * (t ^ 2 + t) / 2 + (ω⁻¹ - 1) * (t ^ 2 - t) / 2) • ρ.e k := fun t s => by
    simp only [PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, add_mulVec, sub_mulVec, smul_mulVec, neg_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, s, mulVec_smul]
    match_scalars
    linear_combination (-((ω - 1) * (t ^ 2 + t) + (ω⁻¹ - 1) * (t ^ 2 - t)) / 2) * Complex.I_mul_I
  rw [sub_mulVec, q _ (cont_eq_lem_72 ρ k)]
  split_ifs with r
  · obtain ⟨l', s⟩ := core_arithmetic_eq_lem_7054 (e := ρ.e) ρ.wt a f k
    rw [← sub_add_sub_cancel _ (g *ᵥ ρ.e k), ← sub_mulVec, s, ← sub_smul]
    refine V.valuation.map_add_lt (val_lt_lem_226 c (ev k) b) ((map_mul _ _ _).trans_lt
      (mul_lt_one_of_lt_of_le ?_ ((V.valuation_le_one_iff _).2 (ev k b))))
    obtain ⟨_, t⟩ := k
    obtain ⟨j, rfl⟩ := r
    have y := fun t => smul_left_injective ℂ (ρ.e.ne_zero (ρ.J j, t))
    fin_cases t
    · convert w j using 2
      rw [y _ (s.symm.trans (h _))]; simp; ring
    · rw [y _ (s.symm.trans ((f _).trans (one_smul ℂ _).symm))]; simp
    · have z := (V.valuation.map_eq_of_sub_lt (abelianHeightsDef_260 ▸ w j)).trans abelianHeightsDef_260
      have z' := V.valuation.ne_zero_iff.1 (z ▸ one_ne_zero)
      have h_step_hyp_54474 := V.valuation.ne_zero_iff.1 (abelianHeightsDef_260 ▸ one_ne_zero)
      convert (show V.valuation (-(l (ρ.J j) - ω) / (l (ρ.J j) * ω)) < 1 by
        rw [map_div₀, map_mul, z, abelianHeightsDef_260, Valuation.map_neg, mul_one, div_one]; exact w j) using 2
      rw [eq_inv_of_mul_eq_one_right (matrix_linear_eq_lem_6526 ρ a e (h _) s)]; norm_num; field_simp
  · have := o _ (ev k) (coreArithmeticDef_26 ρ r) b
    rw [sub_mulVec, one_mulVec, Pi.sub_apply, Valuation.map_sub_swap] at this
    simpa using this

end PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
