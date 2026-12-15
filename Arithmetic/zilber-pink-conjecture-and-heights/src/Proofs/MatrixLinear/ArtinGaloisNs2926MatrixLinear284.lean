import Proofs.CombinatoricsGraph.ArtinGaloisNs2926CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)

theorem matrix_linear_prop_lem_284 {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H k k' : 𝔸} (h : H * H * H = H) (e : k' * k = 1)
    (r : H * (k * H * k') - k * H * k' * H = H - k * H * k') : L.CoreArithmeticNs2718 H k ∧ L.CoreArithmeticNs2718 H k' := by
  obtain ⟨a, b⟩ := convexMeasureDef_370 h r
  obtain ⟨a', b'⟩ := convexMeasureDef_370 (core_arithmetic_eq_lem_24374 e h) (matrix_linear_eq_lem_2540 r)
  rw [core_arithmetic_eq_lem_15668 e] at a a'
  rw [core_arithmetic_eq_lem_17558 e] at b b'
  generalize hq : coreArithmeticDef_1290 H = q at *
  generalize hr : coreArithmeticDef_2384 H = s at *
  simp only [L.CoreArithmeticNs2718, hq, hr]
  exact ⟨⟨by linear_combination (norm := noncomm_ring) q * k * q * e - a * k,
    by linear_combination (norm := noncomm_ring) s * k * s * e - k * s * e - b' * k⟩,
    by linear_combination (norm := noncomm_ring) e * q * k' * q - e * q * k' - k' * a',
    by linear_combination (norm := noncomm_ring) e * s * k' * s - k' * b⟩
def ArtinGaloisJoinNs {n : ℕ} (L : MatrixMatrixSumStruct n) {A : Type} [CommRing A] (t : A) (q a : CoreArithmeticNs1920 n A) (ξ : IsPolynomialRingsEqPred490 n A) : A :=
  (q * (1 + ad L A (-ξ) + t • ad L A (-ξ) ^ 2) * a * q + (1 - q) * a * (1 - q)).det
theorem matrix_linear_eq_lem_10494 {n : ℕ} (L : MatrixMatrixSumStruct n) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t q a ξ) :
    f (ArtinGaloisJoinNs L t q a ξ) = ArtinGaloisJoinNs L (f t) (q.map f) (a.map f) (f ∘ ξ) := by
  have e : ∀ X : CoreArithmeticNs1920 n A, f.mapMatrix (t • X) = f t • f.mapMatrix X := fun X => Matrix.ext fun i j => map_mul f _ _
  simp only [ArtinGaloisJoinNs, f.map_det, map_add, map_mul, map_sub, map_one, e, map_pow, matrix_linear_eq_lem_11984, map_neg]
  simp only [RingHom.mapMatrix_apply, matrix_sum_eq_lem_132]
theorem matrix_linear_prop_lem_1696 {n : ℕ} {L : MatrixMatrixSumStruct n} {A : Type} [CommRing A] {S : Subring A} {t : A} {ξ} (h : t ∈ S) (x : mvpolyPolyDef_780 S ξ) :
    MatrixLinearNs36 S (1 + ad L A ξ + t • ad L A ξ ^ 2) := (MatrixLinearNs36.mvpoly_poly_eq_lem.add (.ad x)).add (pow_two (ad L A ξ) ▸ ((MatrixLinearNs36.ad x).mul (.ad x)).smul h)

variable {D : PolynomialRingsNs280} {c : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n} {p d d' d'' : ℕ} {v : CoreArithmeticNs226 p} {g g' δ : CoreArithmeticNs1920 D.n ℚ} {ξ val_fld_48 : IsPolynomialRingsEqPred490 D.n ℂ}
variable (c) in
def IsMvpolyPolyMvpolyLePred2 (g : CoreArithmeticNs1920 D.n ℚ) : IsPolynomialRingsEqPred490 D.n ℂ := D.co c (mvpoly_poly_eq_lem_4 g c)
theorem IsCoreArithmeticLtPred24 (m : c ∈ D.X) : CoreArithmeticNs158 D.L (mvpoly_poly_eq_lem_10 c) := core_arithmetic_eq_lem_23454 (connectedComponentIn_subset _ _ m)
theorem core_arithmetic_le_lem_5074 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) *ᵥ ξ = ξ := by
  conv_lhs => rw [← h, mulVec_mulVec, core_arithmetic_eq_lem_25652, core_arithmetic_eq_lem_1734 (IsCoreArithmeticLtPred24 m), ← core_arithmetic_eq_lem_25652, h]
theorem convexMeasureDef_696 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((core_arithmetic_mem_lem_478 D).2.2 c m).2.1 ξ h
theorem core_arithmetic_eq_zero_lem_140 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) : D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, matrix_linear_eq_lem_11984]; exact core_arithmetic_eq_lem_2490 (convexMeasureDef_696 m h)
theorem matrix_linear_eq_lem_9142 (m : c ∈ D.X) (h : D.pm c *ᵥ ξ = ξ) (h' : D.pm c *ᵥ val_fld_48 = val_fld_48) : D.e2 (ξ + val_fld_48) = D.e2 ξ * D.e2 val_fld_48 := by
  have k := congrArg (· *ᵥ val_fld_48) (core_arithmetic_eq_lem_17396 (L := D.L) (mvpoly_poly_eq_lem_10 c) ξ)
  simp only [sub_mulVec, ← mulVec_mulVec, core_arithmetic_le_lem_5074 m h, core_arithmetic_le_lem_5074 m h', eq_sub_iff_add_eq] at k
  have u := congrArg (· *ᵥ ad D.L ℂ ξ *ᵥ val_fld_48) (IsCoreArithmeticLtPred24 m)
  simp only [← mulVec_mulVec, ← k, mulVec_add] at u
  have z : ad D.L ℂ ξ *ᵥ val_fld_48 = 0 := by linear_combination (norm := module) (6 : ℂ)⁻¹ • u
  have s := matrix_linear_eq_lem_4996 (L := D.L) ξ val_fld_48
  rw [z, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at s
  have a := convexMeasureDef_696 (ξ := ξ + val_fld_48) m (by rw [mulVec_add, h, h'])
  have b := convexMeasureDef_696 (ξ := ξ - val_fld_48) m (by rw [mulVec_sub, h, h'])
  have a1 := convexMeasureDef_696 m h
  have mvpoly_poly_eq_lem_1986 := convexMeasureDef_696 m h'
  rw [matrix_linear_eq_lem_7480] at a
  rw [matrix_linear_eq_lem_7996] at b
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, matrix_linear_eq_lem_7480]
  generalize ad D.L ℂ ξ = A at *
  generalize ad D.L ℂ val_fld_48 = B at *
  have t1 : (6 : ℤ) • (A * B * B) = 0 := by
    linear_combination (norm := noncomm_ring) a + b - 2 * a1 + 4 * s * B + 2 * B * s
  have t2 : (6 : ℤ) • (A * A * B) = 0 := by
    linear_combination (norm := noncomm_ring) a - b - 2 * mvpoly_poly_eq_lem_1986 + 4 * A * s + 2 * s * A
  exact core_arithmetic_eq_lem_11994 s (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t1) (by linear_combination (norm := module) (6 : ℂ)⁻¹ • t2)
theorem polynomial_rings_eq_lem_2166 (ch : N.PolynomialRingsMapsNs) (m : c ∈ D.X) (h : ArtinGaloisNs3002 D D d g) : D.pm c *ᵥ IsMvpolyPolyMvpolyLePred2 c g = IsMvpolyPolyMvpolyLePred2 c g ∧
    (L.CoreArithmeticNs2718 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c)) (coeff_deg_sum_mem_lem g⁻¹ * D.e2 (IsMvpolyPolyMvpolyLePred2 c g)) ∧ L.CoreArithmeticNs2718 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c)) (D.e2 (-IsMvpolyPolyMvpolyLePred2 c g) * coeff_deg_sum_mem_lem g)) ∧
    (D.pm c * coeff_deg_sum_mem_lem g⁻¹) *ᵥ IsMvpolyPolyMvpolyLePred2 c g = (D.pm c * coeff_deg_sum_mem_lem g⁻¹) *ᵥ (Complex.I • mvpoly_poly_eq_lem_10 c) ∧ ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem g⁻¹) 0 ≠ 0 := by
  obtain ⟨a, ⟨-, b⟩, e, -⟩ := ((ch D).1 c m).2 (mvpoly_poly_eq_lem_4 g c) (h.2.1.2 c m)
  change D.pm c *ᵥ IsMvpolyPolyMvpolyLePred2 c g = IsMvpolyPolyMvpolyLePred2 c g at a
  rw [core_arithmetic_iff_lem_1020, matrix_prime_coprime_eq_lem] at b
  rw [core_arithmetic_eq_lem_25652 D (mvpoly_poly_eq_lem_4 g c), matrix_prime_coprime_eq_lem, (combinatorics_graph_eq_lem_2026 h).IsPolyCoeffNatDegNeZeroPred (matrix_linear_eq_lem_3484 h), core_arithmetic_eq_lem_15668 (matrix_eq_lem_1966 h), ← core_arithmetic_eq_lem_25652] at e
  have u := (combinatorics_graph_eq_lem_2026 (core_arithmetic_eq_lem_25606 h)).up (matrix_eq_lem_1966 h) b
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, matrix_eq_lem_1966 h, one_mulVec] at u
  have i : coeff_deg_sum_mem_lem g⁻¹ * D.e2 (IsMvpolyPolyMvpolyLePred2 c g) * (D.e2 (-IsMvpolyPolyMvpolyLePred2 c g) * coeff_deg_sum_mem_lem g) = 1 := by
    rw [mul_assoc, ← mul_assoc (D.e2 _), core_arithmetic_eq_zero_lem_140 m a, one_mul, matrix_eq_lem_1966 h]
  have r := u.rel (IsCoreArithmeticLtPred24 m)
  rw [show IsPolyCoeffNatDegNeZeroPred D.L ((coeff_deg_sum_mem_lem g⁻¹ * D.e2 (D.co c (mvpoly_poly_eq_lem_4 g c))) *ᵥ mvpoly_poly_eq_lem_10 c) = _ from ((combinatorics_graph_eq_lem_2026 (core_arithmetic_eq_lem_25606 h)).mul (core_arithmetic_eq_lem_6198 (convexMeasureDef_696 m a))).IsPolyCoeffNatDegNeZeroPred i _] at r
  have k := matrix_linear_prop_lem_284 (IsCoreArithmeticLtPred24 m) (mul_eq_one_comm.1 i) r
  refine ⟨a, k, ?_, fun z => e ?_⟩
  · have s := congrArg (· *ᵥ mvpoly_poly_eq_lem_10 c) k.1.1
    have w := core_arithmetic_le_lem_5074 m a
    rw [IsPolyCoeffNatDegNeZeroPred, smul_mulVec, matrix_eq_lem_1910] at w
    have w' : ad D.L ℂ (IsMvpolyPolyMvpolyLePred2 c g) *ᵥ mvpoly_poly_eq_lem_10 c = Complex.I • IsMvpolyPolyMvpolyLePred2 c g := by
      conv_rhs => rw [← w, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have z : D.pm c *ᵥ mvpoly_poly_eq_lem_10 c = 0 := by simp [core_arithmetic_eq_lem_25652, coreArithmeticDef_1290, IsPolyCoeffNatDegNeZeroPred, smul_mulVec, add_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986]
    simp only [← mulVec_mulVec, sub_mulVec, z, sub_zero, one_mulVec, PolynomialRingsNs280.e2, add_mulVec, smul_mulVec, pow_two, w', mulVec_smul,
      matrix_linear_eq_zero_lem_986, smul_zero, add_zero, zero_mulVec, mulVec_add, ← core_arithmetic_eq_lem_25652] at s ⊢
    rw [eq_neg_of_add_eq_zero_left s, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  · have := congrArg ((coeff_deg_sum_mem_lem g).det * ·) z
    simp only [ArtinGaloisJoinNs, neg_zero, sum_eq_zero_lem_176, ← det_mul, mul_zero] at this
    rw [← this]
    refine congrArg _ ?_
    simp only [pow_two, mul_zero, smul_zero, add_zero, mul_one]
    linear_combination (norm := noncomm_ring) -(matrix_linear_eq_lem_3484 h * (1 - D.pm c))
theorem solve (hp : p.Prime) {T Y q : CoreArithmeticNs1920 D.n ℂ} (t : MatrixLinearNs36 (ArtinGaloisNs912 v) T) (y : MatrixLinearNs36 (ArtinGaloisNs912 v) Y) (r : MatrixLinearNs36 (ArtinGaloisNs912 v) q) (h : mvpolyPolyDef_780 (ArtinGaloisNs912 v) val_fld_48)
    (a : q *ᵥ ξ = ξ) (e : T *ᵥ ξ = T *ᵥ val_fld_48) (n : ¬ v.V.valuation (T * q + Y * (1 - q)).det < 1) : mvpolyPolyDef_780 (ArtinGaloisNs912 v) ξ := by
  have i := (t.mul r).add (y.mul (MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r))
  have u := (witt_subspace_le_of_fin_place_ideal_lem_2 (prime_val_exists_lem_2 i.det)).eq_of_not_lt n
  refine i.IsSubmoduleMatrixMatrixIffPred (combinatorics_graph_ne_zero_of_prime_val_lem hp i.det u) (inv_mul_cancel₀ fun z => by simp [z] at u) ?_
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, a, one_mulVec, sub_self, mulVec_zero, add_zero, e]
  exact t.suppCoeffDef h
theorem IsTensorLiouvilleLtPred (ch : N.PolynomialRingsMapsNs) (m : c ∈ D.X) (hp : p.Prime) (h : ArtinGaloisNs3002 D D d g) (h' : ArtinGaloisNs3002 D D d' g') (r : MatrixLinearNs36 (ArtinGaloisNs912 v) (D.pm c))
    (i : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (Complex.I • mvpoly_poly_eq_lem_10 c)) (t : 2⁻¹ ∈ ArtinGaloisNs912 v) (a : MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem g')) (x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (g' * g)))
    (n : ¬ v.V.valuation (ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem g') (IsMvpolyPolyMvpolyLePred2 c (g' * g))) < 1) : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c g) := by
  obtain ⟨b, -, e, -⟩ := polynomial_rings_eq_lem_2166 ch m h
  have k := (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 h' h)).2.1.2.1
  refine solve hp ((r.mul (matrix_linear_prop_lem_1696 t fun i => neg_mem (x i))).mul a) ((MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r).mul a) r i b ?_ n
  rw [← core_arithmetic_eq_lem_25652, matrix_eq_lem_2252] at k
  have : D.pm c * D.e2 (-IsMvpolyPolyMvpolyLePred2 c (g' * g)) * coeff_deg_sum_mem_lem g' = D.pm c * D.e2 (-IsMvpolyPolyMvpolyLePred2 c (g' * g)) * coeff_deg_sum_mem_lem g' * coeff_deg_sum_mem_lem g * (D.pm c * coeff_deg_sum_mem_lem g⁻¹) := by
    linear_combination (norm := noncomm_ring) k * coeff_deg_sum_mem_lem g⁻¹ - D.pm c * D.e2 (-IsMvpolyPolyMvpolyLePred2 c (g' * g)) * coeff_deg_sum_mem_lem g' * matrix_linear_eq_lem_3484 h
  change (D.pm c * D.e2 (-IsMvpolyPolyMvpolyLePred2 c (g' * g)) * coeff_deg_sum_mem_lem g') *ᵥ _ = (D.pm c * D.e2 (-IsMvpolyPolyMvpolyLePred2 c (g' * g)) * coeff_deg_sum_mem_lem g') *ᵥ _
  rw [this, ← mulVec_mulVec, e, mulVec_mulVec]
theorem statement_type_bridge (ch : N.PolynomialRingsMapsNs) (m : c ∈ D.X) {S : Subring ℂ} (h : ArtinGaloisNs3002 D D d g) (h' : ArtinGaloisNs3002 D D d' g') (u : ArtinGaloisNs3002 D D d'' δ) (t : 2⁻¹ ∈ S)
    (k : ∀ k, MatrixLinearNs36 S k → L.CoreArithmeticNs2718 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c)) k → MatrixLinearNs36 S (coeff_deg_sum_mem_lem δ⁻¹ * k * coeff_deg_sum_mem_lem δ)) (a : MatrixLinearNs36 S (coeff_deg_sum_mem_lem g⁻¹)) (a' : MatrixLinearNs36 S (coeff_deg_sum_mem_lem g'))
    (x : mvpolyPolyDef_780 S (IsMvpolyPolyMvpolyLePred2 c g)) (x' : mvpolyPolyDef_780 S (IsMvpolyPolyMvpolyLePred2 c g')) (z : mvpolyPolyDef_780 S (coeff_deg_sum_mem_lem δ⁻¹ *ᵥ (-IsMvpolyPolyMvpolyLePred2 c g + IsMvpolyPolyMvpolyLePred2 c g'))) : MatrixLinearNs36 S (coeff_deg_sum_mem_lem (δ⁻¹ * (g⁻¹ * g') * δ)) := by
  obtain ⟨b, ⟨e, -⟩, -⟩ := polynomial_rings_eq_lem_2166 ch m h
  obtain ⟨b', ⟨-, e'⟩, -⟩ := polynomial_rings_eq_lem_2166 ch m h'
  have := ((k _ (a.mul (matrix_linear_prop_lem_1696 t x)) e).mul (matrix_linear_prop_lem_1696 (L := D.L) t z)).mul (k _ ((matrix_linear_prop_lem_1696 t fun i => neg_mem (x' i)).mul a') e')
  have s : D.e2 (coeff_deg_sum_mem_lem δ⁻¹ *ᵥ (-IsMvpolyPolyMvpolyLePred2 c g + IsMvpolyPolyMvpolyLePred2 c g')) = coeff_deg_sum_mem_lem δ⁻¹ * (D.e2 (-IsMvpolyPolyMvpolyLePred2 c g) * D.e2 (IsMvpolyPolyMvpolyLePred2 c g')) * coeff_deg_sum_mem_lem δ := by
    rw [← matrix_linear_eq_lem_9142 m (by rw [mulVec_neg, b]) b', PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, (combinatorics_graph_eq_lem_2026 (core_arithmetic_eq_lem_25606 u)).matrix_linear_eq_lem_11628 (matrix_eq_lem_1966 u)]
    simp only [mul_add, add_mul, mul_one, matrix_eq_lem_1966 u, pow_two, mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (coeff_deg_sum_mem_lem δ), matrix_linear_eq_lem_3484 u, one_mul]
  change MatrixLinearNs36 S (coeff_deg_sum_mem_lem δ⁻¹ * (coeff_deg_sum_mem_lem g⁻¹ * D.e2 _) * coeff_deg_sum_mem_lem δ * D.e2 _ * (coeff_deg_sum_mem_lem δ⁻¹ * (D.e2 (-IsMvpolyPolyMvpolyLePred2 c g') * coeff_deg_sum_mem_lem g') * coeff_deg_sum_mem_lem δ)) at this
  have l : ∀ {A B : CoreArithmeticNs1920 D.n ℂ}, A * B = 1 → ∀ X : CoreArithmeticNs1920 D.n ℂ, A * (B * X) = X := fun e X => by rw [← mul_assoc, e, one_mul]
  simpa only [s, matrix_eq_lem_2252, mul_assoc, l (matrix_linear_eq_lem_3484 u), l (core_arithmetic_eq_zero_lem_140 m b), l (core_arithmetic_eq_zero_lem_140 m b')] using this

theorem split (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (b : ContainsSpecialLinear D c 𝔱) : ∃ (E E' : CoreArithmeticNs1920 D.n ℂ) (w : Fin D.n → ℤ), E' * E = 1 ∧ MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E ∧
    MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E' ∧ (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) = E * diagonal (fun i => (w i : ℂ)) * E' ∧
    ∀ p (v : CoreArithmeticNs226 p) δ, SchemesCurvesNs588 v c 𝔱 δ → ∃ l : _ → ℂ, coeff_deg_sum_mem_lem δ = E * diagonal l * E' ∧ ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i := by
  obtain ⟨-, -, e, al, k⟩ := matrix_linear_iff_lem_120 D c 𝔱 b
  let E : CoreArithmeticNs1920 D.n ℂ := of fun i j => e j i
  have i : e.toMatrix (Pi.basisFun ℂ _) * E = 1 := e.toMatrix_mul_toMatrix_flip (Pi.basisFun ℂ _)
  have i' := mul_eq_one_comm.1 i
  have dg : ∀ (X : CoreArithmeticNs1920 D.n ℂ) (l : _ → ℂ), (∀ i, X *ᵥ e i = l i • e i) → X = E * diagonal l * e.toMatrix (Pi.basisFun ℂ _) := fun X l h => by
    rw [show E * diagonal l = X * E from Matrix.ext fun a j => (mul_diagonal ..).trans ((mul_comm _ _).trans (congrFun (h j) a).symm),
      mul_assoc, i', mul_one]
  have q : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring E := fun i j => mem_algebraicClosure_iff.2 (al j i)
  have wt : ∀ i, ∃ w : ℤ, (w = -1 ∨ w = 0 ∨ w = 1) ∧ IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) *ᵥ e i = (w : ℂ) • e i := fun i => by
    obtain ⟨l, h⟩ := (k i).1 (Complex.I • mvpoly_poly_eq_lem_10 c) (Submodule.smul_mem _ _ (convex_measure_iff_lem_52.2 fun φ =>
      matrix_linear_iff_lem_1258.1 b.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    rw [matrix_linear_eq_zero_lem_1314, ← IsPolyCoeffNatDegNeZeroPred] at h
    have u := congrArg (· *ᵥ e i) (IsCoreArithmeticLtPred24 b.1.1)
    simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul] at u
    have : (l - -1) * (l * (l - 1)) = 0 := by linear_combination smul_left_injective ℂ (e.ne_zero i) u
    simp only [mul_eq_zero, sub_eq_zero] at this
    rcases this with rfl | rfl | rfl
    exacts [⟨-1, by simp, by simpa using h⟩, ⟨0, by simp, by simpa using h⟩, ⟨1, by simp, by simpa using h⟩]
  choose w abelianHeightsDef_260 complexAnalyticDef_38 using wt
  refine ⟨E, _, w, i, q, fun a j => q.IsSubmoduleMatrixMatrixIffPred (x := fun a => e.toMatrix (Pi.basisFun ℂ _) a j) (AlgebraicNumbers.inv_mem q.det)
    (inv_mul_cancel₀ (det_ne_zero_of_left_inverse i)) (fun a => ?_) a, abelianHeightsDef_260, dg _ _ complexAnalyticDef_38, fun p v δ ⟨⟨_, h⟩, f, _, t⟩ => ?_⟩
  · exact (i' ▸ MatrixLinearNs36.mvpoly_poly_eq_lem : MatrixLinearNs36 _ (E * _)) a j
  choose l h' using fun i => (k i).2 _ (combinatorics_graph_eq_lem_2026 h) fun x m => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_prime_coprime_eq_lem δ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 ((matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f a m))))) m
  exact ⟨l, dg _ _ h', fun i => t _ _ _ (e.ne_zero i) (by rw [matrix_linear_eq_zero_lem_1314]; exact complexAnalyticDef_38 i) (h' i)⟩
section
variable {E E' : CoreArithmeticNs1920 D.n ℂ} {w : Fin D.n → ℤ} (i : E' * E = 1) (abelianHeightsDef_260 : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
  (e : IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 c) = E * diagonal (fun i => (w i : ℂ)) * E')
include i abelianHeightsDef_260 e
theorem computable_abs_exists_lem (m : c ∈ D.X) : ∃ (k : ℕ) (ε : Fin k → Fin D.n), k ≤ matrixLinearDef_510 D.L D.y₀ ∧ E.submatrix id ε * E'.submatrix ε id = D.pm c := by
  let ε := (Fintype.equivFin {i // w i = 1}).symm
  have q : E.submatrix id (ε ·) * E'.submatrix (ε ·) id = D.pm c := by
    rw [core_arithmetic_eq_lem_25652, e, core_arithmetic_eq_lem_15668 i, coreArithmeticDef_1290, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul]
    ext a b
    simp only [mul_apply (N := E'), mul_apply (N := submatrix _ _ _), mul_diagonal, submatrix_apply, id]
    rw [ε.sum_comp fun s => E a s * E' s b, ← Finset.sum_subtype (Finset.univ.filter (w · = 1)) (by simp) fun s => E a s * E' s b,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases abelianHeightsDef_260 s with r | r | r <;> norm_num [r]
  refine ⟨_, _, ?_, q⟩
  have n : ∀ y ∈ D.X, D.ArtinGaloisNs1668 ⊤ y := fun y a => ⟨a, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  have r : (D.pm c).rank ≤ matrixLinearDef_510 D.L D.y₀ := by
    refine ((Submodule.finrank_mono (le_inf (fun _ _ => convex_measure_iff_lem_52.2 fun _ => Submodule.mem_top) le_rfl)).trans_eq (finrank_eq_lem_104 (n c m))).trans
      ((finrank_le_lem_46 (n _ (mem_connectedComponentIn D.mem)) m).trans (Nat.div_le_div_right (Submodule.finrank_mono inf_le_right)))
  have o : E'.submatrix (ε ·) id * E.submatrix id (ε ·) = 1 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, i]
    exact submatrix_one _ (Subtype.val_injective.comp ε.injective)
  refine le_trans ?_ ((rank_mul_le_left _ (E.submatrix id (ε ·))).trans ((rank_mul_le_right (E'.submatrix (ε ·) id) _).trans r))
  rw [← q, ← Matrix.mul_assoc, o, Matrix.one_mul, o, rank_one, Fintype.card_fin]
omit e in
theorem conj {H : CoreArithmeticNs1920 D.n ℂ} (e : H = E * diagonal (fun i => (w i : ℂ)) * E') (hp : p.Prime) (a : MatrixLinearNs36 v.V.toSubring E) (a' : MatrixLinearNs36 v.V.toSubring E') (h : ArtinGaloisNs3002 D D d δ) {l : _ → ℂ}
    (f : coeff_deg_sum_mem_lem δ = E * diagonal l * E') (u : ∀ i, v.V.valuation (l i) = v.V.valuation p ^ w i) :
    MatrixLinearNs36 v.V.toSubring ((p : ℂ) • coeff_deg_sum_mem_lem δ) ∧ MatrixLinearNs36 v.V.toSubring ((p : ℂ) • coeff_deg_sum_mem_lem δ⁻¹) ∧
      ∀ k, MatrixLinearNs36 v.V.toSubring k → L.CoreArithmeticNs2718 H k → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem δ⁻¹ * k * coeff_deg_sum_mem_lem δ) := by
  have p0 : v.V.valuation p ≠ 0 := by simp [hp.ne_zero]
  have z : ∀ {x : ℂ} (k : ℤ), 0 ≤ k → v.V.valuation x = v.V.valuation p ^ k → x ∈ v.V := fun k o s =>
    val_lt_lem_176 (s.trans_le (zpow_le_one₀ (zero_lt_iff.2 p0) v.lt.le o))
  have f' : coeff_deg_sum_mem_lem δ⁻¹ = E * diagonal (fun i => (l i)⁻¹) * E' := left_inv_eq_right_inv (matrix_eq_lem_1966 h) (by
    rw [f, mul_assoc, mul_assoc E (diagonal fun i => (l i)⁻¹), ← mul_assoc E', i, one_mul, mul_assoc, ← mul_assoc (diagonal l), diagonal_mul_diagonal,
      show (fun i => l i * (l i)⁻¹) = fun _ => 1 from funext fun i => mul_inv_cancel₀ fun o => zpow_ne_zero _ p0 (by rw [← u, o, map_zero]),
      diagonal_one, one_mul, mul_eq_one_comm.1 i])
  have dg : ∀ l : Fin D.n → ℂ, (∀ i, p * l i ∈ v.V) → MatrixLinearNs36 v.V.toSubring ((p : ℂ) • (E * diagonal l * E')) := fun l s => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    refine (a.mul fun x y => ?_).mul a'
    rw [diagonal_apply]; split_ifs; exacts [s x, zero_mem _]
  refine ⟨f ▸ dg _ fun x => z (1 + w x) (by have := abelianHeightsDef_260 x; omega) (by rw [map_mul, u, zpow_one_add₀ p0]),
    f' ▸ dg _ fun x => z (1 + -w x) (by have := abelianHeightsDef_260 x; omega) (by rw [map_mul, map_inv₀, u, zpow_one_add₀ p0, _root_.zpow_neg]), fun k s t => ?_⟩
  rw [e, core_arithmetic_iff_lem_328 i (mul_eq_one_comm.1 i), L.CoreArithmeticNs2718, coreArithmeticDef_1290, coreArithmeticDef_2384, diagonal_mul_diagonal, diagonal_add, diagonal_sub, ← diagonal_smul,
    ← diagonal_smul, ← diagonal_one, diagonal_sub, diagonal_sub] at t
  rw [show coeff_deg_sum_mem_lem δ⁻¹ * k * coeff_deg_sum_mem_lem δ = E * (diagonal (fun i => (l i)⁻¹) * (E' * k * E) * diagonal l) * E' by simp only [f, f', mul_assoc]]
  refine (a.mul fun x y => ?_).mul a'
  rw [mul_diagonal, diagonal_mul, mul_right_comm]
  by_cases o : w x ≤ w y
  · exact mul_mem (z (-w x + w y) (by omega) (by rw [map_mul, map_inv₀, u, u, zpow_add₀ p0, _root_.zpow_neg])) ((a'.mul s).mul a x y)
  have t1 := congrFun₂ t.1 x y
  have t2 := congrFun₂ t.2 x y
  rw [mul_diagonal, diagonal_mul] at t1 t2
  rw [show (E' * k * E) x y = 0 by
    rcases abelianHeightsDef_260 x with r | r | r <;> rcases abelianHeightsDef_260 y with r' | r' | r' <;> first | omega | simpa [r, r'] using t1 | simpa [r, r'] using t2, mul_zero]
  exact zero_mem _
end

theorem matrix_linear_mem_lem_1612 {n : ℕ} {L : MatrixMatrixSumStruct n} {A : Type} [CommRing A] {S : Subring A} {t : A} {q a ξ} (h : t ∈ S) (r : MatrixLinearNs36 S q) (b : MatrixLinearNs36 S a)
    (x : mvpolyPolyDef_780 S ξ) : ArtinGaloisJoinNs L t q a ξ ∈ S :=
  ((((r.mul (matrix_linear_prop_lem_1696 h fun i => neg_mem (x i))).mul b).mul r).add (((MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r).mul b).mul (MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r))).det
theorem abelianHeightsDef_4 (ch : N.PolynomialRingsMapsNs) (m : c ∈ D.X) (hp : p.Prime) {J : Type} [Fintype J] {a : J → CoreArithmeticNs1920 D.n ℚ} (ha : ∀ j, ∃ d, ArtinGaloisNs3002 D D d (a j))
    {t : J → ℚ} (h : ArtinGaloisNs3002 D D d g) (e : ∀ f : _ → _ × _, ∏ i : Fin D.n, g (f i).1 (f i).2 = ∑ j, t j * ∏ i, a j (f i).1 (f i).2)
    (l : ∀ j, (t j : ℂ) ∈ v.V) (r : MatrixLinearNs36 (ArtinGaloisNs912 v) (D.pm c)) (i : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (Complex.I • mvpoly_poly_eq_lem_10 c)) (mvpoly_poly_tot_deg_exists_lem_18 : ∀ j, MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a j)))
    (polynomial_rings_eq_lem_3886 : MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem g⁻¹)) : ∃ j, mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c ((a j)⁻¹ * g)) := by_contra fun n => by
  obtain ⟨κ, k⟩ := det_sum_prod_eq_lem_2 (D.pm c * coeff_deg_sum_mem_lem g⁻¹) (D.pm c) ((1 - D.pm c) * coeff_deg_sum_mem_lem g⁻¹) (1 - D.pm c)
  have s := v.V.valuation.map_sum_lt one_ne_zero (s := .univ) fun j _ => matrix_linear_le_lem_2338 (l j) (by_contra fun o => n ⟨j, by
    obtain ⟨_, hj⟩ := ha j
    obtain ⟨b, -, e, -⟩ := polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 hj) h)
    rw [Matrix.mul_inv_rev, combinatorics_graph_eq_lem_4208 hj, matrix_eq_lem_2252, ← mul_assoc] at e
    exact solve hp ((r.mul polynomial_rings_eq_lem_3886).mul (mvpoly_poly_tot_deg_exists_lem_18 j)) (((MatrixLinearNs36.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 r).mul polynomial_rings_eq_lem_3886).mul (mvpoly_poly_tot_deg_exists_lem_18 j)) r i b e o⟩ :
      v.V.valuation (D.pm c * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem (a j) * D.pm c + (1 - D.pm c) * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem (a j) * (1 - D.pm c)).det < 1)
  have o := k (coeff_deg_sum_mem_lem g)
  rw [mul_assoc _ _ (coeff_deg_sum_mem_lem g), mul_assoc _ _ (coeff_deg_sum_mem_lem g), matrix_eq_lem_1966 h, show D.pm c * 1 * D.pm c + (1 - D.pm c) * 1 * (1 - D.pm c) = 1 by
    linear_combination (norm := noncomm_ring) 2 * (complex_analytic_iff_lem_64 m).1, det_one] at o
  refine s.ne (Eq.trans (congrArg _ (Eq.trans ?_ o.symm)) (map_one _))
  simp only [k, Finset.sum_mul, map_apply, ← Rat.cast_prod, e, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

open MvPolynomial IsLocalRing in
theorem matrix_linear_mem_lem_458 : IsCoreArithmeticEqPred1428 := fun ch tor matrix_linear_iff_lem_120 t1 D c 𝔱 M b M0 LinearRecurrenceNs110 => by
  classical
  have m : c ∈ D.X := b.1.1
  obtain ⟨E, E', w, i, h_step_hyp_49130, h_eq_hyp_766, abelianHeightsDef_260, e, hδ⟩ := split matrix_linear_iff_lem_120 b
  obtain ⟨k, ε, det_le_lem_16, f⟩ := computable_abs_exists_lem i abelianHeightsDef_260 e m
  obtain ⟨J, _, a, Λ, IsNormLePred22⟩ := SchemesCurvesNs32 fun (y : {α // ∃ d, ArtinGaloisNs3002 D D d α}) (f : Fin D.n → Fin D.n × Fin D.n) => ∏ i, y.1 (f i).1 (f i).2
  have artin_galois_le_lem_2234 : ∀ {S : Subring ℂ}, MatrixLinearNs36 S E → MatrixLinearNs36 S E' → MatrixLinearNs36 S (E.submatrix id ε) ∧ MatrixLinearNs36 S (E'.submatrix ε id) ∧ MatrixLinearNs36 S (D.pm c) := fun r r' =>
    ⟨fun _ _ => r _ _, fun _ _ => r' _ _, f ▸ MatrixLinearNs36.mul (fun _ _ => r _ _) fun _ _ => r' _ _⟩
  generalize E.submatrix id ε = Ξ at *
  generalize E'.submatrix ε id = G at *
  let Q : J → MvPolynomial (Fin k) ℂ := fun j => ArtinGaloisJoinNs D.L (C 2⁻¹) ((D.pm c).map C) ((coeff_deg_sum_mem_lem (a j).1⁻¹).map C) (Ξ.map C *ᵥ X)
  have ev : ∀ j u, eval u (Q j) = ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem (a j).1⁻¹) (Ξ *ᵥ u) := fun j u => by
    rw [matrix_linear_eq_lem_10494]
    congr 1 <;> [simp; (ext; simp); (ext; simp); (ext; simp [mulVec, dotProduct])]
  have core_arithmetic_exists_lem_182 : (2 : ℂ)⁻¹ ∈ AlgebraicNumbers := AlgebraicNumbers.inv_mem (natCast_mem _ 2)
  have core_arithmetic_eq_lem_20068 : MatrixLinearNs36 AlgebraicNumbers.toSubalgebra.toSubring (matrix_linear_mem_lem_2370 D.L ℂ) := fun _ _ => intCast_mem _ _
  have coeff_sum_mem_lem_80 : mvpolyPolyDef_780 AlgebraicNumbers.toSubalgebra.toSubring (Complex.I • mvpoly_poly_eq_lem_10 c) := core_arithmetic_eq_lem_20068.IsSubmoduleMatrixMatrixIffPred (AlgebraicNumbers.inv_mem core_arithmetic_eq_lem_20068.det) (inv_mul_cancel₀ (det_ne_zero_lem_14 D.mem)) fun x => by
    rw [← single_one_dotProduct x (_ *ᵥ _), matrix_linear_eq_lem_12614, matrix_linear_eq_zero_lem_1314, ← IsPolyCoeffNatDegNeZeroPred, e]
    refine sum_mem fun y _ => (MatrixLinearNs36.ad fun z => ?_).mul ((h_step_hyp_49130.mul fun s t => ?_).mul h_eq_hyp_766) y y
    · rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    · rw [diagonal_apply]; split_ifs; exacts [intCast_mem _ _, zero_mem _]
  refine core_arithmetic_eq_of_prime_lem_18 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (tor D c 𝔱 M b M0) (combinatorics_graph_lt_lem_456 (M + Fintype.card J * Finset.univ.sup fun j => (Q j).totalDegree)))
    (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_eq_lem_2872 h_step_hyp_49130) (matrix_eq_lem_2872 h_eq_hyp_766)) (core_arithmetic_eq_lem_14050 (matrix_linear_prop_of_prime_lem_28 fun x => combinatorics_graph_mem_lem_370 (mem_algebraicClosure_iff.1 (coeff_sum_mem_lem_80 x)))
      (core_arithmetic_eq_lem_14050 (combinatorics_graph_mem_lem_370 (mem_algebraicClosure_iff.1 core_arithmetic_exists_lem_182)) (matrix_eq_lem_2872 (combinatorics_graph_eq_of_matrix_lem_90 Λ))))) (matrix_linear_prop_of_prime_lem_28 fun j => core_arithmetic_eq_lem_14050 (core_arithmetic_eq_lem_14050 (matrix_eq_lem_2872 (combinatorics_graph_eq_of_matrix_lem_90 (a j).1))
        (matrix_eq_lem_2872 (combinatorics_graph_eq_of_matrix_lem_90 (a j).1⁻¹))) (val_eq_lem_82 (mem_algebraicClosure_iff.1 (matrix_linear_mem_lem_1612 core_arithmetic_exists_lem_182 (artin_galois_le_lem_2234 h_step_hyp_49130 h_eq_hyp_766).2.2 (combinatorics_graph_eq_of_matrix_lem_90 _) fun _ => zero_mem _))
          (polynomial_rings_eq_lem_2166 ch m (a j).2.choose_spec).2.2.2)))) fun p v hp ⟨⟨T, matrix_linear_mem_of_mvpoly_poly_lem_134⟩, ⟨⟨prod_eq_lem_152, h_step_hyp_19696⟩, matrixLinearDef_284, r2, h_step_hyp_7374⟩, mvpoly_poly_tot_deg_exists_lem_18⟩ δ ty => ?_
  obtain ⟨h_step_hyp_26856, h_eq_hyp_3632, coreArithmeticDef_224⟩ := artin_galois_le_lem_2234 prod_eq_lem_152 h_step_hyp_19696
  obtain ⟨l, fl, ul⟩ := hδ p v δ ty
  obtain ⟨j₀, hk⟩ := ty.1
  obtain ⟨c1, c2, abs_ne_zero_lem_140⟩ := conj i abelianHeightsDef_260 e hp (prod_eq_lem_152.le prime_val_exists_lem_2) (h_step_hyp_19696.le prime_val_exists_lem_2) hk fl ul
  have := Nat.le_of_dvd M0 LinearRecurrenceNs110
  refine ⟨⟨?_, ?_, 1, 1, 1, p.coprime_one_left, matrix_iff_lem_14 one_pos, matrix_iff_lem_14 one_pos, by simp⟩, ?_⟩
  · obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 hk
    exact complex_analytic_iff_lem_66.2 ⟨hp.pos, h1, h2, h3, core_arithmetic_eq_of_coprime_lem hp hk c1, core_arithmetic_eq_of_coprime_lem hp (core_arithmetic_eq_lem_25606 hk) c2⟩
  · obtain ⟨o, u⟩ := t1 D c 𝔱 b
    obtain ⟨δ', t⟩ := T _ o
    exact (u p v 3 _ _ δ δ' hp (by omega) o o ty ⟨t.1, t.2.1, combinatorics_graph_eq_lem_1198 LinearRecurrenceNs110 t.2.2.1, t.2.2.2⟩).2 dvd_rfl rfl ▸ t.2.2.1
  have := Fact.mk hp
  have := matrix_linear_eventually_lem_106 (v := v) hp
  have cm : ∀ {x}, x ∈ ArtinGaloisNs912 v → C x ∈ (MvPolynomial.map (σ := Fin k) v.V.subtype).range := fun h => ⟨C ⟨_, prime_val_exists_lem_2 h⟩, map_C ..⟩
  choose Q' hQ using fun j => show Q j ∈ (MvPolynomial.map v.V.subtype).range from
    matrix_linear_mem_lem_1612 (cm r2) (fun _ _ => cm (coreArithmeticDef_224 _ _)) (fun _ _ => cm ((mvpoly_poly_tot_deg_exists_lem_18 j).1.2 _ _)) (MatrixLinearNs36.suppCoeffDef (fun _ _ => cm (h_step_hyp_26856 _ _)) fun x => ⟨X x, map_X ..⟩)
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ j u, eval (residue v.V ∘ u) (MvPolynomial.map (residue v.V) (Q' j)) = 0 ↔
      v.V.valuation (ArtinGaloisJoinNs D.L 2⁻¹ (D.pm c) (coeff_deg_sum_mem_lem (a j).1⁻¹) (Ξ *ᵥ (v.V.subtype ∘ u))) < 1 := fun j u => by
    rw [← map_eval, val_lt_of_mvpoly_poly_lem_10, ← ev, ← hQ, ← map_eval]; rfl
  have cd : (Finset.univ.image (ZMod.castHom (dvd_refl p) (ResidueField v.V))).card = p := by
    rw [Finset.card_image_of_injective _ (RingHom.injective _), Finset.card_univ, ZMod.card]
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := count_2 (Finset.univ.image (ZMod.castHom (dvd_refl p) _)) (fun j => MvPolynomial.map (residue v.V) (Q' j))
    (fun j o => by
      have := (matrix_linear_eventually_of_submodule_lem_4 j 0).1 (by rw [o, map_zero])
      rw [show v.V.subtype ∘ (0 : Fin k → _) = 0 from rfl, mulVec_zero] at this
      exact this.ne (mvpoly_poly_tot_deg_exists_lem_18 j).2)
    (d := Finset.univ.sup fun j => (Q j).totalDegree) (fun j => le_trans (by
      rw [← hQ]
      exact Finset.sup_mono ((support_map_subset ..).trans_eq (support_map_of_injective _ Subtype.val_injective).symm))
      (Finset.le_sup (f := fun j => (Q j).totalDegree) (Finset.mem_univ j))) (by omega)
  let a' : Option J → CoreArithmeticNs1920 D.n ℚ := fun o => o.elim 1 fun j => (a j).1⁻¹
  have ha : ∀ o, (∃ d, ArtinGaloisNs3002 D D d (a' o)) ∧ MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a' o)) ∧ MatrixLinearNs36 (ArtinGaloisNs912 v) (coeff_deg_sum_mem_lem (a' o)⁻¹) := by
    rintro (_ | j)
    · exact ⟨⟨1, matrix_iff_lem_14 one_pos⟩, combinatorics_graph_eq_of_prime_coprime_lem hp p.coprime_one_left (matrix_iff_lem_14 one_pos), combinatorics_graph_eq_of_prime_coprime_lem hp p.coprime_one_left (core_arithmetic_eq_lem_25606 (matrix_iff_lem_14 one_pos))⟩
    · obtain ⟨_, h⟩ := (a j).2
      exact ⟨⟨_, core_arithmetic_eq_lem_25606 h⟩, (mvpoly_poly_tot_deg_exists_lem_18 j).1.2, (combinatorics_graph_eq_lem_4208 h).symm ▸ (mvpoly_poly_tot_deg_exists_lem_18 j).1.1⟩
  let u := fun {ξ} (x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) ξ) y => (⟨_, prime_val_exists_lem_2 (h_eq_hyp_3632.suppCoeffDef x y)⟩ : v.V)
  let MatrixLinearNs1998 := fun β (z : Option J × _) => β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p M δ ∧ ∃ d η η', Nat.Coprime d p ∧ ArtinGaloisNs3002 D D d η ∧ ArtinGaloisNs3002 D D d η' ∧ β * η = η' * δ ∧
    ∃ x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (a' z.1 * η')), residue v.V ∘ u x = z.2
  have A : ∀ β ∈ PolynomialRingsNs1434.submoduleMatrixDef D p M δ, ∃ z ∈ Z, MatrixLinearNs1998 β z := fun β hβ => by
    obtain ⟨d, η, η', o, h, h', s⟩ := hβ.2.2
    have matrix_linear_mem_lem_616 := fun {ξ} (x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) ξ) => matrix_linear_ne_zero_lem_38 (residue v.V ∘ u x) fun y => by
      obtain ⟨n, t, t', r⟩ := h_eq_hyp_3632.suppCoeffDef x y
      refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, Eq.symm ?_⟩
      rw [map_intCast, ← map_intCast (residue v.V), Function.comp, ← sub_eq_zero, ← map_sub, val_lt_of_mvpoly_poly_lem_10]
      exact Eq.trans_lt (congrArg _ (sub_eq_of_eq_add' r)) (matrix_linear_le_lem_2338 t' v.lt)
    by_cases x : mvpolyPolyDef_780 (ArtinGaloisNs912 v) (IsMvpolyPolyMvpolyLePred2 c (1 * η'))
    · exact ⟨_, (matrix_linear_mem_lem_616 x).1, hβ, d, η, η', o, h, h', s, x, rfl⟩
    obtain ⟨j, y⟩ := abelianHeightsDef_4 ch m hp (fun j => (a j).2) h' (fun f => (congrFun (IsNormLePred22 ⟨η', d, h'⟩) f).trans (Finset.sum_apply ..)) (fun j => prime_val_exists_lem_2 (by
      simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_prod]
      exact sum_mem fun f _ => mul_mem (h_step_hyp_7374 j f) (prod_mem fun _ _ => combinatorics_graph_eq_of_prime_coprime_lem hp o h' _ _))) coreArithmeticDef_224 matrixLinearDef_284 (fun j => (mvpoly_poly_tot_deg_exists_lem_18 j).1.1) (combinatorics_graph_eq_of_prime_coprime_lem hp o (core_arithmetic_eq_lem_25606 h'))
    obtain ⟨⟨_, r⟩, -⟩ := ha (some j)
    refine ⟨_, (matrix_linear_mem_lem_616 y).2 j ((matrix_linear_eventually_of_submodule_lem_4 j _).2 (by_contra fun n => x ?_)), hβ, d, η, η', o, h, h', s, y, rfl⟩
    rw [show v.V.subtype ∘ u y = G *ᵥ _ from rfl, mulVec_mulVec, f, show D.pm c *ᵥ IsMvpolyPolyMvpolyLePred2 c ((a j).1⁻¹ * η') = _ from (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r h')).1] at n
    exact (one_mul η').symm ▸ IsTensorLiouvilleLtPred ch m hp h' r coreArithmeticDef_224 matrixLinearDef_284 r2 (mvpoly_poly_tot_deg_exists_lem_18 j).1.2 y n
  have B : ∀ β β' z, MatrixLinearNs1998 β z → MatrixLinearNs1998 β' z → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem (β⁻¹ * β')) := by
    rintro β β' z ⟨hβ, d, η, θ, o, h, g, s, x, y⟩ ⟨-, d', η', θ', o', h', g', s', x', y'⟩
    obtain ⟨⟨_, r⟩, r1, h_eq_hyp_404⟩ := ha z.1
    choose t t1 t2 using fun n => combinatorics_graph_exists_of_prime_val_lem hp (sub_mem (h_eq_hyp_3632.suppCoeffDef x' n) (h_eq_hyp_3632.suppCoeffDef x n)) ((val_lt_of_mvpoly_poly_lem_10 (u x' n - u x n)).1 (by
      rw [map_sub, sub_eq_zero]; exact congrFun (y'.trans y.symm) n))
    have := statement_type_bridge ch m (complex_analytic_prop_lem_10 r g) (complex_analytic_prop_lem_10 r g') hk (prime_val_exists_lem_2 r2) abs_ne_zero_lem_140 (by
      rw [Matrix.mul_inv_rev, matrix_eq_lem_2252]; exact ((combinatorics_graph_eq_of_prime_coprime_lem hp o (core_arithmetic_eq_lem_25606 g)).mul h_eq_hyp_404).le prime_val_exists_lem_2) (matrix_eq_lem_2252 .. ▸ (r1.mul (combinatorics_graph_eq_of_prime_coprime_lem hp o' g')).le prime_val_exists_lem_2)
      (fun n => prime_val_exists_lem_2 (x n)) (fun n => prime_val_exists_lem_2 (x' n)) (by
        rw [neg_add_eq_sub, ← (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r g)).1, ← (polynomial_rings_eq_lem_2166 ch m (complex_analytic_prop_lem_10 r g')).1, ← f, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub,
          show G *ᵥ _ - G *ᵥ _ = (p : ℂ) • t from funext t2, mulVec_smul, mulVec_smul, ← smul_mulVec]
        exact c2.suppCoeffDef ((h_step_hyp_26856.le prime_val_exists_lem_2).suppCoeffDef t1))
    have := (((combinatorics_graph_eq_of_prime_coprime_lem hp o h).le prime_val_exists_lem_2).mul this).mul ((combinatorics_graph_eq_of_prime_coprime_lem hp o' (core_arithmetic_eq_lem_25606 h')).le prime_val_exists_lem_2)
    rwa [← matrix_eq_lem_2252, ← matrix_eq_lem_2252, Matrix.mul_inv_rev, mul_assoc θ⁻¹, ← mul_assoc _ (a' _), core_arithmetic_eq_lem_21856 r, one_mul, mul_assoc δ⁻¹, mul_assoc θ⁻¹, ← s',
      ← mul_assoc δ⁻¹, ← Matrix.mul_inv_rev, ← s, Matrix.mul_inv_rev, ← mul_assoc η, ← mul_assoc η, core_arithmetic_eq_lem_13728 h, one_mul, mul_assoc, mul_assoc,
      core_arithmetic_eq_lem_13728 h', mul_one] at this
  choose! t ht using fun z (h : ∃ β, MatrixLinearNs1998 β z) => h
  refine ⟨Z.image t, Finset.card_image_le.trans_lt (matrix_linear_mem_lem_1776.trans_le ?_), fun β hβ => ?_⟩
  · rw [cd]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hp.pos det_le_lem_16)
  obtain ⟨z, o, s⟩ := A β hβ
  have r := ht z ⟨β, s⟩
  exact ⟨_, Finset.mem_image_of_mem t o, r.1, artin_galois_le_lem_2804 hp (Nat.coprime_of_lt_prime M0.ne' (by omega) hp).symm (j := 1) (j' := 1)
    ((pow_one p).symm ▸ r.1.1) ((pow_one p).symm ▸ hβ.1) (tensor_liouville_eq_lem_122 r.1.2.1 (tensor_liouville_eq_lem_148 hβ.2.1)) (B _ _ z r s) (B _ _ z s r)⟩

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
