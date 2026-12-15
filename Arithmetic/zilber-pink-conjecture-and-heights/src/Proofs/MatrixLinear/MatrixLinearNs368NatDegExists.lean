import Proofs.MatrixLinear.MatrixLinearNs368DetEq278
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs368
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
open scoped ComplexOrder
variable {g G : ℕ} {E : Matrix (Fin G) (Fin g) ℂ} {T T' X : ArtinGaloisNs1088 G}

theorem nat_deg_exists_lem_2 (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) {τ s : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (hs : s ∈ matrix_linear_eq_lem_10600 τ) {x : ArtinGaloisNs1088 g} (e : x = s * (τ - sum_iff_lem τ)) :
    ∃ k : ArtinGaloisNs1088 g, k.PosDef ∧ ((1 - sum_iff_lem x * x) * k).PosDef ∧ ((1 - x * sum_iff_lem x) * k).PosDef := by
  have z := ((core_arithmetic_le_lem_4034 g τ h).1 τ h).1.2
  have p := hs.2
  rw [(core_arithmetic_le_lem_4034 g τ h).2.2.1, Matrix.mul_zero, sub_zero] at z
  have a : (τ.map im).map ofReal * (τ.map im)⁻¹.map ofReal = 1 := (Matrix.map_mul (f := ofRealHom)).symm.trans (by
    rw [mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]; exact Matrix.map_one _ rfl rfl)
  have b : τ - sum_iff_lem τ = (2 * I) • (τ.map im).map ofReal := by ext i j; simp [Complex.sub_conj]; ring
  have c : sum_iff_lem ((1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal) = (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal := by ext i j; simp [map_ofNat]
  have d : (1 - sum_iff_lem x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal =
      (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal - sᴴ * (τ.map im).map ofReal * s := by
    rw [sub_mul, one_mul, e, map_mul, map_sub, matrix_linear_eq_lem_11950, ← neg_sub τ, b, show sum_iff_lem s = sᴴ from congrArg sum_iff_lem hs.1.symm]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, mul_one, smul_neg, smul_smul, ← neg_smul]
    rw [show -(1 / 4 * (2 * (I * (2 * I)))) = 1 by linear_combination (-1 : ℂ) * I_mul_I, one_smul]
  rw [← d] at p
  have q : (sum_iff_lem ((1 - sum_iff_lem x * x) * (1 / 4 : ℂ) • (τ.map im)⁻¹.map ofReal)).PosDef := p.conjTranspose.transpose
  rw [map_mul, map_sub, map_mul, map_one, matrix_linear_eq_lem_11950, c] at q
  exact ⟨_, z, p, q⟩
theorem det_eq_lem_116 (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) {τ τ' : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (h' : τ' ∈ absDef_314 g) : IsUnit (τ' - sum_iff_lem τ).det := by
  have := ((core_arithmetic_le_lem_4034 g τ h).2.1 _ ((core_arithmetic_le_lem_4034 g τ h).1 τ' h').1).2.2
  rw [co, add_sub_cancel] at this
  exact isUnit_nonsing_inv_det_iff.1 this.isUnit
theorem mvpolyPolyIdealDef_66 {n : ℕ} (A : ArtinGaloisNs1088 G) (L : (Fin n → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 G) (s : Set (Fin n → ℂ)) :
    IsAnalyticMatrixMatrixEqPred ℂ (fun w => A + L w) s ∧ ∀ w y, convexMeasureDef_96 ℂ (fun w => A + L w) w y = L y :=
  ⟨fun i j w _ => analyticAt_const.add ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).analyticAt w),
    fun w y => Matrix.ext fun i j => congrArg (· y)
      ((LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j ∘ₗ L)).hasFDerivAt.const_add (A i j)).fderiv⟩
theorem deriv_eq_lem_6 {n : ℕ} {Φ : (Fin n → ℂ) → ArtinGaloisNs1088 G} {w : Fin n → ℂ} (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (y : Fin n → ℂ) :
    of (fderiv ℂ (fun w i j => Φ w i j) w y) = convexMeasureDef_96 ℂ Φ w y :=
  congrArg (fun f => of (f y)) (hasFDerivAt_pi.2 fun i => hasFDerivAt_pi.2 fun j => (h i j).differentiableAt.hasFDerivAt).fderiv

def CombinatoricsGraphNs978 (E : Matrix (Fin G) (Fin g) ℂ) : Set (ArtinGaloisNs1088 G) := {T | T.IsSymm ∧ Eᵀ * T * E ∈ absDef_314 g}
abbrev IsCoreArithmeticLePred110 (E : Matrix (Fin G) (Fin g) ℂ) (T' T : ArtinGaloisNs1088 G) : ArtinGaloisNs1088 G := 1 - E * Eᵀ - (T' - sum_iff_lem T) * (E * Eᵀ)
def polynomialRingsDef_94 (E : Matrix (Fin G) (Fin g) ℂ) (y : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 G →ₗ[ℂ] ArtinGaloisNs1088 g :=
  ⟨⟨fun X => Eᵀ * X * E * y⁻¹, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def ArtinGaloisNs636 (H : AbelianHeightsNs14 G ℂ) (W : Submodule ℂ (AbelianHeightsNs14 G ℂ)) : Prop :=
  (∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) ∧ (∀ A ∈ W, sum_iff_lem A ∈ W) ∧ ∀ A ∈ W, H * A - A * H ∈ W
variable (core_arithmetic_le_lem_4034 : PolynomialRingsNs2206) (hE : Eᵀ * E = 1) (hc : E.map (starRingEnd ℂ) = E)
section
include hc
theorem matrix_eq_lem_2092 (A : ArtinGaloisNs1088 G) : sum_iff_lem (Eᵀ * A * E) = Eᵀ * sum_iff_lem A * E := by
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]
theorem matrix_eq_lem_1738 : Eᵀ * (T' - sum_iff_lem T) * E = Eᵀ * T' * E - sum_iff_lem (Eᵀ * T * E) := by rw [matrix_eq_lem_2092 hc, Matrix.mul_sub, Matrix.sub_mul]
include hE
theorem matrix_eq_lem_1114 : Eᵀ * IsCoreArithmeticLePred110 E T' T = -((Eᵀ * T' * E - sum_iff_lem (Eᵀ * T * E)) * Eᵀ) := by
  simp only [← matrix_eq_lem_1738 hc, Matrix.mul_sub _ (_ - _), Matrix.mul_sub _ 1, ← Matrix.mul_assoc, hE, Matrix.one_mul, Matrix.mul_one,
    sub_self, zero_sub]
theorem matrix_linear_eq_lem_6702 (rel : (T' - T) * (1 + E * Eᵀ * X) = IsCoreArithmeticLePred110 E T T * X) :
    (Eᵀ * T' * E - sum_iff_lem (Eᵀ * T * E)) * (1 + Eᵀ * X * E) = Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E) := by
  have := congrArg (Eᵀ * · * E) rel
  simp only [← Matrix.mul_assoc _ (IsCoreArithmeticLePred110 E T T), matrix_eq_lem_1114 hE hc] at this
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.neg_mul,
    Matrix.mul_assoc] at this ⊢
  linear_combination (norm := abel) this
include core_arithmetic_le_lem_4034
theorem matrix_linear_eq_lem_2522 (h : T ∈ CombinatoricsGraphNs978 E) (h' : T' ∈ CombinatoricsGraphNs978 E) : IsUnit (IsCoreArithmeticLePred110 E T' T) := by
  have n : -(E * (Eᵀ * T' * E - sum_iff_lem (Eᵀ * T * E))⁻¹ * Eᵀ) * IsCoreArithmeticLePred110 E T' T = E * Eᵀ := by
    rw [neg_mul, Matrix.mul_assoc, matrix_eq_lem_1114 hE hc, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ (det_eq_lem_116 core_arithmetic_le_lem_4034 h.2 h'.2)]
  generalize -(E * (Eᵀ * T' * E - sum_iff_lem (Eᵀ * T * E))⁻¹ * Eᵀ) = N at n
  exact IsUnit.of_mul_eq_one_right (N + 1 + (T' - sum_iff_lem T) * N) (by
    rw [add_mul, add_mul, mul_assoc, n, one_mul, IsCoreArithmeticLePred110]; abel)
theorem matrix_linear_eq_lem_13648 (h : T ∈ CombinatoricsGraphNs978 E) (IsMatrixSumEqPred2 : (IsCoreArithmeticLePred110 E T T * X).IsSymm) : (polynomialRingsDef_94 E (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) X).IsSymm := by
  have y : (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E))⁻¹.IsSymm := (h.2.1.sub (h.2.1.map (starRingEnd ℂ))).inv
  have : polynomialRingsDef_94 E (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) X = -((Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E))⁻¹ * (Eᵀ * (IsCoreArithmeticLePred110 E T T * X) * E) *
      (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E))⁻¹) := by
    rw [← Matrix.mul_assoc Eᵀ, matrix_eq_lem_1114 hE hc, Matrix.neg_mul, Matrix.neg_mul, mul_neg, neg_mul, neg_neg, Matrix.mul_assoc _ Eᵀ,
      Matrix.mul_assoc _ (Eᵀ * X), nonsing_inv_mul_cancel_left _ _ (det_eq_lem_116 core_arithmetic_le_lem_4034 h.2 h.2)]; rfl
  rw [this]
  refine IsSymm.neg ?_
  rw [IsSymm, transpose_mul, transpose_mul, y.eq, transpose_mul, transpose_mul, IsMatrixSumEqPred2.eq, transpose_transpose]
  simp only [Matrix.mul_assoc]
theorem core_arithmetic_nonempty_lem (h : T ∈ CombinatoricsGraphNs978 E) (IsMatrixSumEqPred2 : (IsCoreArithmeticLePred110 E T T * X).IsSymm) (hs : polynomialRingsDef_94 E (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) X ∈ matrix_linear_eq_lem_10600 (Eᵀ * T * E)) :
    IsUnit (1 + E * Eᵀ * X).det ∧ ∀ T', (T' - T) * (1 + E * Eᵀ * X) = IsCoreArithmeticLePred110 E T T * X → T' ∈ CombinatoricsGraphNs978 E := by
  have u := det_eq_lem_116 core_arithmetic_le_lem_4034 h.2 h.2
  obtain ⟨a, -, b⟩ := (core_arithmetic_le_lem_4034 g _ h.2).2.1 _ hs
  have x : 1 + Eᵀ * X * E = ((Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E))⁻¹ + polynomialRingsDef_94 E _ X) * (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) :=
    (congrArg₂ (· + ·) (nonsing_inv_mul _ u).symm (nonsing_inv_mul_cancel_right _ _ u).symm).trans (add_mul _ _ _).symm
  have k : IsUnit (1 + E * Eᵀ * X).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, x, det_mul]; exact b.isUnit.mul u
  refine ⟨k, fun T' rel => ⟨?_, ?_⟩⟩
  · have k' := (isUnit_iff_isUnit_det _).2 k
    have measurableDef_2 : (E * Eᵀ)ᵀ = E * Eᵀ := transpose_mul _ _
    have r := congrArg transpose rel
    have s := IsMatrixSumEqPred2.eq
    rw [s] at r
    simp only [transpose_mul (_ - _), transpose_mul _ X, transpose_sub, transpose_add, transpose_one, measurableDef_2, h.1.eq,
      show (sum_iff_lem T)ᵀ = sum_iff_lem T from (h.1.map _).eq] at r s
    refine k'.mul_left_injective (((isUnit_transpose _).2 k').mul_right_injective ?_)
    simp only [transpose_add, transpose_mul _ X, transpose_one, measurableDef_2, IsCoreArithmeticLePred110] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) r * (1 + e * X) - (1 + Xᵀ * e) * rel - s * e * X
  · have r := matrix_linear_eq_lem_6702 hE hc rel
    rw [x, ← mul_assoc, ((isUnit_iff_isUnit_det _).2 u).mul_eq_right] at r
    exact (sub_eq_iff_eq_add'.1 (inv_eq_left_inv r).symm).symm.subst (motive := (· ∈ absDef_314 g)) a
theorem surj_eq_lem (h : T ∈ CombinatoricsGraphNs978 E) (h' : T' ∈ CombinatoricsGraphNs978 E) : ∃ X, (T' - T) * (1 + E * Eᵀ * X) = IsCoreArithmeticLePred110 E T T * X ∧
    polynomialRingsDef_94 E (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) X ∈ matrix_linear_eq_lem_10600 (Eᵀ * T * E) := by
  obtain ⟨X, e⟩ : ∃ X, IsCoreArithmeticLePred110 E T' T * X = T' - T :=
    ⟨_, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (matrix_linear_eq_lem_2522 core_arithmetic_le_lem_4034 hE hc h h'))⟩
  have rel : (T' - T) * (1 + E * Eᵀ * X) = IsCoreArithmeticLePred110 E T T * X := by
    simp only [IsCoreArithmeticLePred110] at *
    generalize E * Eᵀ = e at *
    linear_combination (norm := noncomm_ring) -e
  have r := congrArg (· * (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E))⁻¹) (matrix_linear_eq_lem_6702 hE hc rel)
  simp only [mul_nonsing_inv _ (det_eq_lem_116 core_arithmetic_le_lem_4034 h.2 h.2), mul_assoc (_ - _), add_mul, one_mul] at r
  exact ⟨X, rel, (sub_eq_iff_eq_add'.2 (inv_eq_right_inv r)).subst (motive := (· ∈ matrix_linear_eq_lem_10600 _)) ((core_arithmetic_le_lem_4034 g _ h.2).1 _ h'.2).1⟩

theorem artin_galois_eq_lem_7100 (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : PolynomialRingsNs2000) {H : ArtinGaloisNs1088 G → AbelianHeightsNs14 G ℂ}
    (hH : ∀ T ∈ CombinatoricsGraphNs978 E, IsUnit (matrix_linear_exists_lem (E * Eᵀ) T).det ∧ H T * matrix_linear_exists_lem (E * Eᵀ) T = matrix_linear_exists_lem (E * Eᵀ) T * CardStruct) (h : T ∈ CombinatoricsGraphNs978 E)
    {W : Submodule ℂ (AbelianHeightsNs14 G ℂ)} (tac_step_4 : ArtinGaloisNs636 (H T) W) (IsMatrixSumEqPred2 : ∀ Z ∈ W.map (ev T), Z.IsSymm) {n : ℕ}
    (hn : n = Module.finrank ℂ (W.map (ev T))) : ∃ (D : Set (Fin n → ℂ)) (Φ : (Fin n → ℂ) → ArtinGaloisNs1088 G) (Ξ : Fin n → ArtinGaloisNs1088 G),
    (IsOpen D ∧ Convex ℝ D ∧ 0 ∈ D ∧ Φ 0 = T ∧ Φ '' D = {T' ∈ CombinatoricsGraphNs978 E | H T' - H T ∈ W}) ∧ IsAnalyticMatrixMatrixEqPred ℂ Φ D ∧ LinearIndependent ℂ Ξ ∧
    (∀ w ∈ D, ∃ k : ArtinGaloisNs1088 G, k.det ≠ 0 ∧ matrixDef_106 (Φ w) * k = matrix_linear_exists_lem (E * Eᵀ) T * fromRows (1 : ArtinGaloisNs1088 G) (∑ i, w i • Ξ i)) ∧
    (∀ w ∈ D, Function.Injective (fderiv ℂ (fun w i j => Φ w i j) w) ∧
      ∀ Z, Z ∈ W.map (ev (Φ w)) ↔ ∃ y, Z = of (fderiv ℂ (fun w i j => Φ w i j) w y)) ∧
    ∀ W', ArtinGaloisNs636 (H T) W' → ∃ U : Submodule ℂ (Fin n → ℂ), Module.finrank ℂ U = Module.finrank ℂ ((W ⊓ W').map (ev T)) ∧
      (∀ w ∈ D, Φ w ∈ {T' ∈ CombinatoricsGraphNs978 E | H T' - H T ∈ W'} ↔ w ∈ U) ∧
      ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) 0 y) ∈ W'.map (ev T) ↔ y ∈ U := by
  obtain ⟨u, hT⟩ := hH T h
  have K := matrix_linear_eq_lem_2522 core_arithmetic_le_lem_4034 hE hc h h
  have K' := (isUnit_iff_isUnit_det _).1 K
  have e0 : ∀ W, ArtinGaloisNs636 (H T) W → ∀ X, IsCoreArithmeticLePred110 E T T * X ∈ W.map (ev T) ↔ val_lt_lem_128 (matrix_linear_exists_lem (E * Eᵀ) T) (lo G X) ∈ W := fun W g X => by
    rw [poly_iff_lem_26 u (X := 0) (by simp) g.1 hT g.2.2 (by simp) (by simp), mul_zero, add_zero, mul_one]
    exact ⟨fun ⟨ζ, a, b⟩ => K.mul_right_injective b ▸ a, fun a => ⟨X, a, rfl⟩⟩
  have ln : ∀ W, ArtinGaloisNs636 (H T) W → ∀ T' ∈ CombinatoricsGraphNs978 E, ∀ X, (T' - T) * (1 + E * Eᵀ * X) = IsCoreArithmeticLePred110 E T T * X → polynomialRingsDef_94 E _ X ∈ matrix_linear_eq_lem_10600 (Eᵀ * T * E) →
      (H T' - H T ∈ W ↔ val_lt_lem_128 (matrix_linear_exists_lem (E * Eᵀ) T) (lo G X) ∈ W) := fun W g T' a X rel s =>
    (nat_deg_exists_lem_2 core_arithmetic_le_lem_4034 h.2 s (nonsing_inv_mul_cancel_right _ (Eᵀ * X * E) (det_eq_lem_116 core_arithmetic_le_lem_4034 h.2 h.2)).symm).elim fun k ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ =>
      matrix_linear_prop_of_mvpoly_poly_lem_16 u rel g.1 hT g.2.2 (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul])
        (by simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map, hc]) g.2.1 (hH T' a).2 fun ζ z =>
          matrix_linear_eq_zero_of_matrix_lem_82 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (by rw [matrix_eq_lem_2092 hc]; simpa only [Matrix.mul_assoc] using z)
  obtain ⟨L, L1, L2⟩ : ∃ L : (Fin n → ℂ) →ₗ[ℂ] ArtinGaloisNs1088 G, Function.Injective L ∧
      LinearMap.range (LinearMap.mulLeft ℂ (IsCoreArithmeticLePred110 E T T) ∘ₗ L) = W.map (ev T) := by
    let b := (Module.finBasisOfFinrankEq ℂ _ hn.symm).equivFun.symm
    refine ⟨LinearMap.mulLeft ℂ (IsCoreArithmeticLePred110 E T T)⁻¹ ∘ₗ (Submodule.subtype _ ∘ₗ b.toLinearMap), ((isUnit_nonsing_inv_iff.2 K).mul_right_injective.comp
      (Subtype.val_injective.comp b.injective) :), ?_⟩
    rw [← LinearMap.comp_assoc, ← LinearMap.mulLeft_mul, mul_nonsing_inv _ K', LinearMap.mulLeft_one, LinearMap.id_comp,
      LinearMap.range_comp_of_range_eq_top _ b.range, Submodule.range_subtype]
  have ArtinGaloisNs1838 : ∀ w, IsCoreArithmeticLePred110 E T T * L w ∈ W.map (ev T) := fun w => L2.le ⟨w, rfl⟩
  have ConvexMeasureNs386 : ∀ X, val_lt_lem_128 (matrix_linear_exists_lem (E * Eᵀ) T) (lo G X) ∈ W → ∃ w, L w = X := fun X a =>
    (L2.ge ((e0 W tac_step_4 X).2 a)).imp fun w b => K.mul_right_injective b
  obtain ⟨-, -, c0, IsNormLePred22, ⟨O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩, -⟩ := core_arithmetic_le_lem_4034 g _ h.2
  let S := polynomialRingsDef_94 E (Eᵀ * T * E - sum_iff_lem (Eᵀ * T * E)) ∘ₗ L
  have P := fun w (a : w ∈ S ⁻¹' matrix_linear_eq_lem_10600 (Eᵀ * T * E)) => core_arithmetic_nonempty_lem core_arithmetic_le_lem_4034 hE hc h (IsMatrixSumEqPred2 _ (ArtinGaloisNs1838 w)) a
  have z : 0 ∈ S ⁻¹' matrix_linear_eq_lem_10600 (Eᵀ * T * E) := (c0.trans S.map_zero.symm).subst (motive := (· ∈ matrix_linear_eq_lem_10600 _)) ((core_arithmetic_le_lem_4034 g _ h.2).1 _ h.2).1
  have a1 := mvpolyPolyIdealDef_66 T (LinearMap.mulLeft ℂ (sum_iff_lem T * (E * Eᵀ) + (1 - E * Eᵀ)) ∘ₗ L)
  have a2 := mvpolyPolyIdealDef_66 1 (LinearMap.mulLeft ℂ (E * Eᵀ) ∘ₗ L)
  obtain ⟨matrix_linear_eq_lem_6810, matrixLinearDef_510⟩ := (u1 ℂ _ _).1 _ _ _ _ _ (a1 _).1 (((u1 ℂ _ _).2.2 _ _ (a2 _).1).2.2 fun w a => (P w a).1.ne_zero)
  simp only [(a1 ∅).2] at matrixLinearDef_510
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin n → ℂ) → ArtinGaloisNs1088 G, Φ = fun w => (T + (sum_iff_lem T * (E * Eᵀ) + (1 - E * Eᵀ)) * L w) * (1 + E * Eᵀ * L w)⁻¹ :=
    ⟨_, rfl⟩
  replace matrix_linear_eq_lem_6810 : IsAnalyticMatrixMatrixEqPred ℂ Φ _ := hΦ ▸ matrix_linear_eq_lem_6810
  have rel : ∀ w ∈ S ⁻¹' matrix_linear_eq_lem_10600 (Eᵀ * T * E), (Φ w - T) * (1 + E * Eᵀ * L w) = IsCoreArithmeticLePred110 E T T * L w := fun w a => by
    rw [sub_mul, hΦ, nonsing_inv_mul_cancel_right _ _ (P w a).1, IsCoreArithmeticLePred110]
    generalize E * Eᵀ = e
    noncomm_ring
  have d : ∀ w ∈ S ⁻¹' matrix_linear_eq_lem_10600 (Eᵀ * T * E), ∀ y, of (fderiv ℂ (fun w i j => Φ w i j) w y) * (1 + E * Eᵀ * L w) =
      IsCoreArithmeticLePred110 E (Φ w) T * L y := fun w a y => by
    rw [deriv_eq_lem_6 fun i j => matrix_linear_eq_lem_6810 i j w a, hΦ]
    refine (congrArg (· * _) (matrixLinearDef_510 w a y)).trans ?_
    rw [(core_arithmetic_eq_lem_20322 ℂ _ _ _ w y (a2 _).1 (P w a).1.ne_zero).1, (a2 ∅).2]
    have := nonsing_inv_mul _ (P w a).1
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, IsCoreArithmeticLePred110]
    generalize E * Eᵀ = e at this ⊢
    generalize (1 + e * L w)⁻¹ = k at this ⊢
    linear_combination (norm := noncomm_ring)
      ((sum_iff_lem T * e + (1 - e)) * L y - (T + (sum_iff_lem T * e + (1 - e)) * L w) * (k * (e * L y))) * this
  have k : ∀ w ∈ S ⁻¹' matrix_linear_eq_lem_10600 (Eᵀ * T * E), IsUnit (1 + E * Eᵀ * L w) := fun w a => (isUnit_iff_isUnit_det _).2 (P w a).1
  have m := fun w a => (P w a).2 _ (rel w a)
  have p0 : Φ 0 = T := by simp [hΦ]
  refine ⟨_, Φ, L ∘ Pi.basisFun ℂ _, ⟨?_, IsNormLePred22.linear_preimage (S.restrictScalars ℝ), z, p0, ?_⟩, matrix_linear_eq_lem_6810,
    (Pi.basisFun ℂ _).linearIndependent.map' L (LinearMap.ker_eq_bot.2 L1), fun w a => ⟨_, (P w a).1.ne_zero, ?_⟩,
    fun w a => ⟨fun y y' e => L1 ((matrix_linear_eq_lem_2522 core_arithmetic_le_lem_4034 hE hc h (m w a)).mul_right_injective
      ((d w a y).symm.trans ((congrArg (of · * _) e).trans (d w a y')))), fun Z => ?_⟩, fun W' g' =>
    ⟨(W'.map (ev T)).comap (LinearMap.mulLeft ℂ (IsCoreArithmeticLePred110 E T T) ∘ₗ L), ?_, fun w a =>
      (and_iff_right (m w a)).trans ((ln W' g' _ (m w a) _ (rel w a) a).trans (e0 W' g' _).symm), fun y => ?_⟩⟩
  · convert matrix_linear_le_lem_2040.preimage S.continuous_of_finiteDimensional using 1
    exact Set.ext fun w => by rw [polynomial_rings_le_lem_1078]; exact and_iff_left (matrix_linear_eq_lem_13648 core_arithmetic_le_lem_4034 hE hc h (IsMatrixSumEqPred2 _ (ArtinGaloisNs1838 w)))
  · refine Set.ext fun T' => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro ⟨w, a, rfl⟩
      exact ⟨m w a, (ln W tac_step_4 _ (m w a) _ (rel w a) a).2 ((e0 W tac_step_4 _).1 (ArtinGaloisNs1838 w))⟩
    · obtain ⟨X, r, s⟩ := surj_eq_lem core_arithmetic_le_lem_4034 hE hc h a
      obtain ⟨w, rfl⟩ := ConvexMeasureNs386 X ((ln W tac_step_4 _ a X r s).1 b)
      exact ⟨w, s, sub_left_injective ((k w s).mul_left_injective ((rel w s).trans r.symm))⟩
  · simp only [Function.comp, ← map_smul, ← map_sum]
    exact (matrix_linear_eq_lem_10954 (rel w a)).trans (congrArg (fun y => _ * fromRows (1 : ArtinGaloisNs1088 G) (L y)) ((Pi.basisFun ℂ _).sum_repr w).symm)
  · rw [poly_iff_lem_26 u (rel w a) tac_step_4.1 hT tac_step_4.2.2 ((e0 W tac_step_4 _).1 (ArtinGaloisNs1838 w)) (k w a)]
    exact ⟨fun ⟨ζ, b, c⟩ => (ConvexMeasureNs386 ζ b).imp fun y (e : L y = ζ) => (k w a).mul_left_injective (c.trans (e ▸ (d w a y).symm)),
      fun ⟨y, e⟩ => ⟨L y, (e0 W tac_step_4 _).1 (ArtinGaloisNs1838 y), e ▸ d w a y⟩⟩
  · rw [(Submodule.equivMapOfInjective _ (show Function.Injective (LinearMap.mulLeft ℂ (IsCoreArithmeticLePred110 E T T) ∘ₗ L) from
      K.mul_right_injective.comp L1) _).finrank_eq, Submodule.map_comap_eq, L2]
    refine congrArg (fun U : Submodule ℂ (ArtinGaloisNs1088 G) => Module.finrank ℂ U) (le_antisymm (fun Z ⟨a, b⟩ => ?_) (Submodule.map_inf_le _))
    obtain ⟨X, rfl⟩ : ∃ X, Z = IsCoreArithmeticLePred110 E T T * X := ⟨_, (mul_nonsing_inv_cancel_left _ _ K').symm⟩
    have := matrix_linear_eq_of_mvpoly_poly_lem_364 u (X := 0) (T' := T) (by simp) 0 0 X 0
    simp only [mul_zero, add_zero, mul_one, sub_zero] at this
    exact ⟨_, ⟨(e0 W tac_step_4 X).1 a, (e0 W' g' X).1 b⟩, this⟩
  · have := d 0 z y
    rw [map_zero, mul_zero, add_zero, mul_one, p0] at this
    exact this ▸ Iff.rfl
end

end OptimalSubvarieties.MatrixLinearNs368
