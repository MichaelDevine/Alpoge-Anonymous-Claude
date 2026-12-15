import Proofs.LinearRecurrence.CoreArithmeticNs300LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset
variable {n : ℕ} {Z R : Type} [CommRing Z] [Algebra ℚ Z] {ψ a x y : M n ℚ} {X Y : M n Z}
variable (ψ) in
def matrix_linear_le_lem_12 : M n Z →ₗ[Z] M n Z := LinearMap.mulLeftRight Z (up Z ψ⁻¹, up Z ψ) ∘ₗ (transposeLinearEquiv _ _ Z Z).toLinearMap
theorem finrank_lt_lem_72 (X : M n Z) : matrix_linear_le_lem_12 ψ X = up Z ψ⁻¹ * Xᵀ * up Z ψ := rfl
theorem polynomial_rings_eq_lem_6472 {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (X : M n Z) : f.mapMatrix (matrix_linear_le_lem_12 ψ X) = matrix_linear_le_lem_12 ψ (f.mapMatrix X) := by
  rw [finrank_lt_lem_72, map_mul, map_mul, matrix_eq_lem_1210, matrix_eq_lem_1210]; rfl
theorem matrix_linear_eq_lem_2800 (x : M n ℚ) : matrix_linear_le_lem_12 ψ (up Z x) = up Z (matrix_linear_le_lem_12 ψ x) := (polynomial_rings_eq_lem_6472 (algebraMap ℚ Z) x).symm
def CoreArithmeticNs2466 (ψ : M n ℚ) : Prop := ψᵀ = -ψ ∧ ψ.det ≠ 0
section
variable (h : CoreArithmeticNs2466 ψ)
include h
theorem CoreArithmeticNs2466.i : up Z ψ * up Z ψ⁻¹ = 1 := by rw [← map_mul, mul_nonsing_inv _ h.2.isUnit, map_one]
theorem CoreArithmeticNs2466.i' : up Z ψ⁻¹ * up Z ψ = 1 := mul_eq_one_comm.1 h.i
theorem CoreArithmeticNs2466.iff : matrix_linear_le_lem_12 ψ X = Y ↔ Xᵀ * up Z ψ = up Z ψ * Y :=
  ⟨fun e => by rw [← e, finrank_lt_lem_72, ← mul_assoc, ← mul_assoc, h.i, one_mul], fun e => by rw [finrank_lt_lem_72, mul_assoc, e, ← mul_assoc, h.i', one_mul]⟩
theorem CoreArithmeticNs2466.mvpoly_poly_eq_lem : matrix_linear_le_lem_12 ψ (1 : M n Z) = 1 := h.iff.2 (by simp)
theorem CoreArithmeticNs2466.mul (X Y : M n Z) : matrix_linear_le_lem_12 ψ (X * Y) = matrix_linear_le_lem_12 ψ Y * matrix_linear_le_lem_12 ψ X :=
  h.iff.2 (by rw [transpose_mul, mul_assoc, h.iff.1 rfl, ← mul_assoc, h.iff.1 rfl, mul_assoc])
theorem CoreArithmeticNs2466.mvpoly_poly_det_exists_lem_2 (X : M n Z) : matrix_linear_le_lem_12 ψ (matrix_linear_le_lem_12 ψ X) = X := h.iff.2 (neg_injective (by
  simpa only [transpose_mul, transpose_transpose, ← linear_recurrence_eq_lem_760, h.1, map_neg, neg_mul, mul_neg] using
    congrArg transpose (h.iff.1 (rfl : matrix_linear_le_lem_12 ψ X = _)).symm))
theorem CoreArithmeticNs2466.mvpoly_poly_eq_lem_4 (X : M n Z) : (matrix_linear_le_lem_12 ψ X).trace = X.trace := by rw [finrank_lt_lem_72, trace_mul_cycle, h.i, one_mul, trace_transpose]
theorem CoreArithmeticNs2466.det (X : M n Z) : (matrix_linear_le_lem_12 ψ X).det = X.det := by rw [finrank_lt_lem_72, det_mul_comm, ← mul_assoc, h.i, one_mul, det_transpose]
theorem CoreArithmeticNs2466.threeSiteGhzOrWittVar : Xᵀ * up Z ψ * X = up Z ψ ↔ matrix_linear_le_lem_12 ψ X * X = 1 := by
  rw [h.iff.1 rfl, mul_assoc, (IsUnit.of_mul_eq_one _ h.i).mul_eq_left]
theorem CoreArithmeticNs2466.polynomialRingsDef_124 (s : matrix_linear_le_lem_12 ψ Y = -Y) (c : Commute Y X) : Commute Y (matrix_linear_le_lem_12 ψ X) := neg_injective (by
  simpa only [h.mul, s, neg_mul, mul_neg] using congrArg (matrix_linear_le_lem_12 ψ) c.symm.eq)
end
def B (a : M n ℚ) : Subalgebra ℚ (M n ℚ) := (Subalgebra.centralizer ℚ {a}).copy {x | Commute a x} (Set.ext fun x => by
  simp [Set.mem_centralizer_iff, Commute, SemiconjBy])
structure SchemesCurvesNs450 (ψ a : M n ℚ) : Prop where
  sk : CoreArithmeticNs2466 ψ
  as : matrix_linear_le_lem_12 ψ a = -a
  a0 : a ≠ 0
  polynomialRingsDef_528 : ∀ c, (∀ x ∈ B a, Commute x c) → c ∈ Algebra.adjoin ℚ {a} ∧ (c ≠ 0 → IsUnit c)
  nd : CombinatoricsGraphNs1088 (B a).toSubmodule
theorem primeDef_224 (m : x ∈ B a) : ∀ y ∈ (B a).toSubmodule, x * y ∈ (B a).toSubmodule ∧ y * x ∈ (B a).toSubmodule :=
  fun _ k => ⟨(B a).mul_mem m k, (B a).mul_mem k m⟩
theorem SchemesCurvesNs450.core_arithmetic_eq_lem_90 (f : SchemesCurvesNs450 ψ a) (c : ∀ x ∈ B a, Commute x y) (z : y ≠ 0) : ∃ y', y * y' = 1 ∧ ∀ x ∈ B a, Commute x y' := by
  obtain ⟨u, rfl⟩ := (f.polynomialRingsDef_528 y c).2 z
  exact ⟨_, u.mul_inv, fun x m => (c x m).units_inv_right⟩
theorem SchemesCurvesNs450.nu_2 (f : SchemesCurvesNs450 ψ a) : ∃ (k : ℕ) (b b' : Fin k → M n ℚ) (ν : M n ℚ), LinearRecurrenceNs138 (B a).toSubmodule b b' ∧
    (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ ∀ x ∈ B a, Commute x ν := by
  obtain ⟨k, b, b', h, o⟩ := abs_le_lem_2302 f.nd
  obtain ⟨t, ht⟩ : ∃ t : M n ℚ →ₗ[ℚ] M n ℚ, ∀ y, ∑ i, b i * y * b' i = t y :=
    ⟨∑ i, LinearMap.mulLeftRight ℚ (b i, b' i), fun y => by simp⟩
  have c : ∀ y, ∀ x ∈ B a, Commute x (t y) := fun y x m => ht y ▸ h.polynomialRingsDef_124 (primeDef_224 m) y
  have n0 : (1 : M n ℚ) ≠ 0 := fun e => f.a0 (by rw [← mul_one a, e, mul_zero])
  obtain ⟨r, r1, r2⟩ := f.core_arithmetic_eq_lem_90 (c 1) fun e => n0 (by
    have := congrArg trace ((ht 1).trans e)
    simp only [mul_one, trace_sum, trace_mul_comm (b _), o, trace_zero, sum_const, card_fin, nsmul_eq_mul, Nat.cast_eq_zero] at this
    subst this
    exact (h.e 1 (B a).one_mem).symm)
  refine (f.core_arithmetic_eq_lem_90 (y := ∑ k, t (b k) * b' k) (fun x m => ?_) fun e => n0 ?_).elim fun ν k => ⟨_, b, b', ν, h, by simpa only [ht] using k.1, k.2⟩
  · have u : ∀ y, t (x * y) = t (y * x) := fun y => by
      simpa only [← ht, mul_assoc, LinearMap.compl₂_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply] using
        h.sum_eq_lem_588 ((LinearMap.mul ℚ _).compl₂ (LinearMap.mulLeft ℚ y)) (primeDef_224 m)
    have v := h.core_arithmetic_eq_lem_20328 (LinearMap.mul ℚ _ ∘ₗ t) (primeDef_224 m)
    simp only [u, h.sum_eq_lem_588 (LinearMap.mul ℚ _ ∘ₗ t) (primeDef_224 m), LinearMap.comp_apply] at v
    have w := h.sum_eq_lem_588 (LinearMap.mul ℚ _ ∘ₗ t) (primeDef_224 m)
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', ← mul_assoc, ← (c _ x m).eq] at v w
    simpa only [Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc] using w.symm.trans v
  let F : M n ℚ →ₗ[ℚ] M n ℚ := ∑ i, (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ (b' i)).smulRight (t (b i) * r)
  have PolynomialRingsNs1186 : ∀ y, F y = t (∑ i, (b' i * y).trace • b i) * r := fun y => by simp [F, sum_mul]
  have MatrixLinearNs1124 : ∀ y, (∀ x ∈ B a, Commute x y) → F y = y := fun y u => by
    rw [PolynomialRingsNs1186, h.e y (u a (Commute.refl a)), ← ht, sum_congr rfl fun i _ => by rw [(u _ (h.m i)).eq, ← mul_one (b i), mul_assoc],
      ← mul_sum, ht, mul_assoc, r1, mul_one]
  rw [← MatrixLinearNs1124 1 fun x _ => .one_right x, (LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := F) (LinearMap.ext fun y =>
    MatrixLinearNs1124 _ fun x m => PolynomialRingsNs1186 y ▸ (c _ x m).mul_right (r2 x m))).1 ?_, LinearMap.zero_apply]
  simpa [F, LinearMap.trace_smulRight, mul_sum, trace_mul_comm (b' _), trace_mul_comm r, mul_assoc, (r2 _ (h.m' _)).eq]
    using congrArg (fun y => (r * y).trace) e

variable [StarRing Z] [Ring R] [Algebra ℚ R] [StarRing R] [Algebra Z R] [IsScalarTower ℚ Z R] [StarModule Z R]
abbrev IsPolynomialRingsExistsPred102 : M n Z →+* M n Z := (starRingEnd Z).mapMatrix
theorem matrix_linear_eq_lem_2776 (z : Z) (X : M n Z) : IsPolynomialRingsExistsPred102 (z • X) = star z • IsPolynomialRingsExistsPred102 X := Matrix.ext fun _ _ => star_mul' _ _
theorem core_arithmetic_eq_lem_14122 (X : M n Z) : IsPolynomialRingsExistsPred102 (IsPolynomialRingsExistsPred102 X) = X := Matrix.ext fun _ _ => star_star _
variable (ψ a) in
structure ArtinGaloisNs3002 (κ : M n ℚ →ₗ[ℚ] R) : Prop where
  one : κ 1 = 1
  mul : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y
  st : ∀ {x}, x ∈ B a → κ (matrix_linear_le_lem_12 ψ x) = star (κ x)
  artin_galois_eq_of_matrix_lem : ∀ x, (∀ y ∈ B a, Commute (κ y) x) → ∀ y, Commute y x
variable (ψ a) in
structure CoreArithmeticNs1748 (κ : M n ℚ →ₗ[ℚ] R) (s : R →ₗ[Z] M n Z) (π : M n Z →ₗ[Z] R) : Prop where
  matrix_linear_le_lem_2338 : ∀ x y, s (x * y) = s x * s y
  sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y
  mvpolyPolyIdealDef_138 : ∀ x, π (s x) = x
  pm : ∀ {X}, Commute (up Z a) X → ∀ Y, π (X * Y) = π X * π Y
  pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y
  prop_fld_1730 : ∀ {X}, Commute (up Z a) X → π (matrix_linear_le_lem_12 ψ (IsPolynomialRingsExistsPred102 X)) = star (π X)
  prop_fld_2304 : ∀ x, s (star x) = matrix_linear_le_lem_12 ψ (IsPolynomialRingsExistsPred102 (s x))
theorem mvpolyPolyDef_720 {ι : Type} [Fintype ι] {b b' : ι → M n ℚ} {ν : M n ℚ} (f : SchemesCurvesNs450 ψ a) (h : LinearRecurrenceNs138 (B a).toSubmodule b b')
    (n1 : (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1) (polynomial_rings_not_lem_24 : ∀ x ∈ B a, Commute x ν) {κ : M n ℚ →ₗ[ℚ] R} (k : ArtinGaloisNs3002 ψ a κ)
    (inj : Function.Injective (algebraMap Z R)) (artin_galois_eq_of_matrix_lem : ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x) :
    ∃ s π, CoreArithmeticNs1748 (Z := Z) ψ a κ s π ∧ ∀ x, algebraMap Z R (s x).trace = ∑ i, κ (b i) * x * κ (b' i * ν) := by
  have matrix_linear_le_lem_1332 : ν ∈ B a := polynomial_rings_not_lem_24 a (Commute.refl a)
  have m : ∀ i, b i ∈ B a := h.m
  have m' : ∀ i, b' i ∈ B a := h.m'
  let β := fun x : R => ((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeftRight ℚ (x, κ ν))).compl₁₂ κ κ
  have hβ : ∀ x u v, β x u v = κ u * (x * κ v * κ ν) := fun _ _ _ => rfl
  have zc : ∀ c ∈ B a, (∀ x ∈ B a, Commute x c) → ∀ y, Commute y (κ c) := fun c p q =>
    k.artin_galois_eq_of_matrix_lem _ fun y r => (k.mul r p).symm.trans ((congrArg κ (q y r)).trans (k.mul p r))
  choose MatrixLinearNs2180 hT using fun x => artin_galois_eq_of_matrix_lem (∑ i, κ (b i) * (x * κ (b' i) * κ ν)) (k.artin_galois_eq_of_matrix_lem _ fun y p => by
    simpa only [hβ, Commute, SemiconjBy, mul_sum, sum_mul, mul_assoc, k.mul p (m _), k.mul (m' _) p, (zc ν matrix_linear_le_lem_1332 polynomial_rings_not_lem_24 (κ y)).eq]
      using h.core_arithmetic_eq_lem_20328 (β x) (primeDef_224 p))
  obtain ⟨T, rfl⟩ : ∃ T : R →ₗ[Z] Z, T = MatrixLinearNs2180 := ⟨⟨⟨MatrixLinearNs2180, fun x y => inj (by simp only [map_add, hT, mul_add, add_mul, sum_add_distrib])⟩,
    fun z x => inj (by simp only [RingHom.id_apply, smul_eq_mul, map_mul, hT, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_sum])⟩, rfl⟩
  have PolynomialRingsNs1186 : ∀ y ∈ B a, ∀ x, T (κ y * x) = T (x * κ y) := fun y p x => inj (by
    simpa only [hβ, hT, mul_assoc, k.mul p (m' _), k.mul (m _) p] using h.sum_eq_lem_588 (β x) (primeDef_224 p))
  obtain ⟨s, hs⟩ : ∃ s : R →ₗ[Z] M n Z, ∀ x, s x = ∑ i, T (κ (b' i) * x) • up Z (b i) :=
    ⟨∑ i, (T ∘ₗ LinearMap.mulLeft Z (κ (b' i))).smulRight (up Z (b i)), fun x => by simp⟩
  obtain ⟨π, hπ⟩ : ∃ π : M n Z →ₗ[Z] R, ∀ X, π X = ∑ i, (up Z (b' i) * X).trace • κ (b i) :=
    ⟨∑ i, (traceLinearMap _ Z Z ∘ₗ LinearMap.mulLeft Z (up Z (b' i))).smulRight (κ (b i)), fun x => by simp⟩
  let γ := fun x : R => LinearMap.mk₂ ℚ (fun u v : M n ℚ => T (κ v * x) • up Z u) (by simp) (by simp [smul_comm (T _)]) (by simp [add_mul, add_smul])
    (by simp)
  have sl : ∀ {y}, y ∈ B a → ∀ x, s (κ y * x) = up Z y * s x ∧ s (x * κ y) = s x * up Z y := fun p x => ⟨by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, mul_sum, mul_smul_comm, k.mul (m' _) p, mul_assoc] using (h.core_arithmetic_eq_lem_20328 (γ x) (primeDef_224 p)).symm, by
    simpa only [γ, LinearMap.mk₂_apply, hs, map_mul, sum_mul, smul_mul_assoc, k.mul p (m' _), mul_assoc, PolynomialRingsNs1186 _ p] using
      (h.sum_eq_lem_588 (γ x) (primeDef_224 p)).symm⟩
  have pl : ∀ {y}, y ∈ B a → ∀ X, π (up Z y * X) = κ y * π X := fun {y} p X => by
    have : ∑ i, (up Z (b' i) * X).trace • κ (y * b i) = ∑ i, (up Z (b' i * y) * X).trace • κ (b i) := h.core_arithmetic_eq_lem_20328 (LinearMap.mk₂ ℚ
      (fun u v : M n ℚ => (up Z v * X).trace • κ u) (by simp) (by simp [smul_comm (trace _)]) (by simp [add_mul, add_smul]) (by simp)) (primeDef_224 p)
    simpa only [hπ, map_mul, mul_sum, mul_smul_comm, k.mul p (m _), mul_assoc] using this.symm
  have pu : ∀ {y}, y ∈ B a → π (up Z y) = κ y := fun p => by
    simpa only [hπ, ← map_mul, matrix_eq_lem_480, algebraMap_smul, map_sum, map_smul] using congrArg κ (h.e _ p)
  have sp : ∀ {X}, Commute (up Z a) X → ∃ z : ι → Z, ∑ i, z i • up Z (b i) = X := fun c => ⟨_, h.sum_eq_of_submodule_lem_8 fun y p =>
    Algebra.commute_of_mem_adjoin_singleton_of_commute (by simpa [← AlgHom.map_adjoin_singleton] using ⟨y, (f.polynomialRingsDef_528 y p).1, rfl⟩ :
      up Z y ∈ Algebra.adjoin ℚ {up Z a}) c.symm⟩
  have mvpolyPolyIdealDef_138 : ∀ x, π (s x) = x := fun x => by
    have e : ∀ j, ∑ i, κ (b i) * (κ (b j) * (κ (b' i) * x * κ (b' j) * κ ν)) = x * κ ((∑ i, b i * b j * b' i) * b' j * ν) := fun j => by
      have c := fun x p => h.polynomialRingsDef_124 (primeDef_224 (x := x) p) (b j)
      rw [k.mul (mul_mem (c a (Commute.refl a)) (m' j)) matrix_linear_le_lem_1332, k.mul (c a (Commute.refl a)) (m' j), ← mul_assoc, ← mul_assoc,
        (zc _ (c a (Commute.refl a)) c x).eq]
      simp only [map_sum, k.mul (mul_mem (m _) (m _)) (m' _), k.mul (m _) (m _), sum_mul, ← mul_assoc]
    simp only [hs, map_sum, map_smul, pu (m _)]
    simp only [Algebra.smul_def, Algebra.commutes]
    simp only [hT, mul_sum]
    rw [sum_comm, sum_congr rfl fun j _ => e j, ← mul_sum, ← map_sum, ← sum_mul, n1, k.one, mul_one]
  have s1 : ∀ {X}, Commute (up Z a) X → ∀ x, s (π X * x) = X * s x ∧ s (x * π X) = s x * X := fun c x => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, sl (m _), and_self]
  have polynomialRingsDef_692 : ∀ x, Commute (up Z a) (s x) := fun x => (sl (Commute.refl a) x).1.symm.trans
    ((congrArg s (zc a (Commute.refl a) (fun _ p => Commute.symm p) x).symm).trans (sl (Commute.refl a) x).2)
  have prop_fld_1730 : ∀ {X}, Commute (up Z a) X → π (matrix_linear_le_lem_12 ψ (IsPolynomialRingsExistsPred102 X)) = star (π X) := fun c => by
    obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), matrix_linear_eq_lem_2776, matrix_eq_lem_1210, matrix_linear_eq_lem_2800, pu (f.sk.polynomialRingsDef_124 f.as (m _)), k.st (m _), star_sum, star_smul]
  have sa' : ∀ x, Commute (up Z a) (matrix_linear_le_lem_12 ψ (IsPolynomialRingsExistsPred102 (s x))) := fun x =>
    f.sk.polynomialRingsDef_124 (by rw [matrix_linear_eq_lem_2800, f.as, map_neg]) (by simpa only [matrix_eq_lem_1210] using (polynomialRingsDef_692 x).map IsPolynomialRingsExistsPred102)
  have matrix_linear_le_lem_2338 : ∀ x y, s (x * y) = s x * s y := fun x y => by rw [← (s1 (polynomialRingsDef_692 x) y).1, mvpolyPolyIdealDef_138]
  have e0 := (s1 (sa' 1) 1).2
  rw [prop_fld_1730 (polynomialRingsDef_692 1), mvpolyPolyIdealDef_138, star_one, mul_one] at e0
  have e1 : matrix_linear_le_lem_12 ψ (IsPolynomialRingsExistsPred102 (s 1)) = s 1 := by rw [e0, map_mul, f.sk.mul, polynomial_rings_eq_lem_6472, core_arithmetic_eq_lem_14122, f.sk.mvpoly_poly_det_exists_lem_2]
  refine ⟨s, π, ⟨matrix_linear_le_lem_2338, sl, mvpolyPolyIdealDef_138, fun c Y => ?_, pu, prop_fld_1730, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := sp c
    simp only [map_sum, map_smul, pu (m _), sum_mul, smul_mul_assoc, pl (m _)]
  · have := (s1 (sa' x) 1).1
    rwa [prop_fld_1730 (polynomialRingsDef_692 x), mvpolyPolyIdealDef_138, mul_one, ← e1, ← f.sk.mul, ← map_mul, ← matrix_linear_le_lem_2338, one_mul] at this
  have := congrArg (fun y => T (κ y * x)) (h.e' 1 (B a).one_mem)
  simp only [map_sum, map_smul, sum_mul, smul_mul_assoc, mul_one, k.one, one_mul, LinearMap.map_smul_of_tower] at this
  simp only [hs, trace_sum, trace_smul, matrix_eq_lem_480, smul_eq_mul, mul_comm (T _), ← Algebra.smul_def, this, hT, k.mul (m' _) matrix_linear_le_lem_1332, mul_assoc]

end PureShimura.CoreArithmeticNs300
