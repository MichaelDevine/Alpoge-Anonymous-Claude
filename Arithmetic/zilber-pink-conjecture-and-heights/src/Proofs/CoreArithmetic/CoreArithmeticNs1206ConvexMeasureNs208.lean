import Proofs.CoreArithmetic.CoreArithmeticNs1206PolynomialRingsLe
import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearNs2206

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
open Matrix CoreArithmeticNs2402
open PolynomialRingsNs1684 (ArtinGaloisNs1828)

section ConvexMeasureNs1968
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : MatrixLinearNs2886 n W} {μ η : (MatrixLinearNs2886 n K)ˣ}
variable (n K) in
def ConvexMeasureNs208 : Subgroup (MatrixLinearNs2886 n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem abs_le_lem_1330 (x) (h : x ∈ ConvexMeasureNs208 K n) : matrix_linear_le_lem_562 σ x ∈ ConvexMeasureNs208 K n := let ⟨_, a⟩ := h; ⟨_, by rw [combinatorics_graph_eq_lem_1978, a, diagonal_map (map_zero σ)]⟩
theorem deriv_coeff_abs_mem_lem (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem core_arithmetic_iff_lem_394 {h x : (MatrixLinearNs2886 n K)ˣ} {b : MatrixLinearNs2886 n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (matrix_linear_le_lem_562 σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← combinatorics_graph_eq_lem_1978, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem core_arithmetic_iff_lem_504 (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (MatrixLinearNs2886 n K)ˣ) (g : (MatrixLinearNs2886 n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * matrix_linear_le_lem_562 σ h = (matrix_linear_le_lem_562 ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← combinatorics_graph_eq_lem_1978, ← combinatorics_graph_eq_lem_1978, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem matrix_linear_eq_lem_13202 (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (MatrixLinearNs2886 n W)ˣ} (E : η⁻¹ * ((matrix_linear_le_lem_562 ι g)⁻¹ * μ) * matrix_linear_le_lem_562 σ η = (matrix_linear_le_lem_562 ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← complexAnalyticDef_6 hσ, hμ, hγ, matrix_sum_eq_lem_194, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (MatrixLinearNs2886 n K)ˣ => π • z • x.1) (show μ⁻¹ * matrix_linear_le_lem_562 ι g' * η⁻¹ = matrix_linear_le_lem_562 σ η⁻¹ * (μ⁻¹ * matrix_linear_le_lem_562 ι g) by
      rw [← inv_inv (matrix_linear_le_lem_562 ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem matrix_mem_lem_74 (τ : K ≃+* K) (x : (MatrixLinearNs2886 n K)ˣ) : matrix_linear_le_lem_562 τ.toRingHom (matrix_linear_le_lem_562 τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end ConvexMeasureNs1968

variable {n l p N : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem matrix_linear_mem_lem_1398 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : CoreArithmeticNs1920 n R} (hg : g ∈ MatrixLinearNs1452.G H Λ A) : g.map φ ∈ MatrixLinearNs1452.G H Λ A' :=
  (sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u a b => Submonoid.mem_comap.2 (by
      rw [MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154]; exact MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν (h _ a) (h _ b))))
    (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b c d => Submonoid.mem_comap.2 (by rw [MatrixLinearNs1452.matrix_eq_lem_446 φ h2]; exact MatrixLinearNs1452.matrix_linear_le_lem_2054 a b (h _ d))) :
      _ ≤ (MatrixLinearNs1452.G H Λ A').comap φ.mapMatrix) hg
theorem matrix_linear_prop_lem_1686 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H R) {g : CoreArithmeticNs1920 n R} (hg : g ∈ MatrixLinearNs1452.G H Λ A) : IsArtinGaloisNeZeroPred6 H Λ g :=
  ⟨γ.matrix_linear_prop_lem_1686 hg, fun i j e => by_contra fun z => e ((γ.matrix_linear_le_lem_1216 hg).2 i j z)⟩
theorem core_arithmetic_eq_of_inj_lem_56 {φ : R →+* R'} (hφ : Function.Injective φ) (γ : MatrixLinearNs1452.ArtinGaloisNs636 H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (CoreArithmeticNs1920 n R')ˣ}
    (hg : g.1 ∈ MatrixLinearNs1452.G H Λ A') : ∃ k : (CoreArithmeticNs1920 n R)ˣ, IsArtinGaloisNeZeroPred6 H Λ k.1 ∧ matrix_linear_le_lem_562 φ k = g := by
  have : MatrixLinearNs1452.G H Λ A' ≤ (MatrixLinearNs1452.G H Λ ⊤).map φ.mapMatrix := sup_le (MatrixLinearNs1452.polynomial_rings_le_lem_1844 fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.tensorPower ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_494 ν trivial trivial),
      (MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 φ ν _).trans (congrArg _ (Units.ext hx))⟩) (MatrixLinearNs1452.core_arithmetic_le_lem_1444 fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, MatrixLinearNs1452.matrix_linear_le_lem_2054 a b trivial, MatrixLinearNs1452.matrix_eq_lem_446 φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.matrix_linear_prop_lem_1686 a).1
  exact ⟨k, matrix_linear_prop_lem_1686 γ a, Units.ext e⟩
variable (Λ A) in
def coreArithmeticDef_302 (γ : MatrixLinearNs1452.ArtinGaloisNs636 H R) : Subgroup (CoreArithmeticNs1920 n R)ˣ where
  carrier := {g | g.1 ∈ MatrixLinearNs1452.G H Λ A}
  one_mem' := (MatrixLinearNs1452.G H Λ A).one_mem
  mul_mem' := (MatrixLinearNs1452.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.matrix_linear_exists_lem_162 h; Eq.mpr (congrArg (· ∈ MatrixLinearNs1452.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def coreArithmeticDef_2424 (ν : Fin l → ℤ) (u : Rˣ) : (CoreArithmeticNs1920 n R)ˣ :=
  ⟨H.tensorPower ν u, H.tensorPower (-ν) u, by rw [MatrixLinearNs1452.core_arithmetic_eq_lem_15122]; simp [ArtinGaloisNs1828.tensorPower], by rw [MatrixLinearNs1452.core_arithmetic_eq_lem_15122]; simp [ArtinGaloisNs1828.tensorPower]⟩
theorem core_arithmetic_eq_lem_20380 (ν μ) (u : Rˣ) : coreArithmeticDef_2424 H (ν + μ) u = coreArithmeticDef_2424 H ν u * coreArithmeticDef_2424 H μ u := Units.ext (MatrixLinearNs1452.core_arithmetic_eq_lem_15122 ν μ u).symm
theorem det_inj_exists_lem (φ : R →+* R') (ν) (u : Rˣ) : matrix_linear_le_lem_562 φ (coreArithmeticDef_2424 H ν u) = coreArithmeticDef_2424 H ν (Units.map φ u) := Units.ext (MatrixLinearNs1452.convex_measure_eq_of_matrix_lem_154 φ ν u)
theorem witt_subspace_prop_lem_944 {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (matrix_linear_mem_lem_2370 H.L R).det) {η : (CoreArithmeticNs1920 n R')ˣ} (a : IsArtinGaloisNeZeroPred6 H Λ η.1) {γ' : CoreArithmeticNs1920 n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : CoreArithmeticNs1920 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ CoreArithmeticNs3786 p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : CoreArithmeticNs1920 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(matrix_linear_mem_lem_2370 H.L R)⁻¹ * (γ'ᵀ * matrix_linear_mem_lem_2370 H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', ideal_matrix_prime_exists_lem, transpose_smul, smul_mul_assoc, matrix_linear_eq_lem_11010 a, mul_smul_comm, ← mul_assoc,
      ← ideal_matrix_prime_exists_lem φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := linear_recurrence_eq_lem_872 a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [matrix_sum_eq_lem_194, Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50, e, smul_mulVec, L.matrix_linear_eq_zero_lem_1314, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [matrix_sum_eq_lem_194, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem core_arithmetic_mem_lem_1062 (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.matrixDetDef_36 _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.matrixDetDef_36 _).symm)
theorem core_arithmetic_eq_lem_10070 (e : Loc p) : (coeffDef_30 p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (coreArithmeticDef_2424 e.H e.μ e.ϖ)⁻¹.1 := by
  rw [linear_recurrence_eq_lem_474, coeffDef_30, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [deriv_coeff_abs_mem_lem _ (polynomial_rings_le_lem_1686 e.toPolynomialRingsNs1658 i), ← dotProduct_neg]; rfl
theorem core_arithmetic_eq_lem_11304 (e : Loc p) (ν) : matrix_linear_le_lem_562 e.σ.toRingHom (coreArithmeticDef_2424 e.H ν e.ϖ) = coreArithmeticDef_2424 e.H ν e.ϖ :=
  (det_inj_exists_lem _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs1206
