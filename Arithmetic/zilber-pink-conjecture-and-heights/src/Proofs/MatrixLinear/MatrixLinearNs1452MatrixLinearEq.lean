import Proofs.CoreArithmetic.MatrixLinearNs1452MatrixLinearLe
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem matrix_linear_eq_zero_lem_428 (ν) (u : Rˣ) (i) : H.tensorPower ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.tensorPower ν u) := by
  rw [deriv_coeff_nat_deg_eq_lem_10]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [ArtinGaloisNs1828.tensorPower, e]
  · simp [ArtinGaloisNs1828.tensorPower, H.matrixLinearDef_1292 _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm, mul_assoc]
theorem matrix_linear_eq_lem_12336 (ν) (u : Rˣ) : MatrixLinearNs2814 H.L (H.tensorPower ν u) := polynomial_rings_prop_lem_102 fun i => by
  rw [matrix_linear_eq_zero_lem_428, ArtinGaloisNs1828.tensorPower, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, matrix_linear_eq_zero_lem_1314, smul_mul_assoc]
theorem core_arithmetic_eq_lem_826 (ν) (u v : Rˣ) : H.tensorPower ν u * H.tensorPower ν v = H.tensorPower ν (u * v) := by simp [ArtinGaloisNs1828.tensorPower, _root_.mul_zpow]
theorem core_arithmetic_eq_lem_15122 (ν μ) (u : Rˣ) : H.tensorPower ν u * H.tensorPower μ u = H.tensorPower (ν + μ) u := by simp [ArtinGaloisNs1828.tensorPower, _root_.zpow_add]
theorem core_arithmetic_eq_lem_22838 (ν) : H.tensorPower ν (1 : Rˣ) = 1 := by simp [ArtinGaloisNs1828.tensorPower]
theorem matrix_linear_lt_lem_144 {g : CoreArithmeticNs1920 n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem matrix_linear_eq_zero_lem_672 (ν) (u : Rˣ) (i) (a : R) : H.tensorPower ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.tensorPower ν u :=
  matrix_linear_lt_lem_144 (matrix_linear_eq_zero_lem_428 ν u i) a

theorem combinatorics_graph_exists_lem_2 {X Y : CoreArithmeticNs1920 n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : IsPolynomialRingsEqPred490 n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (core_arithmetic_le_lem_5742 : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (core_arithmetic_le_lem_1694 : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, core_arithmetic_le_lem_5742, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [core_arithmetic_le_lem_1694 rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def ConvexMeasureNs1494 (k : ℤ) : Submodule R (IsPolynomialRingsEqPred490 n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem matrix_linear_mem_lem_188 {k d : ℤ} {v : IsPolynomialRingsEqPred490 n R} (h : v ∈ ConvexMeasureNs1494 H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ ConvexMeasureNs1494 H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (matrix_linear_eq_zero_lem_1540 (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem matrix_linear_eq_zero_lem_264 {k : ℤ} {v : IsPolynomialRingsEqPred490 n R} (h : v ∈ ConvexMeasureNs1494 H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem matrix_linear_eq_zero_lem_576 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [deriv_coeff_nat_deg_eq_lem_10, show H.L.c i a i = 0 by omega]
theorem matrix_linear_mem_lem_176 (s) : Pi.single s (1 : R) ∈ ConvexMeasureNs1494 H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem MatrixLinearNs510.mvpoly_poly_eq_lem_14 (c : MatrixLinearNs510 H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.matrix_linear_eq_lem_3368
theorem MatrixLinearNs510.polynomial_rings_prop_lem_12 (c : MatrixLinearNs510 H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem MatrixLinearNs510.core_arithmetic_eq_lem_9840 (c : MatrixLinearNs510 H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.mvpoly_poly_eq_lem_14, neg_dotProduct, c.two]
theorem MatrixLinearNs510.matrix_linear_ne_zero_lem_6 (c : MatrixLinearNs510 H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.core_arithmetic_eq_lem_9840
theorem MatrixLinearNs510.z (c : MatrixLinearNs510 H i j m ν) {k v} (h : v ∈ ConvexMeasureNs1494 H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.IsMvpolyPolyCardExistsPred10 a; omega
theorem MatrixLinearNs510.matrix_linear_exists_lem_284 (c : MatrixLinearNs510 H i j m ν) (γ : ArtinGaloisNs636 H R) {μ : R} (log_sum_prod_exists_lem : 2 * μ = m) {k v} (h : v ∈ ConvexMeasureNs1494 H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← matrix_linear_eq_zero_lem_264 h fun k => k * μ, deriv_coeff_nat_deg_eq_lem_10, deriv_coeff_nat_deg_eq_lem_10]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.matrix_linear_le_of_matrix_lem_2 s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← log_sum_prod_exists_lem, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem ArtinGaloisNs636.coreArithmeticDef_20 (γ : ArtinGaloisNs636 H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem MatrixLinearNs510.mvpoly_poly_eq_lem (c : MatrixLinearNs510 H i j m ν) (γ : ArtinGaloisNs636 H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.polynomial_rings_prop_lem_12
  have core_arithmetic_eq_lem_9840 := c.core_arithmetic_eq_lem_9840
  have hj := c.matrix_linear_ne_zero_lem_6
  obtain ⟨μ, log_sum_prod_exists_lem, mu⟩ := γ.coreArithmeticDef_20 hm
  have z : ∀ {k v}, v ∈ ConvexMeasureNs1494 H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have matrix_linear_le_of_matrix_lem_2 : ∀ {k v}, v ∈ ConvexMeasureNs1494 H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.matrix_linear_exists_lem_284 γ log_sum_prod_exists_lem
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ ConvexMeasureNs1494 H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := matrix_linear_mem_lem_188 h core_arithmetic_eq_lem_9840
    have x1 := matrix_linear_le_of_matrix_lem_2 h
    have core_arithmetic_le_lem_5742 := matrix_linear_le_of_matrix_lem_2 h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at core_arithmetic_le_lem_5742
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (matrix_linear_mem_lem_188 h1 core_arithmetic_eq_lem_9840) (by omega)
    have := combinatorics_graph_exists_lem_2 (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← log_sum_prod_exists_lem]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (core_arithmetic_le_lem_5742.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at core_arithmetic_le_lem_5742; rw [core_arithmetic_le_lem_5742]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], ArtinGaloisNs1828.tensorPower, matrix_linear_eq_zero_lem_264 h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.matrix_linear_eq_lem_4884 hi a).mul (γ.matrix_linear_eq_lem_4884 hj b)
  have p2 := ((γ.matrix_linear_eq_lem_4884 hj (b * u⁻¹.1)).mul (matrix_linear_eq_lem_12336 ν u)).mul (γ.matrix_linear_eq_lem_4884 hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ ConvexMeasureNs1494 H R ν (H.wt s ⬝ᵥ ν) := matrix_linear_mem_lem_176
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := core_arithmetic_eq_lem_9840 ▸ sg j
    have s1 := matrix_linear_mem_lem_188 s0 c.two
    have s2 := matrix_linear_mem_lem_188 s1 c.two
    have matrix_linear_eq_lem_4104 := matrix_linear_le_of_matrix_lem_2 s0
    have mvpoly_poly_eq_lem_1986 := matrix_linear_le_of_matrix_lem_2 s1
    rw [matrix_linear_eq_zero_lem_576, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at matrix_linear_eq_lem_4104
    rw [matrix_linear_eq_lem_4104, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at mvpoly_poly_eq_lem_1986
    have d := fun k v (h : v ∈ ConvexMeasureNs1494 H R ν k) => matrix_linear_eq_zero_lem_264 h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, matrix_linear_eq_zero_lem_576, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, ArtinGaloisNs1828.tensorPower, d _ _ s0, d _ _ s1, d _ _ s2, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← log_sum_prod_exists_lem]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.tensorPower ν u * x H i (a * u⁻¹.1) = Q at *
  have deriv_norm_integral_le_lem_2 : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.matrix_linear_le_of_matrix_lem_2, p2.matrix_linear_le_of_matrix_lem_2, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ ConvexMeasureNs1494 H R ν 2) => top 2 le_rfl h (z (matrix_linear_mem_lem_188 h c.two) (by omega))
  have t1 := fun v (h : v ∈ ConvexMeasureNs1494 H R ν 1) => top 1 one_le_two h (z (matrix_linear_mem_lem_188 h c.two) (by omega))
  have t0 : ∀ v ∈ ConvexMeasureNs1494 H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := matrix_linear_mem_lem_188 h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (matrix_linear_mem_lem_188 h2 core_arithmetic_eq_lem_9840)) (by
      rw [mulVec_sub, matrix_linear_le_of_matrix_lem_2 h2, z (matrix_linear_mem_lem_188 h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, deriv_norm_integral_le_lem_2 (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have mkPlacedTensor : ∀ {k v}, v ∈ ConvexMeasureNs1494 H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := matrix_linear_le_of_matrix_lem_2 h
      rw [z (matrix_linear_mem_lem_188 h core_arithmetic_eq_lem_9840) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, deriv_norm_integral_le_lem_2 t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, sqrtNormIntegralDef⟩ := c.IsMvpolyPolyCardExistsPred10 s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [mkPlacedTensor h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (matrix_linear_mem_lem_188 h c.two)),
    mkPlacedTensor h (by omega) (by simpa using mu) (t1 _ (matrix_linear_mem_lem_188 h c.two)), t0 _ h, t1 _ h, t2 _ h]

end PureShimura.MatrixLinearNs1452
