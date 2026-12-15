import Proofs.CombinatoricsGraph.XConvexMeasureEq
import Proofs.CoreArithmetic.XSumEq1508

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1454.X
open Matrix Filter Topology
theorem complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4 := by
  rintro p _ S S' f κ _ _ ρ ρ' Θ hf h ⟨B, B', C, N, hN, e, hB⟩
  obtain ⟨N', hN', h'⟩ := h N hN
  have polynomial_rings_iff_lem_218 : ∀ X Y : Matrix κ κ S.Λ, (X * Y).map f = X.map f * Y.map f := fun X Y => by ext i j; simp [Matrix.mul_apply]
  have f1 : (1 : Matrix κ κ S.Λ).map f = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have matrixLinearDef_580 : ∀ X : Matrix κ κ ℚ_[p], (S.up X).map f = S'.up X := fun X => by ext i j; simp [ConvexMeasureNs860.up]
  refine ⟨B.map f, B'.map f, C, N', hN', by rw [← polynomial_rings_iff_lem_218, e, f1], fun σ hσ => ?_⟩
  obtain ⟨g, hg, a, b, c⟩ := h' σ hσ
  have fa : (B.map f).map (S'.a σ) = (B.map (S.a g)).map f := by ext i j; simp [c]
  have hz : S'.z σ = S.z g := by simp [ConvexMeasureNs860.z, b]
  rw [a, fa, ← matrixLinearDef_580, hz]
  refine ⟨fun i j τ hτ => ?_, ?_⟩
  · obtain ⟨g', hg', -, -, c'⟩ := h' τ hτ
    rw [← polynomial_rings_iff_lem_218, ← polynomial_rings_iff_lem_218, Matrix.map_apply, ← c', (hB g hg).1 i j g' hg']
  · rw [← polynomial_rings_iff_lem_218, ← polynomial_rings_iff_lem_218, ← f1]
    intro i j
    have := (hf _).trans ((hB g hg).2 i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, map_sub, map_smul] at this ⊢
    exact this
theorem deriv_coeff_abs_mem_lem {p : ℕ} [Fact p.Prime] (z : ℚ_[p]) (h0 : ‖z‖ ≤ 1) (h1 : ‖z + 1‖ = 1) (w : ℤ) : ‖(z + 1) ^ w - 1 - z * w‖ ≤ ‖z‖ ^ 2 := by
  have u0 : z + 1 ≠ 0 := norm_pos_iff.1 (h1 ▸ one_pos)
  have a : ∀ v : ℤ, ‖(v : ℚ_[p]) * z ^ 2‖ ≤ ‖z‖ ^ 2 := fun v => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one v)
  have e : ∀ v : ℤ, (z + 1) ^ (v + 1) - 1 - z * (v + 1 : ℤ) = ((z + 1) ^ v - 1 - z * v) * (z + 1) + v * z ^ 2 := fun v => by
    rw [zpow_add_one₀ u0]; push_cast; ring
  induction w using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_mul, h1, mul_one]) (a _))
  | pred n ih =>
    have := e (-n - 1)
    rw [sub_add_cancel] at this
    have e' := (sub_eq_iff_eq_add.2 this).symm
    rw [← mul_one ‖(z + 1) ^ (-(n : ℤ) - 1) - 1 - _‖, ← h1, ← norm_mul, e', sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by rw [norm_neg]; exact a _))
theorem norm_le_of_prime_lem_40 {p : ℕ} [Fact p.Prime] (S : ConvexMeasureNs860 p) (g : S.G) : ‖S.z g + 1‖ = 1 ∧ ‖S.z g‖ ≤ 1 := by
  have a : ‖((S.χ g : ℤ_[p]) : ℚ_[p])‖ = 1 := PadicInt.norm_units (S.χ g)
  refine ⟨by simpa [ConvexMeasureNs860.z] using a, ?_⟩
  rw [ConvexMeasureNs860.z, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a.le (by simp))
theorem matrix_eq_lem_1490 : IsMatrixLinearExistsPred184 := by
  rintro p _ S ζ A _ T κ _ _ ρ w ⟨N, hN, h⟩
  refine ⟨1, 1, 1, N, hN, Matrix.mul_one _, fun g hg => ?_⟩
  rw [matrix_eq_lem_2066, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, h g hg]
  refine ⟨fun i j k _ => by simp [ConvexMeasureNs860.up], fun i j => ?_⟩
  by_cases e : i = j
  · subst e
    have : (S.up (diagonal fun i => (S.z g + 1) ^ w i) - 1 - S.z g • diagonal fun i => (w i : S.Λ)) i i =
        algebraMap ℚ_[p] S.Λ ((S.z g + 1) ^ w i - 1 - S.z g * w i) := by
      simp only [ConvexMeasureNs860.up, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, diagonal_apply_eq, Matrix.one_apply_eq]
      rw [Algebra.smul_def, map_sub, map_sub, map_mul, map_one, map_intCast]
    rw [this, norm_algebraMap', one_mul]
    exact deriv_coeff_abs_mem_lem _ (norm_le_of_prime_lem_40 S g).2 (norm_le_of_prime_lem_40 S g).1 _
  · simp [ConvexMeasureNs860.up, e, Matrix.one_apply]
theorem sum_eq_lem_4 : IsMatrixLinearEqPred86 := by
  rintro H p _ S ζ A c T κ _ _ ρ Θ g hm hS
  obtain ⟨B, B', C, N, hN, e, hB⟩ := id hS
  have nN := (T.matrix_linear_prop_lem_2132 N hN).1
  have val_lt_lem_128 : ∀ h ∈ N, g⁻¹ * h * g ∈ N := fun h hh => by simpa using nN.conj_mem h hh g⁻¹
  refine H p S ζ A c T κ (fun h => ρ (g⁻¹ * h * g)) κ ρ (ρ g) _ _
    ⟨B.map (S.a g), B'.map (S.a g), C, N, hN, by rw [← core_arithmetic_eq_lem_12912, e, matrix_eq_lem_2066], fun h hh => ?_⟩ hS ⟨N, hN, fun h _ => ?_⟩
  · have a : (B.map (S.a g)).map (S.a h) = (B.map (S.a (g⁻¹ * h * g))).map (S.a g) := by
      rw [matrix_eq_lem_2958, matrix_eq_lem_2958]; congr 3; group
    have hz : S.z h = S.z (g⁻¹ * h * g) := by
      have : S.χ (g⁻¹ * h * g) = S.χ h := by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
      rw [ConvexMeasureNs860.z, ConvexMeasureNs860.z, this]
    obtain ⟨x, y⟩ := hB _ (val_lt_lem_128 h hh)
    rw [a, ← matrix_eq_lem_1210 S g (ρ _), hz]
    refine ⟨fun i j k hk => ?_, ?_⟩
    · rw [← core_arithmetic_eq_lem_12912, ← core_arithmetic_eq_lem_12912, Matrix.map_apply]
      conv_rhs => rw [← x i j _ (val_lt_lem_128 k hk)]
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    · rw [← core_arithmetic_eq_lem_12912, ← core_arithmetic_eq_lem_12912, ← matrix_eq_lem_2066 S g]
      intro i j
      have := (T.iso g _).le.trans (y i j)
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, map_sub, map_smul] at this ⊢
      exact this
  · rw [← hm.2 _ trivial _ trivial, ← hm.2 _ trivial _ trivial]; congr 1; group
end PureShimura.MatrixLinearNs1454.X
