import Proofs.ArtinGalois.AArtinGaloisIff

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs1442
open Matrix PureShimura PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : PolynomialRingsNs280} {L' : MatrixMatrixSumStruct m} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {J' : IsPolynomialRingsEqPred490 m ℝ}

theorem abs_mem_of_submodule_matrix_lem_2 {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (finrank_exists_lem_34 : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ matrix_linear_nonempty_lem_12 L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' matrix_linear_prop_of_mvpoly_poly_lem_2 L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ matrix_linear_nonempty_lem_12 D.L → u ∈ matrix_linear_nonempty_lem_12 L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [matrix_linear_eq_lem_7480, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have zmodDef_180 : D.X = absDef_232 D.L y '' matrixLinearDef_486 D.L y := (connectedComponentIn_eq h).trans (closed_eq_lem_2 h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (closed_eq_lem_2 h').1.le a
    obtain ⟨Y, -, d, -⟩ := matrix_linear_exists_lem_1332 h' c
    refine ⟨?_, l ((finrank_exists_lem_34 _).2 ⟨absDef_232 L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := matrix_linear_eq_lem_11282 (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [matrix_eq_lem_1910, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← artin_galois_eq_of_matrix_lem_90 (hr Y), ← mulVec_mulVec, ← d] at this
    convert cont_mem_lem_18 (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ matrixLinearDef_486 D.L y ∩ V, Φ *ᵥ (ψ (absDef_232 D.L y c - y) + J') + (y - Φ *ᵥ J') = absDef_232 D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (finrank_exists_lem_34 _).1 ((matrix_linear_iff_of_submodule_lem_54 h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := zmodDef_180.le a
  have i := b y m _ (l (b y m _ ((matrix_linear_iff_of_submodule_lem_54 h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : matrixDef_210 D.L y *ᵥ c' = -c' := d.1
    rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((convex_eq_lem_12.inter V.convex).isPreconnected.image (fun c => ψ (absDef_232 D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((cont_eq_lem_312 i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(matrix_linear_mem_lem_954 h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (zmodDef_180.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (matrix_linear_mem_lem_954 h₀).2]
theorem submodule_mem_lem_176 : ∀ x ∈ matrixLinearDef_666 U, ∀ x' ∈ matrixLinearDef_666 U, ad D.L ℝ x *ᵥ x' ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U) :=
  matrix_linear_mem_of_submodule_lem_100 fun x a x' b => submodule_iff_lem_144 (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem submodule_eq_lem_98 (h : D.Sub U) : Lie.Sub D.L (core_arithmetic_le_lem U) := fun x a w b => (Submodule.span_le (p := (core_arithmetic_le_lem U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (core_arithmetic_le_lem U).comap (B D.L (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 u)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 v)) ∈ core_arithmetic_le_lem U by rw [← inj_eq_lem_266, matrix_linear_eq_lem_6016]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.ConvexMeasureNs1540 U y)
include h
theorem schemes_curves_le_lem_428 : D.deriv_sum_eq_of_coeff_lem U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem submodule_exists_lem_98 : D.ArtinGaloisNs1668 (D.deriv_sum_eq_of_coeff_lem U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, schemes_curves_le_lem_428 h a, x', schemes_curves_le_lem_428 h b, rfl⟩,
  fun _ a => submodule_mem_lem_176 y h.2.2 _ (submodule_iff_lem_144 (schemes_curves_le_lem_428 h a))⟩
theorem matrix_linear_exists_lem_1352 {u} (m : u ∈ matrixLinearDef_666 U) : ∃ b ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U), u - b ∈ matrixLinearDef_666 (U ⊓ D.cen U) := by
  obtain ⟨b, i, j⟩ := complex_analytic_exists_of_submodule_lem _ (complex_analytic_eq_zero_lem_56 (submodule_exists_lem_98 h)) u
  have k := sub_mem m (matrix_linear_iff_lem_238.2 (schemes_curves_le_lem_428 h) i)
  exact ⟨b, i, submodule_eq_lem_226.ge ⟨k, matrix_linear_iff_lem_1038.2 fun x a => complex_analytic_eq_zero_lem_56 (abelian_heights_eq_lem_404 h) _ (matrix_linear_iff_lem_510 h.2.1 x a _ k) fun x' a' => by
    rw [matrix_eq_lem_1636, j _ (submodule_mem_lem_176 x a x' a'), neg_zero]⟩⟩
theorem matrix_linear_eq_zero_lem_294 {w} (m : w ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U)) (c : ∀ x ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ matrixLinearDef_666 U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := matrix_linear_exists_lem_1352 h a
    rw [matrix_eq_lem_1910, ← sub_add_cancel u b, mulVec_add, c b i, matrix_linear_iff_lem_1038.1 (submodule_eq_lem_226.le j).2 w (matrix_linear_iff_lem_238.2 (schemes_curves_le_lem_428 h) m), add_zero, neg_zero]
  refine complex_analytic_eq_zero_lem_56 (submodule_exists_lem_98 h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((submodule_iff_lem_198 (W := LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← matrix_linear_eq_lem_6016, ← neg_eq_zero, ← matrix_eq_lem_1636, k _ (submodule_iff_lem_144 a), zero_dotProduct]
  | zero => exact (show matrix_linear_prop_of_prime_lem_26 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact matrix_linear_eq_lem_13676 _ _ ▸ add_mem a b
  | smul t v _ a => exact (show matrix_linear_prop_of_prime_lem_26 (t • v) = (t : ℝ) • matrix_linear_prop_of_prime_lem_26 v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end MixedShimuraBounds.MatrixLinearNs1442
