import Proofs.ConvexMeasure.CoreArithmeticNs3214Size
import Proofs.MatrixLinear.PolynomialRingsNs120WittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace
namespace SmoothHypersurfaces.CoreArithmeticNs3214
namespace PolynomialRingsNs120
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {h : WittSubspaceLawsNs2 S} {r : ℕ} {b : Fin r → S}

theorem prod_mem_of_submodule_lem_12 {u : S} (hu : h.D u = 0) : u = h.H u + h.D (h.D' (h.G u)) := by
  have c : Commute h.D (h.D * h.D' + h.D' * h.D) := by
    show h.D * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D
    rw [mul_add, add_mul, ← mul_assoc, h.sq, mul_assoc h.D', h.sq, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have g : h.D (h.G u) = h.G (h.D u) := LinearMap.congr_fun (h.comm _ c).2 u
  have e : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  rw [g, hu, map_zero, map_zero, add_zero] at e
  exact e.symm

theorem polynomial_rings_exists_lem (f : IsFrame h b) (j : Fin r) : h.H (b j) = b j := by
  simp only [f.2, orthonormal_iff_ite.1 f.1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem IsSubmoduleIffPred (f : IsFrame h b) (j : Fin r) : h.D (b j) = 0 := by rw [← polynomial_rings_exists_lem f j]; exact LinearMap.congr_fun h.prop_fld_668 _

theorem matrix_linear_prop_lem_1924 (f : IsFrame h b) (i : Fin r) (u : S) : ⟪b i, h.D u⟫_ℂ = 0 := by
  rw [← polynomial_rings_exists_lem f i, h.val_fld_5090, show h.H (h.D u) = 0 from LinearMap.congr_fun h.HD u, inner_zero_right]

theorem sum_eq_lem_2258 (f : IsFrame h b) {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) (i : Fin r) : ⟪b i, x u⟫_ℂ = ∑ k, matrixDef b x i k * ⟪b k, u⟫_ℂ := by
  have e : ∀ v, x (h.D v) = h.D (x v) := fun v => (LinearMap.congr_fun c v).symm
  rw [congrArg x (prod_mem_of_submodule_lem_12 hu), map_add, e, inner_add_right, matrix_linear_prop_lem_1924 f, add_zero, f.2, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem tac_step_34 {x : Module.End ℂ S} (c : Commute h.D x) {u : S} (hu : h.D u = 0) : h.D (x u) = 0 := by
  have e : h.D (x u) = x (h.D u) := LinearMap.congr_fun c u
  rw [e, hu, map_zero]

theorem hom (f : IsFrame h b) {A : Type} [CommRing A] [Algebra ℂ A] (m : A →ₐ[ℂ] Module.End ℂ S) (c : ∀ ξ, Commute h.D (m ξ)) :
    ∃ θ : A →+* Matrix (Fin r) (Fin r) ℂ, ∀ ξ, matrixDef b (m ξ) = θ ξ := by
  have ap : ∀ (x : Module.End ℂ S) i j, matrixDef b x i j = ⟪b i, x (b j)⟫_ℂ := fun _ _ _ => rfl
  refine ⟨⟨⟨⟨fun ξ => matrixDef b (m ξ), Matrix.ext fun i j => ?_⟩, fun ξ η => Matrix.ext fun i j => ?_⟩, Matrix.ext fun i j => ?_, fun ξ η => Matrix.ext fun i j => ?_⟩, fun _ => rfl⟩
  · rw [ap, map_one, Module.End.one_apply, orthonormal_iff_ite.1 f.1, Matrix.one_apply]
  · simp only [Matrix.mul_apply, map_mul, ap (m η), ap (m ξ * m η), Module.End.mul_apply]
    exact sum_eq_lem_2258 f (c ξ) (tac_step_34 (c η) (IsSubmoduleIffPred f j)) i
  · simp only [ap, map_zero, LinearMap.zero_apply, inner_zero_right, Matrix.zero_apply]
  · simp only [ap, map_add, LinearMap.add_apply, inner_add_right, Matrix.add_apply]

theorem matrix_exists_lem_184 (f : IsFrame h b) (y : Module.End ℂ S) : matrixDef b (h.D * y + y * h.D) = 0 := Matrix.ext fun i j => by
  show ⟪b i, h.D (y (b j)) + y (h.D (b j))⟫_ℂ = 0
  rw [IsSubmoduleIffPred f, map_zero, add_zero, matrix_linear_prop_lem_1924 f]

theorem polynomial_rings_exists_lem_458 (f : IsFrame h b) {x : Module.End ℂ S} (c : Commute h.D x) (h0 : matrixDef b x = 0) {u : S} (hu : h.D u = 0) : ∃ v, x u = h.D v := by
  have a : h.H (x u) = 0 := by
    rw [f.2]
    exact Finset.sum_eq_zero fun i _ => by simp only [sum_eq_lem_2258 f c hu i, h0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_smul]
  have := prod_mem_of_submodule_lem_12 (tac_step_34 c hu)
  rw [a, zero_add] at this
  exact ⟨_, this⟩
end PolynomialRingsNs120

theorem polynomial_rings_eq_lem_3228 : IsDerivEqZeroPred6 → IsArtinGaloisIffPred110 → Closed2 → ConvexMeasureNs86 := by
  intro sh matrix_linear_le_lem_2338 cl n S _ _ M d r F h b d1 hF hD f
  have c : ∀ ξ, Commute h.D (M.m ξ) := fun ξ => by rw [hD]; exact (sh n S M F ξ).1.derivCoeffNatDegDef
  obtain ⟨θ, hθ⟩ := PolynomialRingsNs120.hom f M.m c
  obtain ⟨-, -, -, s1, s2⟩ := sh n S M F 0
  obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_le_lem_2338 n d F d1 hF.1
  have k : ∀ i, θ (pderiv i F) = 0 := fun i => by rw [← hθ, s1 i, ← hD, PolynomialRingsNs120.matrix_exists_lem_184 f]
  refine ⟨fun ξ η => ?_, fun ξ hξ => ⟨?_, fun h0 => by_contra fun mvpoly_poly_eq_lem_1152 => ?_, fun ht => ?_⟩⟩
  · rw [hθ, hθ]
    exact (Commute.all ξ η).map θ
  · rw [hθ]
    exact PolynomialRingsNs120.witt_subspace_exists_lem_2 θ k d1 (witt_subspace_eq_lem_3180 (witt_subspace_eq_lem_2272.1 hF.2)) hξ
  · obtain ⟨u, u0, u1⟩ := cl n S M d F ξ d1 hF.1 hξ mvpoly_poly_eq_lem_1152
    rw [← hD] at u0 s2
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := PolynomialRingsNs120.polynomial_rings_exists_lem_458 f (c ξ) h0 u0
    rw [core_arithmetic_eq_lem_15176, s2] at u1
    exact zero_ne_one u1
  rw [hθ]
  exact PolynomialRingsNs120.deriv_sum_eq_zero_lem θ k ht
end SmoothHypersurfaces.CoreArithmeticNs3214
