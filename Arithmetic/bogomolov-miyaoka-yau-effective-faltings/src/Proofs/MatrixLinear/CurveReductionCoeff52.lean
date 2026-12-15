module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart2
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart13
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticEqPart2
public import Proofs.MatrixLinear.CurveReductionMatrixLinearNs2676

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial Arithmetic2.CurveReduction.WittSubspaceCarryNs
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [CoreArithmeticNs2252 k K]
  [CharP K p] [CommRing A] [Algebra (WittSubspaceCarryNs p k) A] {σ : WittSubspaceNs8} {x : σ.AbsVariant6 → WittSubspaceCarryNs p k}
  {M : CoreArithmeticNs3300 p k K A} {z : A}

namespace WittSubspaceNs8

abbrev coeffDef_52 {ι : Type} (x : ι → WittSubspaceCarryNs p k) : ι → k := fun l => wittSubspaceDef_76 (x l)

def matrixLinearDef_334 (x : σ.AbsVariant6 → WittSubspaceCarryNs p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (coreArithmeticDef_2572 x (σ.s a.1 a.2))

structure CoreArithmeticNs3212 (x : σ.AbsVariant6 → WittSubspaceCarryNs p k) (M : CoreArithmeticNs3300 p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (mvpolyPolyDef_326 x) = 0
  witt_subspace_eq_lem_2302 : MatrixLinearNs2520 (coeffDef_52 x) M.ArtinGaloisStruct12 (M.red z)

omit [IsAlgClosed k] in
theorem matrix_linear_eq_lem_2970 (x : σ.AbsVariant6 → WittSubspaceCarryNs p k) (c : σ.Γ) :
    coeff_nat_deg_mem_lem (mvpolyPolyDef_636 x c) = mvpolyPolyDef_636 (coeffDef_52 x) c := (polynomial_rings_eq_lem_166 wittSubspaceDef_76 x c).symm

omit [IsAlgClosed k] in
theorem matrix_linear_eq_lem_14076 (x : σ.AbsVariant6 → WittSubspaceCarryNs p k) (c : σ.Γ) (s : σ.CoreArithmeticStepNs2) :
    coeff_nat_deg_mem_lem (coreArithmeticDef_472 x c s) = coreArithmeticDef_472 (coeffDef_52 x) c s := (polynomial_rings_eq_lem_3174 wittSubspaceDef_76 x c s).symm

omit [IsAlgClosed k] [CharP K p] [CoreArithmeticNs2252 k K] in
private theorem matrix_linear_eq_lem_792 (c : σ.Γ) (j : Fin 3) :
    M.red (matrixLinearDef_334 x M.coord z (c, j)) =
      aevalAeval M.ArtinGaloisStruct12 (M.red z) (coreArithmeticDef_2572 (coeffDef_52 x) (σ.s c j)) := by
  rw [matrixLinearDef_334, M.core_arithmetic_eq_lem_23876, matrix_linear_eq_lem_14076]

omit [IsAlgClosed k] [CharP K p] [CoreArithmeticNs2252 k K] in
private theorem matrix_linear_eq_lem_12818 (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)) =
      aevalAeval M.ArtinGaloisStruct12 (M.red z) (σ.derivDef_90 (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c) := by
  have e1 : (fun c => (mvpolyPolyDef_636 x c).map (mapRingHom wittSubspaceDef_76)) = mvpolyPolyDef_636 (coeffDef_52 x) :=
    funext fun c => (polynomial_rings_eq_lem_166 wittSubspaceDef_76 x c).symm
  have e2 : (fun s => (coreArithmeticDef_2572 x s).map (mapRingHom wittSubspaceDef_76)) = coreArithmeticDef_2572 (coeffDef_52 x) :=
    funext fun s => (polynomial_rings_eq_lem_3174 wittSubspaceDef_76 x σ.polynomial_rings_eq_lem_6236 s).symm
  rw [M.core_arithmetic_eq_lem_23876, coeff_nat_deg_mem_lem, ← polynomial_rings_eq_lem_6674, e1, e2]

private theorem matrix_linear_eq_lem_1824 {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem Core.MatrixLinearStruct344 (h : Core x) {ξ υ : K} (hA : MatrixLinearNs2520 (coeffDef_52 x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (WittSubspaceCarryNs p k) A) (M : CoreArithmeticNs3300 p k K A) (z : A),
      M.ArtinGaloisStruct12 = ξ ∧ M.red z = υ ∧ CoreArithmeticNs3212 x M z := by
  obtain ⟨matrix_linear_eq_lem_8968, -, hy⟩ := hA.toMatrixLinearNs52.nat_deg_eq_lem_198.deriv_ne_zero_lem_48
  have e := matrix_linear_eq_lem_2970 x σ.polynomial_rings_eq_lem_6236
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := DerivStruct18 (G := mvpolyPolyDef_326 x) (x := ξ) (y := υ)
    (by rw [e]; exact matrix_linear_eq_lem_8968.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace CoreArithmeticNs3212

variable (h : CoreArithmeticNs3212 x M z)
include h

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem IsMvpolyPolyExistsPred114 : IsDerivCoeffExistsPred2 k M.ArtinGaloisStruct12 :=
  h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.1

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_ne_zero_lem_78 (c : σ.Γ) : M.red (matrixLinearDef_334 x M.coord z (c, 0)) ≠ 0 := by
  rw [matrix_linear_eq_lem_792]
  intro e
  apply h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.ne_zero c
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_14062 (c : σ.Γ) : IsUnit (matrixLinearDef_334 x M.coord z (c, 0)) :=
  M.prop_fld_2280 _ (h.matrix_linear_ne_zero_lem_78 c)

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_prop_lem_1424 (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.derivDef_90 (mvpolyPolyDef_636 x) (coreArithmeticDef_2572 x) c)) := by
  refine M.prop_fld_2280 _ ?_
  rw [matrix_linear_eq_lem_12818]
  intro e
  apply (h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.artin_galois_eq_lem_7100 c).deriv_nat_deg_ne_zero_lem
  rw [← h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.artin_galois_eq_lem_2582 c, artinGaloisDef_1272, derivDef_126, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_9086 (c : σ.Γ) (j : Fin 3) :
    matrixLinearDef_334 x M.coord z (c, j) * Ring.inverse (matrixLinearDef_334 x M.coord z (c, 0)) *
      aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s c 0)) = aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s c 0)) = matrixLinearDef_334 x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.matrix_linear_eq_lem_14062 c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_11422 (c : σ.Γ) (j : Fin 3) :
    M.red (matrixLinearDef_334 x M.coord z (c, j) * Ring.inverse (matrixLinearDef_334 x M.coord z (c, 0))) =
      σ.artinGaloisDef_798 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c j /
        σ.artinGaloisDef_798 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c 0 := by
  have hy := h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.deriv_ne_zero_lem_48.2.2
  rw [map_mul, M.core_arithmetic_eq_zero_lem_890, matrix_linear_eq_lem_792, matrix_linear_eq_lem_792, ← div_eq_mul_inv]
  simp only [artinGaloisDef_798, artinGaloisDef_1272, derivDef_126]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def artin_galois_eq_lem_7100 (h : CoreArithmeticNs3212 x M z) (c : σ.Γ) : ArtinGaloisNs228 M (matrixLinearDef_334 x M.coord z) where
  x := matrixLinearDef_334 x M.coord z (c, 1) * Ring.inverse (matrixLinearDef_334 x M.coord z (c, 0))
  y := matrixLinearDef_334 x M.coord z (c, 2) * Ring.inverse (matrixLinearDef_334 x M.coord z (c, 0))
  s := matrixLinearDef_334 x M.coord z (c, 0)
  G := mvpolyPolyDef_636 x c
  Q a := coreArithmeticDef_472 x c (σ.s a.1 a.2) * coreArithmeticDef_290 x c
  N := 4 * σ.coreArithmeticDef_362 + 1
  monic := nat_deg_eq_lem_10 x c
  aeval_eq_zero := (h.core.deriv_eq_zero_lem_76 h.aeval_eq_zero (h.matrix_linear_eq_lem_9086 c 1) (h.matrix_linear_eq_lem_9086 c 2)
    (h.matrix_linear_eq_lem_14062 c) (h.matrix_linear_prop_lem_1424 c)).1
  artin_galois_mem_lem_1372 := Submodule.subset_span ⟨(c, 0), rfl⟩
  submodule_mem_fld_2 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.matrix_linear_eq_lem_14062 c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  val_fld_6076 := h.matrix_linear_ne_zero_lem_78 c
  deriv_eq_lem_790 := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.deriv_eq_zero_lem_76 h.aeval_eq_zero (h.matrix_linear_eq_lem_9086 c 1)
      (h.matrix_linear_eq_lem_9086 c 2) (h.matrix_linear_eq_lem_14062 c) (h.matrix_linear_prop_lem_1424 c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.prop_fld_1860] at ha hs
    rw [map_mul]
    exact matrix_linear_eq_lem_1824 ha hs hU
  artin_galois_eq_lem_5068 := by
    rw [h.matrix_linear_eq_lem_11422 c 1, h.matrix_linear_eq_lem_11422 c 2]
    exact (h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.CombinatoricsGraphNs350 c).artin_galois_eq_lem_5068
  IsMvpolyPolyExistsPred114 := by
    rw [h.matrix_linear_eq_lem_11422 c 1]
    exact h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.nat_deg_eq_lem_198.IsMvpolyPolyExistsPred114 c

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_11646 (c : σ.Γ) : (h.artin_galois_eq_lem_7100 c).G = mvpolyPolyDef_636 x c := rfl

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_1500 (c : σ.Γ) : M.red (h.artin_galois_eq_lem_7100 c).x =
    σ.artinGaloisDef_1550 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c :=
  h.matrix_linear_eq_lem_11422 c 1

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_2034 (c : σ.Γ) : M.red (h.artin_galois_eq_lem_7100 c).y =
    σ.artinGaloisDef_428 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c :=
  h.matrix_linear_eq_lem_11422 c 2

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_dvd_lem_64 : (h.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).x = M.coord ∧ (h.artin_galois_eq_lem_7100 σ.polynomial_rings_eq_lem_6236).y = z := by
  have ev : ∀ {B B' : (WittSubspaceCarryNs p k)[X][Y]}, mvpolyPolyDef_326 x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.matrix_linear_eq_lem_14062 σ.polynomial_rings_eq_lem_6236
  have e1 := ev h.core.val_fld_3562
  have e2 := ev h.core.zmodDef_402
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 1)) *
      Ring.inverse (aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0))) hu, mul_one]
  · show aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 2)) *
      Ring.inverse (aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (coreArithmeticDef_2572 x (σ.s σ.polynomial_rings_eq_lem_6236 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_iff_lem_998 (c : σ.Γ) (P : CoreArithmeticNs226 k K) : (h.artin_galois_eq_lem_7100 c).CoreArithmeticNs3170 P ↔
    σ.IsArtinGaloisEqPred104 M.ArtinGaloisStruct12 (M.red z) (mvpolyPolyDef_636 (coeffDef_52 x)) (coreArithmeticDef_2572 (coeffDef_52 x)) c P := by
  rw [ArtinGaloisNs228.CoreArithmeticNs3170, h.matrix_linear_eq_lem_1500, h.matrix_linear_eq_lem_2034, h.matrix_linear_eq_lem_11646, matrix_linear_eq_lem_2970]

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem factor_zeros_in_closed_ball (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (coreArithmeticDef_2572 x s) =
    aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.core.deriv_eq_zero_lem_76 h.aeval_eq_zero (h.matrix_linear_eq_lem_9086 c 1)
    (h.matrix_linear_eq_lem_9086 c 2) (h.matrix_linear_eq_lem_14062 c) (h.matrix_linear_prop_lem_1424 c)
  exact ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem matrix_linear_eq_lem_3764 (c c' : σ.Γ) :
    (h.artin_galois_eq_lem_7100 c').x * aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s c' 0)) =
      aevalAeval (h.artin_galois_eq_lem_7100 c).x (h.artin_galois_eq_lem_7100 c).y (coreArithmeticDef_472 x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.factor_zeros_in_closed_ball c
  have h0 := core_arithmetic_eq_lem_15176 (σ.s c' 0)
  have h1 := core_arithmetic_eq_lem_15176 (σ.s c' 1)
  rw [σ.prop_fld_1860] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.matrix_linear_eq_lem_9086 c' 1

omit [CharP K p] [IsAlgClosed k] [CoreArithmeticNs2252 k K] in
theorem core_arithmetic_eventually_of_abs_lem (P : CoreArithmeticNs226 k K) : ∃ c, (h.artin_galois_eq_lem_7100 c).CoreArithmeticNs3170 P := by
  rcases h.witt_subspace_eq_lem_2302.toMatrixLinearNs52.cover P with hP | hP
  · exact ⟨_, (h.matrix_linear_iff_lem_998 _ P).2 hP⟩
  · exact ⟨_, (h.matrix_linear_iff_lem_998 _ P).2 hP⟩

theorem matrix_linear_eq_lem_10104 (P : CoreArithmeticNs226 k K) : M.IsMatrixLinearIffPred82 (matrixLinearDef_334 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.core_arithmetic_eventually_of_abs_lem P
  exact hc.matrix_linear_eq_lem_10104 h.IsMvpolyPolyExistsPred114

theorem matrix_linear_nonempty_lem_6 : Nonempty (MatrixLinearNs2676 M (matrixLinearDef_334 x M.coord z)) :=
  Arithmetic2.CurveReduction.matrix_linear_nonempty_lem_6 fun P => by
    obtain ⟨c, hc⟩ := h.core_arithmetic_eventually_of_abs_lem P
    exact hc.core_arithmetic_eq_lem_38

end CoreArithmeticNs3212

end WittSubspaceNs8

end Arithmetic2.CurveReduction
