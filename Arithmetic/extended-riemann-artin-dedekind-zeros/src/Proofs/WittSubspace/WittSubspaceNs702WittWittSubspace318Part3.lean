module
public import Proofs.CoreArithmetic.WittSubspaceNs702WittSubspaceWittPart3
public import Proofs.MatrixLinear.MatrixLinearRightNsRightSubmoduleAbsZmod
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearNs2532Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650SuppIff14Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.WittSubspace.MatrixLinearNs1650WittSubspace422Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ArtinGalois1432Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasure860Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650MatrixLinearNs20Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370 ArtinDedekindLSeries.WittSubspaceNs408
namespace WittSubspaceWittNs

section Witt
variable {A : Type} [CommRing A]

private def wittSubspaceDef_318 (A : Type) [CommRing A] : wittSubspaceDef_422 A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem witt_subspace_eq_lem_1256 (t : A) : wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t) = t := by simp [wittSubspaceDef_318, matrix_linear_le_of_matrix_lem_2]

private theorem witt_subspace_eq_lem_332 {B : Type} [AddCommGroup B] (f g : wittSubspaceDef_422 A →+ B) (h : ∀ t, f (matrix_linear_le_of_matrix_lem_2 t) = g (matrix_linear_le_of_matrix_lem_2 t))
    (χ : wittSubspaceDef_422 A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def idealDef_90 (A : Type) [CommRing A] : A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (matrix_linear_le_of_matrix_lem_2 t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact witt_teichmuller_ideal_mem_lem s t

private theorem ideal_mem_lem_88 {χ : wittSubspaceDef_422 A} (h : wittSubspaceDef_318 A χ = 0) : χ ∈ polyIdealPrimeDef A := by
  have key : Ideal.Quotient.mk (polyIdealPrimeDef A) χ = idealDef_90 A (wittSubspaceDef_318 A χ) :=
    witt_subspace_eq_lem_332 (Ideal.Quotient.mk (polyIdealPrimeDef A) : wittSubspaceDef_422 A →+ wittSubspaceDef_422 A ⧸ polyIdealPrimeDef A)
      ((idealDef_90 A).comp (wittSubspaceDef_318 A : wittSubspaceDef_422 A →+ A)) (fun t => by
        change Ideal.Quotient.mk (polyIdealPrimeDef A) (matrix_linear_le_of_matrix_lem_2 t) = idealDef_90 A (wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t))
        rw [witt_subspace_eq_lem_1256]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem ideal_le_lem_126 : (p : wittSubspaceDef_422 A) ∈ polyIdealPrimeDef A :=
  ideal_mem_lem_88 (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_prime_le_lem_22 : polyIdealPrimeDef A ≤ polyIdealPrimeDef A * polyIdealPrimeDef A ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (matrix_linear_le_of_matrix_lem_2 a) (matrix_linear_le_of_matrix_lem_2 b)
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := exists_add_pow_prime_eq hp (matrixLinearDef_28 a b) (matrix_linear_le_of_matrix_lem_2 (a + b))
  have hsum : matrixLinearDef_28 a b + matrix_linear_le_of_matrix_lem_2 (a + b) = matrix_linear_le_of_matrix_lem_2 a + matrix_linear_le_of_matrix_lem_2 b := by rw [matrixLinearDef_28, sub_add_cancel]
  have key : matrixLinearDef_28 (frobenius A p a) (frobenius A p b) =
      matrixLinearDef_28 a b ^ p + p * (matrixLinearDef_28 a b * matrix_linear_le_of_matrix_lem_2 (a + b) * v - matrix_linear_le_of_matrix_lem_2 a * matrix_linear_le_of_matrix_lem_2 b * u) := by
    rw [matrixLinearDef_28, ← map_add]
    simp only [frobenius_def, witt_subspace_eq_lem_1402]
    rw [hsum] at core_arithmetic_eq_lem_15176
    linear_combination core_arithmetic_eq_lem_15176 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (witt_teichmuller_ideal_mem_lem a b) p)

private theorem ideal_coeff_abs_le_lem (n : ℕ) : polyIdealPrimeDef A ≤ polyIdealPrimeDef A ^ n ⊔ Ideal.span {(p : wittSubspaceDef_422 A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_prime_le_lem_22 p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_teichmuller_coeff_mem_lem (χ : wittSubspaceDef_422 A) : (matrixLinearDef_20 p A χ).coeff 0 = wittSubspaceDef_318 A χ :=
  witt_subspace_eq_lem_332 ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (matrixLinearDef_20 p A : wittSubspaceDef_422 A →+ WittVector p A)) (wittSubspaceDef_318 A : wittSubspaceDef_422 A →+ A) (fun t => by
      change (matrixLinearDef_20 p A (matrix_linear_le_of_matrix_lem_2 t)).coeff 0 = wittSubspaceDef_318 A (matrix_linear_le_of_matrix_lem_2 t)
      rw [witt_teichmuller_mem_of_prime_lem, witt_subspace_eq_lem_1256, WittVector.teichmuller_coeff_zero]) χ

private theorem witt_dvd_lem_2 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : χ ∈ polyIdealPrimeDef A ^ n) :
    (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ := by
  have h₁ : (polyIdealPrimeDef A).map (matrixLinearDef_20 p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, witt_teichmuller_coeff_mem_lem]
    simp [matrixLinearDef_28, witt_subspace_eq_lem_1256]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem witt_subspace_mem_of_witt_lem_34 {n : ℕ} {χ : wittSubspaceDef_422 A} (h : (p : WittVector p A) ^ n ∣ matrixLinearDef_20 p A χ) :
    χ ∈ polyIdealPrimeDef A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ polyIdealPrimeDef A := by
      refine ideal_mem_lem_88 ?_
      rw [← witt_teichmuller_coeff_mem_lem p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_coeff_abs_le_lem p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (witt_dvd_lem_2 p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : matrixLinearDef_20 p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (ideal_le_lem_126 p)

end Witt

end WittSubspaceWittNs
end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
