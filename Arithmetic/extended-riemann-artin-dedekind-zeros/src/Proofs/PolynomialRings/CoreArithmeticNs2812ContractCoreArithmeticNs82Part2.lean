module
public import Mathlib

@[expose] public section

open scoped TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2812
variable {K : Type} [Field K] {A : Type} [Ring A] [Algebra K A]
variable {P R : Type} [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

def CoreArithmeticNs82 (K P : Type) [Field K] [CommRing P] [Algebra K P] : Prop :=
  ∀ p : P, (∀ φ : P →ₐ[K] K, φ p = 0) → p = 0

def push (A : Type) [Ring A] [Algebra K A] (φ : P →ₐ[K] R) : P ⊗[K] A →ₐ[K] R ⊗[K] A :=
  Algebra.TensorProduct.map φ (AlgHom.id K A)

@[simp] theorem polynomial_rings_eq_lem_928 (φ : P →ₐ[K] R) (p : P) (a : A) : push A φ (p ⊗ₜ a) = φ p ⊗ₜ a := rfl

section Contract
variable {M : Type} [AddCommGroup M] [Module K M]

def sumDef_16 (P : Type) [CommRing P] [Algebra K P] (f : Module.Dual K M) : P ⊗[K] M →ₗ[P] P :=
  (TensorProduct.AlgebraTensorModule.rid K P P).toLinearMap ∘ₗ LinearMap.baseChange P f

@[simp] theorem polynomial_rings_eq_zero_lem_58 (f : Module.Dual K M) (p : P) (x : M) : sumDef_16 P f (p ⊗ₜ x) = f x • p := by
  simp [sumDef_16]

theorem polynomial_rings_eq_zero_lem_496 {z : P ⊗[K] M} (h : ∀ f : Module.Dual K M, sumDef_16 P f z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K M
  refine (Algebra.TensorProduct.basis P b).forall_coord_eq_zero_iff.mp fun i => ?_
  rw [← h (b.coord i)]
  clear h
  induction z with
  | tmul p x => simp [Algebra.TensorProduct.basis_repr_tmul, Algebra.smul_def, mul_comm]
  | add u v hu core_arithmetic_eq_lem_15176 => simp only [map_add, hu, core_arithmetic_eq_lem_15176]
end Contract

theorem polynomial_rings_eq_lem_5904 (φ : P →ₐ[K] R) (f : Module.Dual K A) (z : P ⊗[K] A) :
    sumDef_16 R f (push A φ z) = φ (sumDef_16 P f z) := by
  induction z with
  | tmul p a => simp
  | add u v hu core_arithmetic_eq_lem_15176 => simp only [map_add, hu, core_arithmetic_eq_lem_15176]

theorem CoreArithmeticNs82.ext (hP : CoreArithmeticNs82 K P) {z z' : P ⊗[K] A} (h : ∀ φ : P →ₐ[K] K, push A φ z = push A φ z') : z = z' := by
  refine sub_eq_zero.mp (polynomial_rings_eq_zero_lem_496 fun f => hP _ fun φ => ?_)
  rw [← polynomial_rings_eq_lem_5904, map_sub, h, sub_self, map_zero]

def den (K : Type) [Field K] : MvPolynomial (Fin 4) K := MvPolynomial.X 0 * MvPolynomial.X 1

theorem abelian_heights_ne_zero_lem : den K ≠ 0 :=
  mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)

abbrev GeneralPosition (K : Type) [Field K] : Type := Localization.Away (den K)

def core_arithmetic_nonempty_lem (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) : GeneralPosition K →ₐ[K] R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (den K)) (f := MvPolynomial.aeval x)
    (by rintro ⟨_, n, rfl⟩; simpa [den] using h.pow n)

theorem mvpoly_poly_eq_lem_2398 (x : Fin 4 → R) (h : IsUnit (x 0 * x 1)) (p : MvPolynomial (Fin 4) K) :
    core_arithmetic_nonempty_lem x h (algebraMap _ (GeneralPosition K) p) = MvPolynomial.aeval x p := by
  simp [core_arithmetic_nonempty_lem]

theorem polynomial_rings_eq_lem_6464 [Infinite K] : CoreArithmeticNs82 K (GeneralPosition K) := by
  intro p hp
  obtain ⟨⟨q, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (den K)) p
  dsimp only at hp
  suffices q = 0 by simp [this]
  refine mul_left_cancel₀ abelian_heights_ne_zero_lem (MvPolynomial.funext fun x => ?_)
  by_cases hx : x 0 * x 1 = 0
  · simp [den, hx]
  have e := congrArg (core_arithmetic_nonempty_lem x (isUnit_iff_ne_zero.mpr hx)) (IsLocalization.mk'_spec (GeneralPosition K) q
    ⟨den K ^ n, (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩⟩)
  rw [map_mul, hp, zero_mul, mvpoly_poly_eq_lem_2398] at e
  have hq : MvPolynomial.eval x q = 0 := e.symm
  simp [hq]

theorem mvpoly_poly_eq_zero_lem_108 (s t : Rˣ) (a b : R) : ∃ (φ : GeneralPosition K →ₐ[K] R) (s' t' : (GeneralPosition K)ˣ) (a' b' : GeneralPosition K),
    Units.map (φ : GeneralPosition K →* R) s' = s ∧ Units.map (φ : GeneralPosition K →* R) t' = t ∧ φ a' = a ∧ φ b' = b := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition K) (.X 0) *
      algebraMap (MvPolynomial (Fin 4) K) (GeneralPosition K) (.X 1)) := by
    simpa [den] using IsLocalization.Away.algebraMap_isUnit (S := GeneralPosition K) (den K)
  refine ⟨core_arithmetic_nonempty_lem ![(s : R), t, a, b] (s * t).isUnit, (isUnit_of_mul_isUnit_left hu).unit,
    (isUnit_of_mul_isUnit_right hu).unit, algebraMap (MvPolynomial (Fin 4) K) _ (.X 2),
    algebraMap (MvPolynomial (Fin 4) K) _ (.X 3), ?_, ?_, ?_, ?_⟩
  all_goals try (ext; simp only [Units.coe_map, MonoidHom.coe_coe, IsUnit.unit_spec])
  all_goals exact (mvpoly_poly_eq_lem_2398 (K := K) _ _ (.X _)).trans (MvPolynomial.aeval_X _ _)
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2812
