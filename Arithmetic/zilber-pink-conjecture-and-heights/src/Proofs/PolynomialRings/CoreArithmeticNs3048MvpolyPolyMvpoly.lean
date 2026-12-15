module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace CoreArithmeticNs3048

open MvPolynomial

section h_step_hyp_10588

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def mvpolyPolyMvpolyDef_44 (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem coeff_eq_of_mvpoly_poly_lem_316 (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_44 D f).coeff m = D (f.coeff m) := rfl

private noncomputable def mvpolyPolyDef_888 (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := mvpolyPolyMvpolyDef_44 D
      map_add' := fun f g => by ext m; simp [coeff_eq_of_mvpoly_poly_lem_316]
      map_smul' := fun c f => by ext m; simp [coeff_eq_of_mvpoly_poly_lem_316] }
    (fun f g => by
      classical
      ext m
      change (mvpolyPolyMvpolyDef_44 D (f * g)).coeff m = (f * mvpolyPolyMvpolyDef_44 D g + g * mvpolyPolyMvpolyDef_44 D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eq_of_mvpoly_poly_lem_316, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [coeff_eq_of_mvpoly_poly_lem_316, smul_eq_mul, mul_comm])

private theorem coeff_eq_of_mvpoly_poly_lem_48 (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (mvpolyPolyDef_888 D f).coeff m = D (f.coeff m) := rfl

private theorem polynomial_rings_prop_lem_824 (D : Derivation k P P) (p : P) :
    mvpolyPolyDef_888 (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [coeff_eq_of_mvpoly_poly_lem_48, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem mvpoly_poly_eq_zero_lem_228 (D : Derivation k P P) (i : σ) :
    mvpolyPolyDef_888 D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [coeff_eq_of_mvpoly_poly_lem_48, coeff_X]
  split_ifs <;> simp

end h_step_hyp_10588

theorem mvpoly_poly_eq_lem_426 {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    mvpolyPolyDef_888 D + (mkDerivation P y).restrictScalars k
  have h_le_hyp_11722 : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, polynomial_rings_prop_lem_824, derivation_C]
  have h_step_hyp_26978 : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, mvpoly_poly_eq_zero_lem_228, mkDerivation_X]
  have h_step_hyp_47476 : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', h_le_hyp_11722, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [h_le_hyp_11722, h_step_hyp_47476, h_step_hyp_47476, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h_step_hyp_26978, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end CoreArithmeticNs3048
