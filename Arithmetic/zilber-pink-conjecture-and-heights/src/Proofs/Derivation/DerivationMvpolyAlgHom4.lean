module
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

namespace AuxNs5190

open MvPolynomial

section h_step_9300

variable {k P σ : Type*} [CommRing k] [CommRing P] [Algebra k P]

private noncomputable def aux_sym_1286 (D : Derivation k P P) (f : MvPolynomial σ P) :
    MvPolynomial σ P :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange D D.map_zero f.coeff)

private theorem coeff_eq_lem_146 (D : Derivation k P P) (f : MvPolynomial σ P) (m : σ →₀ ℕ) :
    (aux_sym_1286 D f).coeff m = D (f.coeff m) := rfl

private noncomputable def auxDef_8480 (D : Derivation k P P) :
    Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
  Derivation.mk'
    { toFun := aux_sym_1286 D
      map_add' := fun f g => by ext m; simp [coeff_eq_lem_146]
      map_smul' := fun c f => by ext m; simp [coeff_eq_lem_146] }
    (fun f g => by
      classical
      ext m
      change (aux_sym_1286 D (f * g)).coeff m = (f * aux_sym_1286 D g + g * aux_sym_1286 D f).coeff m
      rw [mul_comm g, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_eq_lem_146, coeff_mul, coeff_mul, coeff_mul, map_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [coeff_eq_lem_146, smul_eq_mul, mul_comm])

private theorem coeff_eq_of_derivation_lem (D : Derivation k P P) (f : MvPolynomial σ P)
    (m : σ →₀ ℕ) : (auxDef_8480 D f).coeff m = D (f.coeff m) := rfl

private theorem aux_eq_lem_6497 (D : Derivation k P P) (p : P) :
    auxDef_8480 (σ := σ) D (C p) = C (D p) := by
  classical
  ext m
  rw [coeff_eq_of_derivation_lem, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem aux_eq_zero_lem_1600 (D : Derivation k P P) (i : σ) :
    auxDef_8480 D (X i : MvPolynomial σ P) = 0 := by
  classical
  ext m
  rw [coeff_eq_of_derivation_lem, coeff_X]
  split_ifs <;> simp

end h_step_9300

theorem aux_sym_1998 {k P C σ : Type*} [CommRing k] [CommRing P]
    [CommRing C] [Algebra k P] [Algebra k C] [Algebra P C] [IsScalarTower k P C]
    (φ : MvPolynomial σ P →ₐ[P] C) (hφ : Function.Surjective φ)
    (D : Derivation k P P) (E : Derivation k C C)
    (hE : ∀ p, E (algebraMap P C p) = algebraMap P C (D p)) :
    ∃ E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P),
      (∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p)) ∧ ∀ s, φ (E' s) = E (φ s) := by
  let y : σ → MvPolynomial σ P := fun j => Function.surjInv hφ (E (φ (X j)))
  have hy : ∀ j, φ (y j) = E (φ (X j)) := fun j => Function.surjInv_eq hφ _
  let E' : Derivation k (MvPolynomial σ P) (MvPolynomial σ P) :=
    auxDef_8480 D + (mkDerivation P y).restrictScalars k
  have h_step_42142 : ∀ p, E' (MvPolynomial.C p) = MvPolynomial.C (D p) := fun p => by
    simp [E', Derivation.restrictScalars_apply, aux_eq_lem_6497, derivation_C]
  have h_step_23858 : ∀ j, E' (X j) = y j := fun j => by
    simp [E', Derivation.restrictScalars_apply, aux_eq_zero_lem_1600, mkDerivation_X]
  have h_step_41970 : ∀ p, φ (MvPolynomial.C p) = algebraMap P C p := fun p => by
    rw [← algebraMap_eq, AlgHom.commutes]
  refine ⟨E', h_step_42142, fun s => ?_⟩
  induction s using MvPolynomial.induction_on with
  | C p => rw [h_step_42142, h_step_41970, h_step_41970, hE]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f j hf =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h_step_23858, hy, hf,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

end AuxNs5190
