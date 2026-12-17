module
public import Proofs.MvPolynomial.MvpolyPolyMatrix39
public import Proofs.Derivation.DerivationLocalizationRingHom

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Complex aux_sym_5167.AuxStruct51

variable {g : ℕ}

def subalgebraDef_12 (g M : ℕ) : Subalgebra ℚ (aux_sym_10545 g) :=
  (aux_sym_7552 g M).map (IsScalarTower.toAlgHom ℚ (aux_sym_765 g) (aux_sym_10545 g))

def subfieldDef_2 (g M : ℕ) : Subfield (aux_sym_10545 g) :=
  Subfield.closure (subalgebraDef_12 g M : Set (aux_sym_10545 g))

def sumDef_171 (M : ℕ) (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) : aux_sym_765 g :=
  ∑ σ, (n σ : aux_sym_765 g) * (prodDef_72 M σ).1

def algHomComplexCardDef (t : optionDef_95 g) : aux_sym_10545 g :=
  if t = none then
    algebraMap (aux_sym_765 g) (aux_sym_10545 g)
      (algebraMap ℂ (aux_sym_765 g) ((2 * Real.pi * I) ^ Fintype.card (auxDef_8359 g))⁻¹ * auxDef_13853 g ^ (2 * g + 3))
  else 1

def aux_sym_2545 (t : optionDef_95 g) : Derivation ℚ (aux_sym_10545 g) (aux_sym_10545 g) :=
  algHomComplexCardDef t •
    Derivation.auxDef_9798 (K := aux_sym_10545 g)
      ((AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (aux_sym_765 g) (aux_sym_765 g))

theorem matrix_det_lem_38 (F : optionDef_95 g → aux_sym_765 g) :
    (Matrix.of fun a j : optionDef_95 g => aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F j))).det =
      algebraMap (aux_sym_765 g) (aux_sym_10545 g) (cardDef_99 F) := by
  have hentry : ∀ a j, aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F j)) =
      algHomComplexCardDef a * algebraMap (aux_sym_765 g) (aux_sym_10545 g)
        (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [aux_sym_2545, Derivation.smul_apply, smul_eq_mul, Derivation.derivation_alg_hom_eq_lem_6]
    rfl
  have h_step_47478 : (Matrix.of fun a j : optionDef_95 g =>
      aux_sym_2545 a (algebraMap (aux_sym_765 g) (aux_sym_10545 g) (F j))) =
      Matrix.of fun a j => algHomComplexCardDef a *
        Matrix.transpose ((Matrix.of fun s t : optionDef_95 g =>
          AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (F s)).map (algebraMap (aux_sym_765 g) (aux_sym_10545 g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [h_step_47478, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [algHomComplexCardDef, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [cardDef_99, Algebra.smul_def, ← mul_assoc, AuxNs6910.aux_sym_343, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem aux_mem_lem_865 (M : ℕ) (n : (aux_sym_10374 g 2 → aux_sym_10374 g M) → ℤ) :
    sumDef_171 M n ∈ aux_sym_7552 g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (prodDef_72 M σ).2

theorem aux_subset_lem_195 (g M : ℕ) :
    (subalgebraDef_12 g M : Set (aux_sym_10545 g)) ⊆ subfieldDef_2 g M :=
  Subfield.subset_closure

end aux_sym_5167.aux_sym_6953
