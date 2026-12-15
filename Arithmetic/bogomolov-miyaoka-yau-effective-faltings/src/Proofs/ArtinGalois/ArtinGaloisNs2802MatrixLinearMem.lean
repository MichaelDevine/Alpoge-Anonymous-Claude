module
public import Proofs.CoreArithmetic.ArtinGaloisNs2802MvpolyPolyAbs
public import Proofs.ArtinGalois.ArtinGaloisNs2802ArtinGalois62
public import Proofs.PolynomialRings.LogCotangentTransferPolynomialRingsEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2802
open MvPolynomial Module Arithmetic2.V.EffectiveForm

variable (S : MatrixLinearNs708) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

theorem matrix_linear_mem_lem_104 (matrix_det_prod_ne_zero_lem : Fin N × Fin (S.r + 1)) : y matrix_det_prod_ne_zero_lem ∈ gen (mvpolyPolyAbsDef θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inr matrix_det_prod_ne_zero_lem), rfl⟩

theorem supp_coeff_mem_lem_16 (ia : Fin p × Fin S.ω.g) : algebraMap S.E C (lam ia) ∈ gen (mvpolyPolyAbsDef θ lam y) :=
  IntermediateField.subset_adjoin _ _ ⟨some (.inl ia), rfl⟩

theorem artin_galois_mem_lem_718 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (t : S.k) :
    algebraMap S.k C t ∈ gen (mvpolyPolyAbsDef θ lam y) := by
  have h_supp_subset_hyp_26 : algebraMap S.k C θ ∈ gen (mvpolyPolyAbsDef θ lam y) := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have ht : t ∈ IntermediateField.adjoin ℚ {θ} := hθ ▸ IntermediateField.mem_top
  have mvpoly_poly_coeff_eq_lem_106 : (IntermediateField.adjoin ℚ {θ}).map (IsScalarTower.toAlgHom ℚ S.k C) ≤ gen (mvpolyPolyAbsDef θ lam y) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 h_supp_subset_hyp_26)
  exact mvpoly_poly_coeff_eq_lem_106 ⟨t, ht, rfl⟩

def core_arithmetic_nonempty_lem (j : Fin N) (l : Fin (S.r + 1)) : gen (mvpolyPolyAbsDef θ lam y) := ⟨y (j, l), matrix_linear_mem_lem_104 S θ lam y (j, l)⟩

def sumDef_240 (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : C :=
  (n j : C)⁻¹ * ∑ a, algebraMap S.E C (lam (i, a)) * aeval (fun m => y (j, m)) (S.ω.c a (o j) l)

theorem artin_galois_mem_lem_1222 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (j : Fin N) (i : Fin p) (l : Fin (S.r + 1)) : sumDef_240 S lam y n o j i l ∈ gen (mvpolyPolyAbsDef θ lam y) := by
  refine mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (supp_coeff_mem_lem_16 S θ lam y _) ?_)
  exact MatrixLinearNs1810.artin_galois_mem_of_mvpoly_poly_lem_90 (gen (mvpolyPolyAbsDef θ lam y)).toSubalgebra (artin_galois_mem_lem_718 S θ lam y hθ)
    (fun m => matrix_linear_mem_lem_104 S θ lam y (j, m)) _

def coeff (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j : Fin N)
    (i : Fin p) (l : Fin (S.r + 1)) : gen (mvpolyPolyAbsDef θ lam y) :=
  ⟨sumDef_240 S lam y n o j i l, artin_galois_mem_lem_1222 S θ lam y hθ n o j i l⟩

def mvpolyPolyMvpolyDef (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (j₀ : Fin N) {d : ℕ}
    (deriv_sum_eq_of_coeff_lem : Basis (Fin d) (gen (mvpolyPolyAbsDef θ lam y)) (Derivation ℚ (gen (mvpolyPolyAbsDef θ lam y)) (gen (mvpolyPolyAbsDef θ lam y))))
    (J : Fin d → Fin p) : gen (mvpolyPolyAbsDef θ lam y) :=
  (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * deriv_sum_eq_of_coeff_lem t (core_arithmetic_nonempty_lem S θ lam y j₀ l)).det

end Corollaries.LogCotangent.ArtinGaloisNs2802
