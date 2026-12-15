module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues
namespace PolynomialRingsNs42.PolynomialRingsNs892

open MvPolynomial
open scoped Polynomial

def polyDef_110 : BinaryPolynomial →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def polyDef_52 : ℚ[X][X] →ₐ[ℚ] BinaryPolynomial :=
  ((Polynomial.aeval (X 1 : BinaryPolynomial)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : BinaryPolynomial)))

theorem poly_eq_lem_184 (d : ℚ[X]) : polyDef_52 (Polynomial.C d) = Polynomial.aeval (X 0 : BinaryPolynomial) d := by
  simp [polyDef_52]

theorem polynomial_rings_eq_lem_5930 (f : BinaryPolynomial) : polyDef_52 (polyDef_110 f) = f := by
  have h : polyDef_52.comp polyDef_110 = AlgHom.id ℚ BinaryPolynomial := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [polyDef_110, polyDef_52]
  exact DFunLike.congr_fun h f

theorem polynomial_rings_eq_lem_5270 (f : ℚ[X][X]) : polyDef_110 (polyDef_52 f) = f := by
  have h : polyDef_110.comp polyDef_52 = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [polyDef_110, polyDef_52]
    · simp [polyDef_110, polyDef_52]
  exact DFunLike.congr_fun h f

def IsPolyIrredExistsPred : BinaryPolynomial ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom polyDef_110 polyDef_52 (AlgHom.ext polynomial_rings_eq_lem_5270)
    (AlgHom.ext polynomial_rings_eq_lem_5930)

theorem poly_exists_of_irred_lem_4 {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : ℚ[X][X]) (d : ℚ[X]), d ≠ 0 ∧ a * G + b * H = Polynomial.C d := by
  by_cases h0 : G.natDegree = 0
  · refine ⟨1, 0, G.coeff 0, ?_, ?_⟩
    · intro h
      apply hG.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h, map_zero]
    · rw [one_mul, zero_mul, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero h0
  · have hprim := hG.isPrimitive h0
    have hirr : Irreducible (G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))) :=
      hprim.irreducible_iff_irreducible_map_fraction_map.1 hG
    have hnd : ¬ G.map (algebraMap ℚ[X] (FractionRing ℚ[X])) ∣
        H.map (algebraMap ℚ[X] (FractionRing ℚ[X])) := fun h =>
      hGH ((hprim.dvd_iff_fraction_map_dvd_fraction_map (FractionRing ℚ[X])).2 h)
    obtain ⟨u, v, huv⟩ := hirr.coprime_iff_not_dvd.2 hnd
    obtain ⟨b₁, hb₁, hu⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) u
    obtain ⟨b₂, hb₂, core_arithmetic_eq_lem_15176⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu core_arithmetic_eq_lem_15176
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, core_arithmetic_eq_lem_15176, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem poly_exists_of_irred_lem_6 {G H : BinaryPolynomial} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : BinaryPolynomial) r := by
  have hG' : Irreducible (IsPolyIrredExistsPred G) := hG.map IsPolyIrredExistsPred
  have h_step_hyp_11644 : ¬ IsPolyIrredExistsPred G ∣ IsPolyIrredExistsPred H := fun h => hGH (by
    simpa using map_dvd IsPolyIrredExistsPred.symm h)
  obtain ⟨a, b, d, hd, h⟩ := poly_exists_of_irred_lem_4 hG' h_step_hyp_11644
  refine ⟨IsPolyIrredExistsPred.symm a, IsPolyIrredExistsPred.symm b, d, hd, ?_⟩
  have h2 := congrArg IsPolyIrredExistsPred.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact poly_eq_lem_184 d

theorem poly_exists_of_irred_lem_2 {G H : BinaryPolynomial} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : BinaryPolynomial) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : BinaryPolynomial) r := by
  obtain ⟨a, b, r, hr, h⟩ := poly_exists_of_irred_lem_6 (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
    (H := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) H)
    (hG.map (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)))
    (fun hd => hGH (by
      have hd' := map_dvd (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm hd
      rwa [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at hd'))
  refine ⟨(renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm a,
    (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm b, r, hr, ?_⟩
  have h2 := congrArg (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
    ← Polynomial.aeval_algHom_apply] at h2
  rw [h2]
  simp [renameEquiv_symm]

theorem polynomial_rings_dvd_of_irred_nat_deg_lem {G U : BinaryPolynomial} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (h_cont_hyp_50 : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : BinaryPolynomial, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, h_cont_hyp_50, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := poly_exists_of_irred_lem_6 hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := poly_exists_of_irred_lem_2 hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem abs_eq_zero_of_prime_lem_2 {G B : BinaryPolynomial} (hG : Irreducible G) (h_step_hyp_18880 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ {a b : BinaryPolynomial} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z h_step_hyp_8710 h_step_hyp_42790
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have val_fld_4718 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := h_step_hyp_8710
    have val_fld_2436 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := h_step_hyp_42790
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      val_fld_4718, val_fld_2436, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := poly_exists_of_irred_lem_6 hG h_step_hyp_18880
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := poly_exists_of_irred_lem_2 hG h_step_hyp_18880
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨h_step_hyp_8710, h_step_hyp_42790⟩
  exact ⟨by simpa using witt_subspace_prop_of_mvpoly_poly_lem_138 h₀ z h_step_hyp_8710 h_step_hyp_42790, by simpa using witt_subspace_prop_of_mvpoly_poly_lem_138 h₁ z h_step_hyp_8710 h_step_hyp_42790⟩

end PolynomialRingsNs42.PolynomialRingsNs892

end Arithmetic2.Deduction.BinaryValues
