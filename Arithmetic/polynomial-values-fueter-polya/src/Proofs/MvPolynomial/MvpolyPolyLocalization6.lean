module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom51

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs158.AuxNs2733

open MvPolynomial
open scoped Polynomial

def polyAlgHomAevalDef_15 : aux_sym_3199 →ₐ[ℚ] ℚ[X][X] := aeval ![Polynomial.C Polynomial.X, Polynomial.X]

def polyAlgHomAevalDef_8 : ℚ[X][X] →ₐ[ℚ] aux_sym_3199 :=
  ((Polynomial.aeval (X 1 : aux_sym_3199)).restrictScalars ℚ).comp
    (Polynomial.mapAlgHom (Polynomial.aeval (X 0 : aux_sym_3199)))

theorem poly_aeval_eq_lem_20 (d : ℚ[X]) : polyAlgHomAevalDef_8 (Polynomial.C d) = Polynomial.aeval (X 0 : aux_sym_3199) d := by
  simp [polyAlgHomAevalDef_8]

theorem aux_eq_lem_13160 (f : aux_sym_3199) : polyAlgHomAevalDef_8 (polyAlgHomAevalDef_15 f) = f := by
  have h : polyAlgHomAevalDef_8.comp polyAlgHomAevalDef_15 = AlgHom.id ℚ aux_sym_3199 := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [polyAlgHomAevalDef_15, polyAlgHomAevalDef_8]
  exact DFunLike.congr_fun h f

theorem eq_of_poly_lem_216 (f : ℚ[X][X]) : polyAlgHomAevalDef_15 (polyAlgHomAevalDef_8 f) = f := by
  have h : polyAlgHomAevalDef_15.comp polyAlgHomAevalDef_8 = AlgHom.id ℚ ℚ[X][X] := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [polyAlgHomAevalDef_15, polyAlgHomAevalDef_8]
    · simp [polyAlgHomAevalDef_15, polyAlgHomAevalDef_8]
  exact DFunLike.congr_fun h f

def polyAlgHomDef_4 : aux_sym_3199 ≃ₐ[ℚ] ℚ[X][X] :=
  AlgEquiv.ofAlgHom polyAlgHomAevalDef_15 polyAlgHomAevalDef_8 (AlgHom.ext eq_of_poly_lem_216)
    (AlgHom.ext aux_eq_lem_13160)

theorem poly_ne_zero_lem_32 {G H : ℚ[X][X]} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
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
    obtain ⟨b₂, hb₂, aux_sym_6589⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℚ[X]) v
    refine ⟨Polynomial.C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) u,
      Polynomial.C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℚ[X]) v, b₁ * b₂,
      mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
    apply Polynomial.map_injective (algebraMap ℚ[X] (FractionRing ℚ[X]))
      (IsFractionRing.injective _ _)
    rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hu aux_sym_6589
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, aux_sym_6589, map_mul]
    linear_combination (Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₁) *
      Polynomial.C (algebraMap ℚ[X] (FractionRing ℚ[X]) b₂)) * huv

theorem poly_aeval_ne_zero_lem_20 {G H : aux_sym_3199} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : aux_sym_3199) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 0 : aux_sym_3199) r := by
  have hG' : Irreducible (polyAlgHomDef_4 G) := hG.map polyAlgHomDef_4
  have h_step_10239 : ¬ polyAlgHomDef_4 G ∣ polyAlgHomDef_4 H := fun h => hGH (by
    simpa using map_dvd polyAlgHomDef_4.symm h)
  obtain ⟨a, b, d, hd, h⟩ := poly_ne_zero_lem_32 hG' h_step_10239
  refine ⟨polyAlgHomDef_4.symm a, polyAlgHomDef_4.symm b, d, hd, ?_⟩
  have h2 := congrArg polyAlgHomDef_4.symm h
  rw [map_add, map_mul, map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h2
  rw [h2]
  exact poly_aeval_eq_lem_20 d

theorem poly_aeval_ne_zero_lem_12 {G H : aux_sym_3199} (hG : Irreducible G) (hGH : ¬ G ∣ H) :
    ∃ (a b : aux_sym_3199) (r : ℚ[X]), r ≠ 0 ∧ a * G + b * H = Polynomial.aeval (X 1 : aux_sym_3199) r := by
  obtain ⟨a, b, r, hr, h⟩ := poly_aeval_ne_zero_lem_20 (G := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) G)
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

theorem of_aeval_lem_19 {G U : aux_sym_3199} {p q : ℚ[X]} (hG : Irreducible G)
    (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) (h_step_8999 : aeval ![p, q] G = 0)
    (hU : aeval ![p, q] U = 0) : G ∣ U := by
  by_contra hGU
  have key : ∀ {r : ℚ[X]} {i : Fin 2}, r ≠ 0 →
      (∃ a b : aux_sym_3199, a * G + b * U = Polynomial.aeval (X i) r) → (![p, q] i).natDegree = 0 := by
    rintro r i hr ⟨a, b, h⟩
    have h2 := congrArg (aeval ![p, q]) h
    rw [map_add, map_mul, map_mul, h_step_8999, hU, mul_zero, mul_zero, add_zero,
      ← Polynomial.aeval_algHom_apply, aeval_X, ← Polynomial.comp_eq_aeval] at h2
    rcases Polynomial.comp_eq_zero_iff.1 h2.symm with h3 | ⟨-, h3⟩
    · exact absurd h3 hr
    · rw [h3, Polynomial.natDegree_C]
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := poly_aeval_ne_zero_lem_20 hG hGU
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := poly_aeval_ne_zero_lem_12 hG hGU
  have hp : p.natDegree = 0 := by simpa using key hr₀ ⟨a₀, b₀, h₀⟩
  have hq : q.natDegree = 0 := by simpa using key hr₁ ⟨a₁, b₁, h₁⟩
  omega

theorem aux_eq_zero_lem_2169 {G B : aux_sym_3199} (hG : Irreducible G) (h_step_16681 : ¬ G ∣ B) :
    {z : ℤ × ℤ | val G z = 0 ∧ val B z = 0}.Finite := by
  have aux_sym_5102 : ∀ {a b : aux_sym_3199} {r : ℚ[X]} {i : Fin 2}, a * G + b * B = Polynomial.aeval (X i) r →
      ∀ z : ℤ × ℤ, val G z = 0 → val B z = 0 → r.eval (![(z.1 : ℚ), (z.2 : ℚ)] i) = 0 := by
    intro a b r i h z h_step_7652 h_step_37778
    have h2 := congrArg (aeval ![(z.1 : ℚ), (z.2 : ℚ)]) h
    have aux_sym_7803 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] G = 0 := h_step_7652
    have aux_sym_4104 : aeval ![(z.1 : ℚ), (z.2 : ℚ)] B = 0 := h_step_37778
    rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply, aeval_X,
      aux_sym_7803, aux_sym_4104, mul_zero, mul_zero, add_zero] at h2
    rw [← Polynomial.coe_aeval_eq_eval]
    exact h2.symm
  obtain ⟨a₀, b₀, r₀, hr₀, h₀⟩ := poly_aeval_ne_zero_lem_20 hG h_step_16681
  obtain ⟨a₁, b₁, r₁, hr₁, h₁⟩ := poly_aeval_ne_zero_lem_12 hG h_step_16681
  refine (((Polynomial.finite_setOfPred_isRoot hr₀).preimage
    (Int.cast_injective (α := ℚ)).injOn).prod
    ((Polynomial.finite_setOfPred_isRoot hr₁).preimage
      (Int.cast_injective (α := ℚ)).injOn)).subset ?_
  rintro z ⟨h_step_7652, h_step_37778⟩
  exact ⟨by simpa using aux_sym_5102 h₀ z h_step_7652 h_step_37778, by simpa using aux_sym_5102 h₁ z h_step_7652 h_step_37778⟩

end AuxNs158.AuxNs2733

end aux_sym_5167.AuxNs288.AuxNs4518
