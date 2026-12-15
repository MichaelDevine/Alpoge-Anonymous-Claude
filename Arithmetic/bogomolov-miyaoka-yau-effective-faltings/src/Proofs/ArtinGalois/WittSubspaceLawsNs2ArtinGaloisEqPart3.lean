import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem artin_galois_eq_lem_3124 {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : IsNormSumIntegralEqPred σ (m * 2) (s ^ 2) t = IsNormSumIntegralEqPred σ m s t := by
  unfold IsNormSumIntegralEqPred
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem artin_galois_mem_lem_1298 {L : Type} [Field L] [Algebra ArtinGaloisStruct462 L] (x : L)
    (hx : IsAlgebraic ArtinGaloisStruct462 x) :
    x ∈ (algebraMap ArtinGaloisStruct462 L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible ArtinGaloisStruct462 hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem artin_galois_eq_lem_872 : IsSchemeEqPred14 := by
  intro h_step_hyp_37912 hSK h_step_hyp_32752 h_step_hyp_14360 h_le_hyp_9524 E K _ _ _ _ _ _ C j h_step_hyp_54716 F _ _ n P X σ m h_step_hyp_56674 hX φ hφ h_sum_hyp_258
  obtain ⟨t, ht⟩ := h_step_hyp_56674 _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap ArtinGaloisStruct462 K).comp (algebraMap E ArtinGaloisStruct462)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_step_hyp_54716.1 a).symm
  have : IsScalarTower E ArtinGaloisStruct462 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_finite_hyp_74 := (hSK.IsCombinatoricsGraphIffPred16 E C).1
  have matrix_linear_mem_lem_1702 : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic ArtinGaloisStruct462 X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E ArtinGaloisStruct462).injective
    obtain ⟨c, hc⟩ := artin_galois_mem_lem_1298 X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, h_le_hyp_12744, -⟩ := h_step_hyp_32752 E C t matrix_linear_mem_lem_1702
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (h_le_hyp_12744 a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, IsNormSumIntegralEqPred σ m' (j ψ) X.x ≤ 1 →
      IsPolyNormIntegralLePred P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin ArtinGaloisStruct462 (Set.range (algebraMap C.field K)) = ⊤ := h_step_hyp_54716.2
    have h_step_hyp_62182 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have h_step_hyp_43500 : IsNormSumIntegralEqPred (σ.comp (algebraMap E ArtinGaloisStruct462)) m' ψ t ≤ 1 := by
      rw [← h_le_hyp_9524 E K C j h_step_hyp_54716 σ m' ψ t, ht]
      exact hψ
    exact h_step_hyp_14360 E C.field h_finite_hyp_74 K X d hadj h_step_hyp_62182 hXD F n P σ m' ψ t hm' ht h_step_hyp_56674 h_step_hyp_43500
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ h_sum_hyp_258, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, artin_galois_eq_lem_3124 σ m hm]
  exact h_sum_hyp_258

end Arithmetic2.Parshin.WittSubspaceLawsNs2
