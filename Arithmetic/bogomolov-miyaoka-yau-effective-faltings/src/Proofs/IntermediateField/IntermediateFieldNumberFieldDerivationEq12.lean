import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem eq_of_ring_hom_complex_lem_33 {k L : Type} [Field k] [Field L] [Algebra k L] (σ : k →+* ℂ)
    (m : ℕ) (hm : 0 < m) (s t : L) : integralRingHomComplexDef σ (m * 2) (s ^ 2) t = integralRingHomComplexDef σ m s t := by
  unfold integralRingHomComplexDef
  congr 1
  funext T
  congr 1
  funext χ
  rw [map_pow, enorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem alg_hom_mem_lem_67 {L : Type} [Field L] [Algebra aux_sym_7787 L] (x : L)
    (hx : IsAlgebraic aux_sym_7787 x) :
    x ∈ (algebraMap aux_sym_7787 L).range := by
  rw [← minpoly.natDegree_eq_one_iff]
  have hi := minpoly.irreducible hx.isIntegral
  have := IsAlgClosed.degree_eq_one_of_irreducible aux_sym_7787 hi
  exact Polynomial.natDegree_eq_of_degree_eq_some this

theorem aux_lem_2983 : schemeDef_208 := by
  intro h_step_33490 hSK h_step_28865 h_step_12658 h_step_33883 E K _ _ _ _ _ _ C j h_step_48455 F _ _ n P X σ m h_step_50180 hX φ hφ h_step_42243
  obtain ⟨t, ht⟩ := h_step_50180 _ hX
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra E K := ((algebraMap aux_sym_7787 K).comp (algebraMap E aux_sym_7787)).toAlgebra
  have : IsScalarTower E C.field K := IsScalarTower.of_algebraMap_eq fun a => (h_step_48455.1 a).symm
  have : IsScalarTower E aux_sym_7787 K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_step_21675 := (hSK.aux_sym_4681 E C).1
  have aux_sym_6778 : Transcendental E t := by
    intro h
    have h1 : IsAlgebraic E (algebraMap C.field K t) := h.algebraMap
    have h2 : IsAlgebraic aux_sym_7787 X.x := by
      rw [← ht]
      exact h1.extendScalars (algebraMap E aux_sym_7787).injective
    obtain ⟨c, hc⟩ := alg_hom_mem_lem_67 X.x h2
    have h3 := X.hD
    rw [← hc, Derivation.map_algebraMap] at h3
    exact zero_ne_one h3
  obtain ⟨d, -, h_step_45764, -⟩ := h_step_28865 E C t aux_sym_6778
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    let δ : Derivation E C.field K := (X.D.restrictScalars E).compAlgebraMap C.field
    have hδ : ∀ u, δ u = X.D (algebraMap C.field K u) := fun u => rfl
    have key := congrArg δ.liftKaehlerDifferential (h_step_45764 a)
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hδ, hδ] at key
    rw [key, Algebra.smul_def]
    have ht' : algebraMap C.field K t = X.x := ht
    rw [ht', X.hD, mul_one]
  have main : ∀ m', 2 ≤ m' → ∀ ψ : C.field, integralRingHomComplexDef σ m' (j ψ) X.x ≤ 1 →
      integralPolyTraceDef P X σ m' (j ψ) := by
    intro m' hm' ψ hψ
    have hadj : adjoin aux_sym_7787 (Set.range (algebraMap C.field K)) = ⊤ := h_step_48455.2
    have h_step_55049 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, ht⟩
    have h_step_38414 : integralRingHomComplexDef (σ.comp (algebraMap E aux_sym_7787)) m' ψ t ≤ 1 := by
      rw [← h_step_33883 E K C j h_step_48455 σ m' ψ t, ht]
      exact hψ
    exact h_step_12658 E C.field h_step_21675 K X d hadj h_step_55049 hXD F n P σ m' ψ t hm' ht h_step_50180 h_step_38414
  obtain ⟨φ₀, rfl⟩ := hφ
  refine ⟨fun hm => main m hm φ₀ h_step_42243, fun hm => ?_⟩
  rw [← map_pow]
  refine main (m * 2) (by omega) (φ₀ ^ 2) ?_
  rw [map_pow, eq_of_ring_hom_complex_lem_33 σ m hm]
  exact h_step_42243

end aux_sym_5167.AuxNs6225.aux_sym_3661
