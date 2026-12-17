import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem aux_eq_lem_9317 {R : Type} [CommRing R] [IsDomain R] {c aux_sym_1524 aux_sym_10778 x0 aux_sym_3129 aux_sym_8594 aux_sym_7049 aux_sym_2789 aux_sym_886 : R}
    (hc : c ≠ 0) (h1 : c * aux_sym_2789 = aux_sym_10778 * x0) (h2 : c * aux_sym_886 = aux_sym_10778 * aux_sym_3129) (h3 : c * aux_sym_8594 = aux_sym_1524 * x0)
    (h4 : c * aux_sym_7049 = aux_sym_1524 * aux_sym_3129) : aux_sym_8594 * aux_sym_886 = aux_sym_2789 * aux_sym_7049 := by
  have h : c * c * (aux_sym_8594 * aux_sym_886 - aux_sym_2789 * aux_sym_7049) = 0 := by
    linear_combination (c * aux_sym_886) * h3 + (aux_sym_1524 * x0) * h2 - (c * aux_sym_7049) * h1 - (aux_sym_10778 * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem aux_lem_21556 : auxDef_10599 := by
  intro aux_sym_6199 A B _ _ _ _ δ hδ aux_sym_8036 p _ aux_sym_4595
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  let aux_sym_10112 := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B aux_sym_10112 k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff aux_sym_10112 p _).mpr (aux_sym_3246 b))
  obtain ⟨d, d', u, f, aux_sym_6395⟩ := aux_sym_6199.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B aux_sym_10112 :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := aux_sym_10112) p.primeCompl
  have hbc : IsBaseChange aux_sym_10112 (KaehlerDifferential.map A A B aux_sym_10112) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B aux_sym_10112
  have hsurj : Function.Surjective (Algebra.linearMap aux_sym_10112 k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap aux_sym_10112 k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap aux_sym_10112 k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B aux_sym_10112 := (φ.compDer (KaehlerDifferential.D A aux_sym_10112)).compAlgebraMap B
  let Y : Derivation A B aux_sym_10112 := (ψ.compDer (KaehlerDifferential.D A aux_sym_10112)).compAlgebraMap B
  have hX : ∀ b, algebraMap aux_sym_10112 k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A aux_sym_10112 (algebraMap B aux_sym_10112 b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B aux_sym_10112, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap aux_sym_10112 k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A aux_sym_10112 (algebraMap B aux_sym_10112 b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B aux_sym_10112, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact aux_sym_8036 (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B aux_sym_10112) :=
    IsLocalization.injective aux_sym_10112 p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B aux_sym_10112 (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have aux_sym_8599 := fun g => aux_sym_6199.cramer A B δ hδ aux_sym_10112 X u0 g
  have aux_sym_2906 := fun g => aux_sym_6199.cramer A B δ hδ aux_sym_10112 Y u0 g
  simp only [Algebra.smul_def] at aux_sym_8599 aux_sym_2906
  have key := aux_eq_lem_9317 hc (aux_sym_8599 f) (aux_sym_2906 f) (aux_sym_8599 u) (aux_sym_2906 u)
  apply aux_sym_6395
  have := congrArg (algebraMap aux_sym_10112 k) key
  simpa only [map_mul, hX, hY] using this

end aux_sym_5167.AuxNs6225.Scheme
