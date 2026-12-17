module
public import Proofs.Measure.MeasureIntegralIntermediateField

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial KaehlerDifferential MeasureTheory

private lemma aux_eq_lem_9771 {L K : Type} [Field L] [Field K]
    [Algebra L K] [CharZero K] {g : ℕ} (x : Fin g → K) (hx : IsTranscendenceBasis L x) :
    ∃ b : Module.Basis (Fin g) K Ω[K⁄L], ∀ j, b j = D L K (x j) := by
  classical
  let P := MvPolynomial (Fin g) L
  let E := FractionRing P
  let E' := IntermediateField.adjoin L (Set.range x)
  let f : E ≃ₐ[L] E' := hx.1.aevalEquivField
  let _ : Algebra P K := (MvPolynomial.aeval x).toRingHom.toAlgebra
  let _ : Algebra E K := ((algebraMap E' K).comp f.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower L P K := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap L K r = MvPolynomial.aeval x (MvPolynomial.C r)
    simp
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun p => by
    change MvPolynomial.aeval x p = ((f (algebraMap P E p) : E') : K)
    exact (hx.1.aevalEquivField_algebraMap_apply_coe p).symm
  have : Algebra.IsAlgebraic E' K := hx.isAlgebraic_field
  have : Algebra.IsAlgebraic E K :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq f.toRingEquiv.toRingHom (RingHom.id K)
      f.surjective Function.injective_id rfl
  have : CharZero E := RingHom.charZero (algebraMap E K)
  have : Algebra.FormallyEtale E K := Algebra.FormallyEtale.of_isSeparable E K
  have : Algebra.FormallyEtale P E :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := E) (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K := Algebra.FormallyEtale.comp P E K
  let e := tensorKaehlerEquivOfFormallyEtale L P K
  refine ⟨(Algebra.TensorProduct.basis K (mvPolynomialBasis L (Fin g))).map e, fun j => ?_⟩
  have hb : mvPolynomialBasis L (Fin g) j = D L P (X j) := by
    apply (mvPolynomialBasis L (Fin g)).repr.injective
    rw [Module.Basis.repr_self, mvPolynomialBasis_repr_D_X]
  have hX : algebraMap P K (X j) = x j := by
    change MvPolynomial.aeval x (X j) = x j
    simp
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hb, ← hX,
    ← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap L P K, LinearEquiv.apply_symm_apply]

private lemma det_eq_of_linear_map_lem {K V N : Type} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup N] [Module K N] {g : ℕ} (b : Module.Basis (Fin g) K V)
    (f : V [⋀^Fin g]→ₗ[K] N) (v : Fin g → V) : f v = b.det v • f b := by
  have key : f = b.det.smulRight (f b) := by
    refine Module.Basis.ext_alternating b fun i h => ?_
    let σ : Equiv.Perm (Fin g) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (b ∘ σ) = b.det.smulRight (f b) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact congrArg (fun φ => φ v) key

private lemma aux_ne_zero_lem_216 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero K] {g : ℕ}
    (m : AuxNs1953 L K g) : m.aux_sym_198 ≠ 0 := by
  obtain ⟨b, hb⟩ := aux_eq_lem_9771 _ m.isTranscendenceBasis
  have hbx : (fun j => D L K (m.coord j : K)) = ⇑b := funext fun j => (hb j).symm
  intro h0
  have h1 := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h0
  rw [AuxNs1953.aux_sym_198, hbx, map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self, map_zero, smul_eq_mul, mul_one] at h1
  exact m.coeff_ne_zero (by simpa using h1)

private lemma aux_eq_lem_4831 {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero K] {g : ℕ} (m m₀ : AuxNs1953 L K g) : ∃ e : K, m.aux_sym_198 = e • m₀.aux_sym_198 := by
  obtain ⟨b, hb⟩ := aux_eq_lem_9771 _ m₀.isTranscendenceBasis
  have hbx : (fun j => D L K (m₀.coord j : K)) = ⇑b := funext fun j => (hb j).symm
  have hc : (m₀.coeff : K) ≠ 0 := by simpa using m₀.coeff_ne_zero
  refine ⟨(m.coeff : K) * b.det (fun j => D L K (m.coord j : K)) / (m₀.coeff : K), ?_⟩
  rw [AuxNs1953.aux_sym_198, AuxNs1953.aux_sym_198, hbx,
    det_eq_of_linear_map_lem b (exteriorPower.ιMulti K g), smul_smul, smul_smul,
    div_mul_cancel₀ _ hc]

public theorem aux_lem_29634 : auxDef_13063 := by
  intro h_step_54912 h_step_37416 g M hM L _ _ F _ _ ρ s τ' σ ε m m₀ c₀ hτ hε aux_sym_5181 hsep hL hc₀ h_step_40799 hreg
  have : CharZero (intermediateFieldMvpolyAlgHomDef_5 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)).injective
  obtain ⟨e, he⟩ := aux_eq_lem_4831 m m₀
  obtain ⟨c, hc⟩ := h_step_37416 g M hM L F ρ s τ' σ ε m hτ hε aux_sym_5181 hsep hreg
  have hm := h_step_54912 g M hM L F ρ s τ' σ ε m m₀ e hτ hε aux_sym_5181 he
  obtain ⟨a, ha⟩ := hL e ⟨c / c₀, by
    filter_upwards [hm, hc, h_step_40799] with z h1 h2 h3
    rw [eq_div_iff hc₀, ← h3, ← h1, h2]⟩
  refine ⟨a, fun h0 => aux_ne_zero_lem_216 m ?_, by rw [he, ha]⟩
  rw [he, ← ha, h0, map_zero, zero_smul]

end aux_sym_5167.aux_sym_6953
