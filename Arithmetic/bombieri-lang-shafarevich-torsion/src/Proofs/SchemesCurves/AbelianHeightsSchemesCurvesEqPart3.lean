module
public import Proofs.AbelianHeights.MatrixAbsMatrix

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial KaehlerDifferential MeasureTheory

private lemma schemes_curves_eq_lem_2426 {L K : Type} [Field L] [Field K]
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

private lemma det_eq_lem_32 {K V N : Type} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup N] [Module K N] {g : ℕ} (b : Module.Basis (Fin g) K V)
    (f : V [⋀^Fin g]→ₗ[K] N) (v : Fin g → V) : f v = b.det v • f b := by
  have key : f = b.det.smulRight (f b) := by
    refine Module.Basis.ext_alternating b fun i h => ?_
    let σ : Equiv.Perm (Fin g) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
    change f (b ∘ σ) = b.det.smulRight (f b) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact congrArg (fun φ => φ v) key

private lemma matrix_linear_ne_zero_lem_174 {L K : Type} [Field L] [Field K] [Algebra L K] [CharZero K] {g : ℕ}
    (m : AbelianHeightsNs168 L K g) : m.sum_eq_lem_32 ≠ 0 := by
  obtain ⟨b, hb⟩ := schemes_curves_eq_lem_2426 _ m.isTranscendenceBasis
  have hbx : (fun j => D L K (m.coord j : K)) = ⇑b := funext fun j => (hb j).symm
  intro h0
  have h1 := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h0
  rw [AbelianHeightsNs168.sum_eq_lem_32, hbx, map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self, map_zero, smul_eq_mul, mul_one] at h1
  exact m.coeff_ne_zero (by simpa using h1)

private lemma schemes_curves_eq_lem_1160 {L K : Type} [Field L] [Field K] [Algebra L K]
    [CharZero K] {g : ℕ} (m m₀ : AbelianHeightsNs168 L K g) : ∃ e : K, m.sum_eq_lem_32 = e • m₀.sum_eq_lem_32 := by
  obtain ⟨b, hb⟩ := schemes_curves_eq_lem_2426 _ m₀.isTranscendenceBasis
  have hbx : (fun j => D L K (m₀.coord j : K)) = ⇑b := funext fun j => (hb j).symm
  have hc : (m₀.coeff : K) ≠ 0 := by simpa using m₀.coeff_ne_zero
  refine ⟨(m.coeff : K) * b.det (fun j => D L K (m.coord j : K)) / (m₀.coeff : K), ?_⟩
  rw [AbelianHeightsNs168.sum_eq_lem_32, AbelianHeightsNs168.sum_eq_lem_32, hbx,
    det_eq_lem_32 b (exteriorPower.ιMulti K g), smul_smul, smul_smul,
    div_mul_cancel₀ _ hc]

public theorem schemes_curves_eq_lem_3632 : IsAbelianHeightsEqPred1090 := by
  intro h_step_hyp_62030 h_step_hyp_42394 g M hM L _ _ F _ _ ρ s τ' σ ε m m₀ c₀ hτ hε det_exists_lem_30 hsep hL hc₀ h_eq_hyp_7092 hreg
  have : CharZero (mvpolyPolyDef_804 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (mvpolyPolyDef_804 hM ρ)).injective
  obtain ⟨e, he⟩ := schemes_curves_eq_lem_1160 m m₀
  obtain ⟨c, hc⟩ := h_step_hyp_42394 g M hM L F ρ s τ' σ ε m hτ hε det_exists_lem_30 hsep hreg
  have hm := h_step_hyp_62030 g M hM L F ρ s τ' σ ε m m₀ e hτ hε det_exists_lem_30 he
  obtain ⟨a, ha⟩ := hL e ⟨c / c₀, by
    filter_upwards [hm, hc, h_eq_hyp_7092] with z h1 h2 h3
    rw [eq_div_iff hc₀, ← h3, ← h1, h2]⟩
  refine ⟨a, fun h0 => matrix_linear_ne_zero_lem_174 m ?_, by rw [he, ha]⟩
  rw [he, ← ha, h0, map_zero, zero_smul]

end Arithmetic2.AbelianHeights
