module
public import Proofs.AbelianHeights.CorollariesMatrixZmodZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma lin_indep_prop_lem_48 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have val_fld_4140 : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left val_fld_4140
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem
  have hs : s = 0 := by
    rcases mul_eq_zero.mp core_arithmetic_eq_of_has_deriv_lem with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h2
  simpa [hs] using core_arithmetic_eq_of_has_deriv_lem_2

private noncomputable def abelianHeightsDef_580 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, lin_indep_prop_lem_48 τ μ hμ⟩

private lemma abelian_heights_eq_lem_1442 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (twoCubic W x) = twoCubic (W.map φ) (φ x) := by
  simp [twoCubic, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma abelian_heights_ne_zero_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have core_arithmetic_exists_lem_758 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left core_arithmetic_exists_lem_758

theorem abelian_heights_eq_lem_182 : IsAbelianHeightsEqPred1002 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := abelianHeightsDef_580 τ μ hM.1 with hL
  set CoreArithmeticNs2090 := (W.baseChange (AlgebraicClosure F)).map ι with h_le_hyp_7960
  have h_le_hyp_88 : IsAbelianHeightsNeZeroPred52 CoreArithmeticNs2090.c₄ CoreArithmeticNs2090.c₆ τ μ := by
    simpa [h_le_hyp_7960, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR CoreArithmeticNs2090 p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 h_le_hyp_88 rfl rfl ha (by
    intro k hk
    have hka := abelian_heights_ne_zero_of_prime_zmod_lem a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [h_le_hyp_7960, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [abelianHeightsDef_502, map_div₀, map_pow, map_prod, abelian_heights_eq_lem_1442, h_le_hyp_7960, WeierstrassCurve.map_Δ]

theorem abelian_heights_eq_lem_814 : IsAbelianHeightsEqPred402 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem abelian_heights_eq_lem_1438 : IsAbelianHeightsEqPred42 := by
  intro hA h_lt_hyp_576 hML hRA hC hT h_step_hyp_10942 h_subset_hyp_140 h_step_hyp_44922 hD
  exact hRA (hA hC hT h_step_hyp_10942 h_subset_hyp_140 h_step_hyp_44922) (h_lt_hyp_576 hD hML)

end Corollaries
