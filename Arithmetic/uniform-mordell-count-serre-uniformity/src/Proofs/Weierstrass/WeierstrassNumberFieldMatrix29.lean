module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix40

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma lin_indep_complex_lem_3 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have aux_sym_6910 : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left aux_sym_6910
  have aux_sym_6739 := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at aux_sym_6739
  have hs : s = 0 := by
    rcases mul_eq_zero.mp aux_sym_6739 with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have aux_sym_8919 := congrArg Complex.re h2
  simpa [hs] using aux_sym_8919

private noncomputable def complexDef_429 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, lin_indep_complex_lem_3 τ μ hμ⟩

private lemma eq_of_weierstrass_ring_hom_lem_13 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (aux_sym_6085 W x) = aux_sym_6085 (W.map φ) (φ x) := by
  simp [aux_sym_6085, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma ne_zero_of_zmod_prime_lem_2 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have aux_sym_6142 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left aux_sym_6142

theorem aux_lem_2183 : auxDef_12134 := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := complexDef_429 τ μ hM.1 with hL
  set aux_sym_5576 := (W.baseChange (AlgebraicClosure F)).map ι with h_step_28534
  have h_step_366 : auxDef_8123 aux_sym_5576.c₄ aux_sym_5576.c₆ τ μ := by
    simpa [h_step_28534, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR aux_sym_5576 p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 h_step_366 rfl rfl ha (by
    intro k hk
    have hka := ne_zero_of_zmod_prime_lem_2 a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [h_step_28534, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [weierstrassFinsetProdDef, map_div₀, map_pow, map_prod, eq_of_weierstrass_ring_hom_lem_13, h_step_28534, WeierstrassCurve.map_Δ]

theorem aux_lem_8400 : auxDef_4817 := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem aux_lem_14551 : auxDef_702 := by
  intro hA h_step_15150 hML hRA hC hT h_step_9608 h_step_26352 h_step_39657 hD
  exact hRA (hA hC hT h_step_9608 h_step_26352 h_step_39657) (h_step_15150 hD hML)

end AuxNs3019
