module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixNeZero9
public import Proofs.Weierstrass.WeierstrassGaloisNumberFieldEq7
import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma aux_sym_1832 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : algHomComapDef_4 w v) (x : F) :
    aux_sym_7900 w (algebraMap F L x) = auxDef_3039 (F := F) w * aux_sym_7900 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  have h := HeightOneSpectrum.valuation_liesOver L v w x
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot] at h
  unfold aux_sym_7900 auxDef_3039
  rw [← h, WithZero.log_pow]
  rw [nsmul_eq_mul]
  ring

omit [NumberField F] [NumberField L] in
private lemma aux_lem_9771 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (Q : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) Q).xRep 0 = σ (Q.xRep 0) := by
  rcases Q with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

omit [NumberField F] [NumberField L] in
private lemma eq_of_weierstrass_alg_hom_lem_14 {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {σ : L ≃ₐ[F] L}
    (hσ : AuxNs2996 e σ 1) (a : Fin 2 → ZMod p) :
    σ (weierstrassAlgHomZmodDef_6 e 0 a) = weierstrassAlgHomZmodDef_6 e 0 a := by
  have hx : σ ((e a).xRep 0) = (e a).xRep 0 := by
    rw [← aux_lem_9771 σ, hσ a, Matrix.one_mulVec]
  simp only [weierstrassAlgHomZmodDef_6, map_div₀, map_mul, map_add, AlgEquiv.commutes, map_ofNat, hx]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem alg_hom_ne_zero_of_weierstrass_ring_hom_lem
    (h_step_8035 : matrixZmodDef_19) (h_step_25124 : zmodComplexDef_3) (h_step_30533 : ringHomZmodComplexDef) (aux_sym_7253 : zmodDef_293)
    (h_step_18403 : zmodComplexDef_18) (h_step_19722 : mvpolyPolyRingHomDef) (h_step_8352 : matrixZmodFinsetDef) (h_step_40867 : complexDef_569)
    (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) (h_step_30556 : zmodComplexDef_7) (h_step_23143 : valuationMvpolyPolyDef_2)
    (h_step_8187 : polyIdealAlgHomDef_3) (h_step_22712 : polyIdealAlgHomDef) (h_step_21208 : mvpolyIdealAlgHomDef_6)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : aux_decl_720 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : algHomComapDef_4 w v) (h_step_35262 : aux_sym_7900 v (6 * p : F) = 0)
    (aux_sym_6589 : 0 < -aux_sym_7900 v (aux_sym_4971 W) ∧ -aux_sym_7900 v (aux_sym_4971 W) < p) :
    ∃ y : L, y ≠ 0 ∧ (∀ σ : L ≃ₐ[F] L, AuxNs2996 P.e σ 1 → σ y = y) ∧
      ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (p : ℤ) * aux_sym_7900 w y = auxDef_3039 (F := F) w * m := by
  have hpp : (p : ℕ).Prime := Fact.out
  have hN : 0 < auxDef_3039 (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_step_26083 : aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)) = auxDef_3039 (F := F) w * aux_sym_7900 v (aux_sym_4971 W) :=
    aux_sym_1832 hwv _
  have h_step_30554 : aux_sym_7900 w (algebraMap F L (aux_sym_4971 W)) < 0 := by
    rw [h_step_26083]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hN) (by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := alg_hom_zmod_ne_zero_of_weierstrass_lem_3 h_step_8035 h_step_25124 h_step_30533 aux_sym_7253 h_step_18403 h_step_19722 h_step_8352 h_step_40867
    h_step_23508 aux_sym_5952 h_step_30556 h_step_23143 h_step_8187 h_step_22712 h_step_21208 hΔ hp hζ P hwv h_step_35262 aux_sym_6589
  refine ⟨weierstrassAlgHomZmodDef_6 P.e 0 a - weierstrassAlgHomZmodDef_6 P.e 0 b, ?_, ?_,
    (p - 1) * aux_sym_7900 v (aux_sym_4971 W), ?_, ?_⟩
  ·
    intro h0
    rw [h0] at hab
    have h_step_51736 : aux_sym_7900 w (0 : L) = 0 := by simp [aux_sym_7900]
    rw [h_step_51736, mul_zero] at hab
    have hp1 : (0 : ℤ) < p - 1 := by
      have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
      omega
    nlinarith
  · intro σ hσ
    rw [map_sub, eq_of_weierstrass_alg_hom_lem_14 P.e hσ, eq_of_weierstrass_alg_hom_lem_14 P.e hσ]
  ·
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
    rintro hd
    rcases hpz.dvd_or_dvd hd with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : 0 < t := by nlinarith
      have h3 : t < 1 := by nlinarith
      omega
    · have h1 : t < 0 := by nlinarith
      have h3 : -1 < t := by nlinarith
      omega
  · rw [hab, h_step_26083]
    ring

end AuxNs3019
