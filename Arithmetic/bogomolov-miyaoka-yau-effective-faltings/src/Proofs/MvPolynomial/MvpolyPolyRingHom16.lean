module

public import Proofs.Derivation.DerivationMvpolyMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303
open MvPolynomial
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)

namespace AuxNs1932

lemma aeval_eval_of_mvpoly_lem_13 {σ K : Type} [CommRing K] (y : K) (x : σ → K)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y x) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval x).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

lemma coeff_le_of_mvpoly_lem_12 {σ : Type} (P : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ mvpolyCoeffSumDef_18 P := by
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm]
    simp

lemma coeff_aeval_eq_zero_of_mvpoly_lem_8 {F : Type} [Field F] (𝒢 : Germ F) {σ : Type} (x : σ → 𝒢.K)
    (hx : ∀ i, x i ∈ 𝒢.z.A) (g : 𝒢.K) (hg : g ∈ 𝒢.z.A) (hg0 : g ≠ 0) (aux_sym_1515 : 𝒢.z.val g = 0)
    (Q : Polynomial (MvPolynomial σ ℤ)) (hQ : Q.eval₂ (aeval x).toRingHom g = 0) :
    aeval (𝒢.z.val ∘ x) (Q.coeff Q.natTrailingDegree) = 0 := by
  set θ : MvPolynomial σ ℤ →+* 𝒢.z.A := (aeval fun i => (⟨x i, hx i⟩ : 𝒢.z.A)).toRingHom
  have hθ : 𝒢.z.A.subtype.comp θ = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ]
  have h_step_30648 : 𝒢.z.φ.comp θ = (aeval (𝒢.z.val ∘ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [θ]
    · intro i; simp [θ, AuxStruct13.val, hx i]
  set aux_sym_1756 : 𝒢.z.A := ⟨g, hg⟩
  have hgA : aux_sym_1756 ≠ 0 := fun h => hg0 (congrArg Subtype.val h)
  have hφg : 𝒢.z.φ aux_sym_1756 = 0 := by simpa [AuxStruct13.val, hg, aux_sym_1756] using aux_sym_1515
  obtain ⟨R, hR⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h1 : Q.eval₂ θ aux_sym_1756 = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ Q θ 𝒢.z.A.subtype aux_sym_1756
    simp only [Subring.coe_subtype] at this
    rw [this, hθ]
    simpa [aux_sym_1756] using hQ
  have h2 : R.eval₂ θ aux_sym_1756 = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hgA)
  have h3 : Q.coeff Q.natTrailingDegree = R.coeff 0 := by
    have := Polynomial.coeff_X_pow_mul R Q.natTrailingDegree 0
    rw [← hR, zero_add] at this
    exact this
  have h4 := Polynomial.hom_eval₂ R θ 𝒢.z.φ aux_sym_1756
  rw [h2, hφg, Polynomial.eval₂_at_zero, map_zero, h_step_30648] at h4
  rw [h3]
  exact h4.symm

end AuxNs1932

open AuxNs1932 in
theorem aux_lem_19087 : AuxNs1932 := by
  intro F _ 𝒢 X L g hg hg0 aux_sym_1515 ⟨P, hP0, ⟨aux_sym_8921, hnorm⟩, h_step_38128⟩
  set Q := optionEquivLeft ℤ (Fin 𝒢.s) P
  refine ⟨Q.coeff Q.natTrailingDegree, ?_, ?_, ?_, ?_⟩
  · have hQ : Q ≠ 0 := by simpa [Q] using hP0
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQ
  · exact (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans aux_sym_8921
  · intro e
    rw [optionEquivLeft_coeff_coeff]
    exact (coeff_le_of_mvpoly_lem_12 _ _).trans hnorm
  · refine coeff_aeval_eq_zero_of_mvpoly_lem_8 𝒢 𝒢.T 𝒢.mem g hg hg0 aux_sym_1515 Q ?_
    rw [← aeval_eval_of_mvpoly_lem_13]
    exact h_step_38128

end aux_sym_5167.V.AuxNs1303
