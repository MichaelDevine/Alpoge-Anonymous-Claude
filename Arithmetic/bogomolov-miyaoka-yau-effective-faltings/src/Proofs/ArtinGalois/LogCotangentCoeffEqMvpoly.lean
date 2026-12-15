import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
import Proofs.ArtinGalois.LogCotangentFinrankLe
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section
namespace Corollaries.LogCotangent
open NumberField ExplicitBounds.PolynomialRingsNs24 ArtinGaloisRingNs MvPolynomial Arithmetic2.V.EffectiveForm
namespace ArtinGaloisNs698

theorem coeff_eq_of_mvpoly_poly_lem_4 (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem core_arithmetic_lt_lem_66 {E : Type} [Field E] {g : ℕ} {t : E} (h : Exceptional g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, h_ne_zero_hyp_280, ⟨-, hHs⟩, h_eq_hyp_7448⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 h_ne_zero_hyp_280
  have h_step_hyp_29500 : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact h_eq_hyp_7448
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) h_step_hyp_29500⟩
  rw [Polynomial.leadingCoeff, coeff_eq_of_mvpoly_poly_lem_4]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end ArtinGaloisNs698

open ArtinGaloisNs698 in
theorem artin_galois_le_lem_3242 : ArtinGaloisNs698 := by
  intro G G' matrix_eq_zero_lem_168 g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((matrix_eq_zero_lem_168.1.2 g).trans ((matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_3312 g).trans (by simpa using matrix_eq_zero_lem_168.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] artinGaloisDef_782 := IsAlgClosure.equiv ℚ E artinGaloisDef_782
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : artinGaloisDef_782 →+* PadicAlgCl p := (IsAlgClosed.lift : artinGaloisDef_782 →ₐ[ℚ] PadicAlgCl p).toRingHom
  let coreArithmeticDef_222 := eA.comp (φ : E →+* artinGaloisDef_782)
  refine ⟨p, artinGaloisDef_208 coreArithmeticDef_222, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [val_iff_lem_4, map_natCast]
    exact AbelianHeightsNs2.norm_iff_lem_4.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := core_arithmetic_lt_lem_66 (hV.2 t ht)
    have := norm_le_lem_906 (hci.map coreArithmeticDef_222.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, norm_eq_of_prime_lem_50 p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := finrank_norm_exists_lem F coreArithmeticDef_222
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, artin_galois_prop_of_norm_lem_10 coreArithmeticDef_222 _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact finrank_ncard_val_exists_lem F φ eA

end Corollaries.LogCotangent
