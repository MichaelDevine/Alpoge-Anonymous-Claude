module

public import Proofs.MvPolynomial.MvpolyPolyMatrix35
public import Proofs.MvPolynomial.MvpolyPolyIdealEq13

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma aeval_eval_eq_of_mvpoly_lem_29 (𝒢 : AuxNs6719 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.aux_sym_313 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, AuxNs6719.aux_sym_313]

private lemma aeval_eval_eq_of_mvpoly_lem_74 (𝒢 : AuxNs6719 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = auxDef_8561 E (𝒢.aux_sym_313 x) (eval x q) := by
  rw [auxDef_8561, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.aux_sym_313 x) from
      RingHom.ext fun R => aeval_eval_eq_of_mvpoly_lem_29 𝒢 x R]

private lemma mem_of_mvpoly_ideal_lem_6 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma mvpoly_poly_mem_of_ideal_lem_3 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : AuxNs6719 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (𝒢.aux_sym_313 x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have aux_sym_1068 : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, h_step_7437, hE⟩ := hint i
    refine ⟨E, h_step_7437, ?_⟩
    rw [← Polynomial.aeval_def, aux_sym_1068, Ideal.Quotient.eq_zero_iff_mem]
    refine mem_of_mvpoly_ideal_lem_6 hP _ fun x hx => ?_
    rw [aeval_eval_eq_of_mvpoly_lem_74, eval_X]
    exact hE x hx
  have hB : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P B) := by
    induction B using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk P (C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C a) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      exact hp.mul (hX i)
  obtain ⟨E, h_step_7437, hE⟩ := hB
  refine ⟨E, h_step_7437, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← aux_sym_1068, Polynomial.aeval_def]
  exact hE

private lemma mvpoly_complex_ne_zero_of_poly_lem [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : AuxNs6719 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (𝒢.aux_sym_313 x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, h_step_7437, hE⟩ := mvpoly_poly_mem_of_ideal_lem_3 hP 𝒢 hint B
  obtain ⟨q, h_step_12015, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E h_step_7437.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at h_step_12015
  have h_step_38416 : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [h_step_12015, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ h_step_38416
  rw [aeval_eval_eq_of_mvpoly_lem_74, h0, auxDef_8561,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def AuxNs6719.mvpolyPolyComplexDef_39 (𝒢 : AuxNs6719 ι d) (c : MvPolynomial (Fin d) ℂ) :
    AuxNs6719 ι d :=
  { 𝒢 with aux_sym_8326 := 𝒢.aux_sym_8326 * c, aux_sym_1845 := fun i => Polynomial.C c * 𝒢.aux_sym_1845 i }

private lemma eval_ne_zero_of_mvpoly_complex_lem_2 (𝒢 : AuxNs6719 ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.mvpolyPolyComplexDef_39 c).aux_sym_8326 ≠ 0) :
    eval s 𝒢.aux_sym_8326 ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.aux_sym_8326 * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma of_mvpoly_ideal_lem_7 {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : AuxNs6719 ι d) (hG : 𝒢.aux_decl_163 P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.mvpolyPolyComplexDef_39 c).aux_decl_163 P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, h_step_23817, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => h_step_23817 s y (eval_ne_zero_of_mvpoly_complex_lem_2 𝒢 c s hs).1 hy,
    fun s hs => hsep s (eval_ne_zero_of_mvpoly_complex_lem_2 𝒢 c s hs).1⟩
  obtain ⟨hhx, h_step_48548⟩ := hnum x hx (eval_ne_zero_of_mvpoly_complex_lem_2 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.aux_sym_313 x) (𝒢.aux_sym_8326 * c) * x i =
    auxDef_8561 (Polynomial.C c * 𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 x) (eval x 𝒢.sep)
  rw [map_mul, auxDef_8561, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← auxDef_8561, ← h_step_48548 i]
  ring

public theorem aux_lem_4630 : mvpolyIdealComplexDef_20 := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, h_step_30259⟩ := mvpoly_complex_ne_zero_of_poly_lem hP 𝒢 hG.2.2.2.2.1 hB
  refine (aux_lem_25853 ι P h d (𝒢.mvpolyPolyComplexDef_39 c) hP
    (of_mvpoly_ideal_lem_7 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := eval_ne_zero_of_mvpoly_complex_lem_2 𝒢 c _ hx0
  exact ⟨hx, hD, h_step_30259 x hx hcx⟩

end aux_sym_5167.aux_sym_6953
