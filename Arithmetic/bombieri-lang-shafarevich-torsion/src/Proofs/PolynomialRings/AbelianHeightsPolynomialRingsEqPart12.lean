module

public import Proofs.PolynomialRings.AbelianHeightsMatrix34
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart31

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_504 (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, PolynomialRingsNs2284.combinatorics_graph_eq_of_finrank_lem]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1292 (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x q) := by
  rw [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) from
      RingHom.ext fun R => polynomial_rings_eq_of_mvpoly_poly_lem_504 𝒢 x R]

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_48 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) :
    q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma mvpoly_poly_mem_lem_108 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : PolynomialRingsNs2284 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (x i) = 0) (B : MvPolynomial ι ℂ) :
    ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  have artin_galois_eq_lem_782 : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, h_le_hyp_2016, hE⟩ := hint i
    refine ⟨E, h_le_hyp_2016, ?_⟩
    rw [← Polynomial.aeval_def, artin_galois_eq_lem_782, Ideal.Quotient.eq_zero_iff_mem]
    refine polynomial_rings_mem_of_mvpoly_poly_lem_48 hP _ fun x hx => ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_1292, eval_X]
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
  obtain ⟨E, h_le_hyp_2016, hE⟩ := hB
  refine ⟨E, h_le_hyp_2016, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← artin_galois_eq_lem_782, Polynomial.aeval_def]
  exact hE

private lemma mvpoly_poly_ne_zero_lem_36 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) (𝒢 : PolynomialRingsNs2284 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (x i) = 0)
    {B : MvPolynomial ι ℂ} (hB : B ∉ P) :
    ∃ c : MvPolynomial (Fin d) ℂ, c ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) c ≠ 0 → eval x B ≠ 0 := by
  obtain ⟨E, h_le_hyp_2016, hE⟩ := mvpoly_poly_mem_lem_108 hP 𝒢 hint B
  obtain ⟨q, h_zmod_eq_hyp_14, hq⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E h_le_hyp_2016.ne_zero 0
  rw [map_zero, sub_zero, Polynomial.X_dvd_iff] at hq
  rw [map_zero, sub_zero] at h_zmod_eq_hyp_14
  have h_ideal_hyp_104 : q.eval₂ (aeval 𝒢.coord).toRingHom B ∈ P := by
    rw [h_zmod_eq_hyp_14, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hE
    exact (hP.mem_or_mem hE).resolve_left fun h => hB (hP.mem_of_pow_mem _ h)
  refine ⟨q.coeff 0, hq, fun x hx hc h0 => hc ?_⟩
  have h : eval x (q.eval₂ (aeval 𝒢.coord).toRingHom B) = 0 := by
    simpa [MvPolynomial.coe_aeval_eq_eval] using hx _ h_ideal_hyp_104
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1292, h0, mvpolyPolyMvpolyDef_266,
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h

private def PolynomialRingsNs2284.mvpolyPolyDef_1160 (𝒢 : PolynomialRingsNs2284 ι d) (c : MvPolynomial (Fin d) ℂ) :
    PolynomialRingsNs2284 ι d :=
  { 𝒢 with matrix_linear_eq_lem_10600 := 𝒢.matrix_linear_eq_lem_10600 * c, coreArithmeticDef_472 := fun i => Polynomial.C c * 𝒢.coreArithmeticDef_472 i }

private lemma polynomial_rings_ne_zero_of_mvpoly_poly_lem_8 (𝒢 : PolynomialRingsNs2284 ι d) (c : MvPolynomial (Fin d) ℂ)
    (s : Fin d → ℂ) (hs : eval s (𝒢.mvpolyPolyDef_1160 c).matrix_linear_eq_lem_10600 ≠ 0) :
    eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧ eval s c ≠ 0 := by
  change eval s (𝒢.matrix_linear_eq_lem_10600 * c) ≠ 0 at hs
  rw [map_mul] at hs
  exact mul_ne_zero_iff.mp hs

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_182 {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ}
    (𝒢 : PolynomialRingsNs2284 ι d) (hG : 𝒢.IsPresentation P h) {c : MvPolynomial (Fin d) ℂ}
    (hc : c ≠ 0) : (𝒢.mvpolyPolyDef_1160 c).IsPresentation P h := by
  obtain ⟨hm, hirr, hD, hind, hint, hF, hnum, h_step_hyp_26934, hsep⟩ := hG
  refine ⟨hm, hirr, mul_ne_zero hD hc, hind, hint, hF, fun x hx hx0 => ?_,
    fun s y hs hy => h_step_hyp_26934 s y (polynomial_rings_ne_zero_of_mvpoly_poly_lem_8 𝒢 c s hs).1 hy,
    fun s hs => hsep s (polynomial_rings_ne_zero_of_mvpoly_poly_lem_8 𝒢 c s hs).1⟩
  obtain ⟨hhx, h_ne_zero_hyp_1812⟩ := hnum x hx (polynomial_rings_ne_zero_of_mvpoly_poly_lem_8 𝒢 c _ hx0).1
  refine ⟨hhx, fun i => ?_⟩
  change eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) (𝒢.matrix_linear_eq_lem_10600 * c) * x i =
    mvpolyPolyMvpolyDef_266 (Polynomial.C c * 𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep)
  rw [map_mul, mvpolyPolyMvpolyDef_266, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C,
    Polynomial.eval_C, ← mvpolyPolyMvpolyDef_266, ← h_ne_zero_hyp_1812 i]
  ring

public theorem polynomial_rings_eq_lem_954 : MvpolyPolyIdealStruct40 := by
  intro ι _ P h d 𝒢 B hP hG hB
  obtain ⟨c, hc, h_eq_hyp_5226⟩ := mvpoly_poly_ne_zero_lem_36 hP 𝒢 hG.2.2.2.2.1 hB
  refine (polynomial_rings_eq_lem_5800 ι P h d (𝒢.mvpolyPolyDef_1160 c) hP
    (polynomial_rings_prop_of_mvpoly_poly_lem_182 𝒢 hG hc)).trans (closure_mono ?_)
  rintro x ⟨hx, hx0⟩
  obtain ⟨hD, hcx⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_8 𝒢 c _ hx0
  exact ⟨hx, hD, h_eq_hyp_5226 x hx hcx⟩

end Arithmetic2.AbelianHeights
