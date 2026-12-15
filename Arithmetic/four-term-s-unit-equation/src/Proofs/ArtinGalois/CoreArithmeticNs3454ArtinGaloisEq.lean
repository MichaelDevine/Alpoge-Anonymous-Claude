module
public import Proofs.ArtinGalois.CoreArithmeticNs3454ArtinGaloisNs2542
public import Proofs.SchemesCurves.CoreArithmeticNs3454SchemesCurves494

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454
namespace ArtinGaloisNs2790

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem artin_galois_eq_lem_7626 (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem artin_galois_prop_lem_1470 {O : ValuationSubring K} {π : K} (hO : IsArtinGaloisMemPred28 k K O)
    (hπ : IsValIffPred K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_eq_lem_3784 {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = mvpolyPolyDerivDef_20 k K t u • KaehlerDifferential.D k K t := by
  simp only [mvpolyPolyDerivDef_20, h, ↓reduceDIte]
  exact h.choose_spec

theorem artin_galois_eq_lem_7164 (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end ArtinGaloisNs2790

open ArtinGaloisNs2790 in
theorem deriv_eq_lem_586 : ArtinGaloisNs2790 := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have matrix_linear_mem_lem_1702 := artin_galois_eq_lem_7626 t ht hfin
  obtain ⟨mvpolyPolyDef_504, hbt⟩ := SchemesCurvesNs378.sum_exists_lem matrix_linear_mem_lem_1702 t ht
  obtain ⟨h_step_hyp_56644, h_ne_zero_hyp_788⟩ := SchemesCurvesNs378.sum_exists_lem matrix_linear_mem_lem_1702 π (artin_galois_prop_lem_1470 hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ mvpolyPolyDef_504.ne_zero ()
  have h_step_hyp_10542 : KaehlerDifferential.D k K π ≠ 0 := h_ne_zero_hyp_788 ▸ h_step_hyp_56644.ne_zero ()
  have hq : KaehlerDifferential.D k K π = mvpolyPolyDerivDef_20 k K t π • KaehlerDifferential.D k K t :=
    artin_galois_eq_lem_3784 ⟨mvpolyPolyDef_504.repr _ (), hbt ▸ artin_galois_eq_lem_7164 mvpolyPolyDef_504 _⟩
  have polynomial_rings_eq_lem_1442 : mvpolyPolyDerivDef_20 k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact h_step_hyp_10542 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = mvpolyPolyDerivDef_20 k K π u • KaehlerDifferential.D k K π :=
    fun u => artin_galois_eq_lem_3784 ⟨h_step_hyp_56644.repr _ (), h_ne_zero_hyp_788 ▸ artin_galois_eq_lem_7164 h_step_hyp_56644 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * mvpolyPolyDerivDef_20 k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ polynomial_rings_eq_lem_1442]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / mvpolyPolyDerivDef_20 k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ polynomial_rings_eq_lem_1442]

end Arithmetic2.CoreArithmeticNs3454
