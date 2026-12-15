import Proofs.SchemesCurves.SchemesCurvesNs392SubmoduleMem4

noncomputable section
namespace Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs392
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

variable {E K : Type} [Field E] [Field K] [Algebra E K]

lemma artin_galois_eq_lem_7100 (matrix_linear_eq_lem_7804 : SchemesCurvesStruct166) [NumberField E] (hK : IsFunctionField E K) (d : Derivation E K K) (t : K) (m : ℕ)
    (hD : ∀ u, D E K u = d u • D E K t) (φ : K)
    (hφ : ∀ W : ValuationSubring K, Over E W → φ • power_2 E m (D E K t) ∈ pluriformsOn E m (W : Set K))
    (u : K) (hu : Transcendental E u) :
    ∃ c : convex_measure_eq_lem_122 E u →₀ convex_measure_eq_lem_122 E u, ∑ i ∈ c.support, (c i : K) * d (i : K) ^ m = φ := by
  have hA : ArtinGaloisStruct650 (convex_measure_eq_lem_122 E u) := (matrix_linear_eq_lem_7804.standard E K hK.1 u hu).1.1
  have hsep := matrix_linear_eq_lem_7804.IsMvpolyPolyExistsPred114 E K hK.1
  have h_mem_hyp_2074 := submodule_mem_lem_4 matrix_linear_eq_lem_7804.val_fld_3836 (convex_measure_eq_lem_122 E u) hA (fun x => d x) m φ ?_
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_mem_hyp_2074
    exact ⟨c, by rw [← hc]; rfl⟩
  · intro W hW
    have h_step_hyp_61058 : Over E W := fun c => hW (Subalgebra.algebraMap_mem _ c)
    obtain ⟨z, hz, h_step_hyp_38174, hiff⟩ := matrix_linear_eq_lem_7804.val_fld_2046 E K hK.1 (convex_measure_eq_lem_122 E u) W hA hW
    have h_norm_lt_hyp_44 : d z ≠ 0 := by
      intro h0
      have h1 : D E K z = 0 := by rw [hD, h0, zero_smul]
      have h2 : (fun s : K => s • D E K z) 1 = (fun s : K => s • D E K z) 0 := by
        simp only [h1, smul_zero]
      exact one_ne_zero ((hsep.2.2 z h_step_hyp_38174).1 h2)
    refine ⟨z, hz, h_norm_lt_hyp_44, ?_⟩
    apply (hiff m _).1
    have e : (φ * (d z ^ m)⁻¹) • power_2 E m (D E K z) = φ • power_2 E m (D E K t) := by
      rw [hD z, schemes_curves_eq_lem_836, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_norm_lt_hyp_44), mul_one]
    rw [e]; exact hφ W h_step_hyp_61058

lemma norm_le_lem_28 (σ : E →+* ℂ) (u c : K) (hc : c ∈ Algebra.adjoin E {u}) :
    ∃ M : ℝ, ∀ χ : AbelianHeightsNs2 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 c‖ ≤ M := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨1, fun χ h => h⟩
  | algebraMap r =>
    refine ⟨‖σ r‖, fun χ _ => ?_⟩
    rw [← RingHom.comp_apply, χ.2]
  | add x y _ _ hx hy =>
    obtain ⟨MatrixLinearNs328, h1⟩ := hx
    obtain ⟨M2, h2⟩ := hy
    exact ⟨MatrixLinearNs328 + M2, fun χ h => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 χ h) (h2 χ h))⟩
  | mul x y _ _ hx hy =>
    obtain ⟨MatrixLinearNs328, h1⟩ := hx
    obtain ⟨M2, h2⟩ := hy
    exact ⟨MatrixLinearNs328 * M2, fun χ h => by
      rw [map_mul, norm_mul]
      exact mul_le_mul (h1 χ h) (h2 χ h) (norm_nonneg _) ((norm_nonneg _).trans (h1 χ h))⟩

lemma exp_norm_le_of_mvpoly_poly_lem_4 (q : Polynomial ℂ) (hq : q.Monic) (M : ℕ → ℝ) (hM : ∀ k, ‖q.coeff k‖ ≤ M k)
    (z : ℂ) (hz : q.eval z = 0) : ‖z‖ ≤ max 1 (∑ k ∈ Finset.range q.natDegree, M k) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hlt
  have prop_fld_1538 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (hM k)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, one_mul] at hz
  have h_mem_hyp_3560 : z ^ q.natDegree = -∑ i ∈ Finset.range q.natDegree, q.coeff i * z ^ i := by linear_combination hz
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | hpos
  · rw [h0] at h_mem_hyp_3560; simp at h_mem_hyp_3560
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk] at h_mem_hyp_3560 h2
  have hb : ‖z‖ ^ (k + 1) ≤ (∑ i ∈ Finset.range (k + 1), M i) * ‖z‖ ^ k := by
    calc ‖z‖ ^ (k + 1) = ‖∑ i ∈ Finset.range (k + 1), q.coeff i * z ^ i‖ := by
          rw [← norm_pow, h_mem_hyp_3560, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (k + 1), ‖q.coeff i * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (k + 1), M i * ‖z‖ ^ k := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow]
          refine mul_le_mul (hM i) (pow_le_pow_right₀ h1.le ?_) (by positivity) (prop_fld_1538 i)
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      _ = (∑ i ∈ Finset.range (k + 1), M i) * ‖z‖ ^ k := by rw [Finset.sum_mul]
  have h_lt_hyp_1972 : 0 < ‖z‖ ^ k := by positivity
  have h3 : ‖z‖ ^ k * ‖z‖ ≤ ‖z‖ ^ k * ∑ i ∈ Finset.range (k + 1), M i := by
    rw [← pow_succ, mul_comm (‖z‖ ^ k)]; exact hb
  have := le_of_mul_le_mul_left h3 h_lt_hyp_1972
  linarith

lemma norm_le_lem_544 (σ : E →+* ℂ) (u b : K) (hb : b ∈ convex_measure_eq_lem_122 E u) :
    ∃ B : ℝ, ∀ χ : AbelianHeightsNs2 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 b‖ ≤ B := by
  have hb' : IsIntegral (Algebra.adjoin E {u}) b := hb
  obtain ⟨p, hp, hpb⟩ := hb'
  have hc : ∀ k, ∃ M : ℝ, ∀ χ : AbelianHeightsNs2 K σ, ‖χ.1 u‖ ≤ 1 → ‖χ.1 (p.coeff k : K)‖ ≤ M :=
    fun k => norm_le_lem_28 σ u _ (p.coeff k).2
  choose M hM using hc
  refine ⟨max 1 (∑ k ∈ Finset.range p.natDegree, M k), fun χ hχ => ?_⟩
  let ψ : Algebra.adjoin E {u} →+* ℂ := χ.1.comp (algebraMap (Algebra.adjoin E {u}) K)
  have h_step_hyp_18768 : (p.map ψ).Monic := hp.map ψ
  have IsPolyCoeffNatDegLePred6 : (p.map ψ).natDegree = p.natDegree := hp.natDegree_map ψ
  have heval : (p.map ψ).eval (χ.1 b) = 0 := by
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, hpb, map_zero]
  have := exp_norm_le_of_mvpoly_poly_lem_4 (p.map ψ) h_step_hyp_18768 M (fun k => by rw [Polynomial.coeff_map]; exact hM k χ hχ) _ heval
  rwa [IsPolyCoeffNatDegLePred6] at this

end Arithmetic2.Parshin.SchemeSetting.SchemesCurvesNs392
