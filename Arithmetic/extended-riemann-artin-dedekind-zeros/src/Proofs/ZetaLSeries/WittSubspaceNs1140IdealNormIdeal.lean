module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2070
public import Proofs.CombinatoricsGraph.WittSubspaceNs1140SumProdMem
public import Proofs.ArtinGalois.CoreArithmeticNs70ArtinGaloisPrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure550

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open NumberField

private theorem ideal_norm_ideal_eq_lem_30 (a : 𝓞 ℚ) :
    Ideal.absNorm (Ideal.span {a}) = (Rat.ringOfIntegersEquiv a).natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  have ha : ((Rat.ringOfIntegersEquiv a : ℤ) : 𝓞 ℚ) = a := by
    have h := map_intCast Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv a)
    rw [Int.cast_id, RingEquiv.symm_apply_apply] at h
    exact h.symm
  calc Algebra.norm ℤ a
      = Algebra.norm ℤ (algebraMap ℤ (𝓞 ℚ) (Rat.ringOfIntegersEquiv a)) := by simp [ha]
    _ = Rat.ringOfIntegersEquiv a ^ Module.finrank ℤ (𝓞 ℚ) := Algebra.norm_algebraMap _
    _ = Rat.ringOfIntegersEquiv a := by
        rw [NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one]

private theorem ideal_norm_ideal_card_eq_lem_2 {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // Ideal.absNorm I = n} = 1 := by
  haveI : IsPrincipalIdealRing (𝓞 ℚ) := classNumber_eq_one_iff.mp Rat.classNumber_eq
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨Ideal.span {(n : 𝓞 ℚ)}, ?_⟩⟩⟩
  · obtain ⟨I, hI⟩ := I
    obtain ⟨J, matrix_eq_zero_lem_168⟩ := J
    simp only
    rw [← Submodule.IsPrincipal.span_singleton_generator I,
      ← Submodule.IsPrincipal.span_singleton_generator J] at *
    rw [ideal_norm_ideal_eq_lem_30] at hI matrix_eq_zero_lem_168
    rcases Int.natAbs_eq_natAbs_iff.mp (hI.trans matrix_eq_zero_lem_168.symm) with h | h
    · rw [Rat.ringOfIntegersEquiv.injective h]
    · have h' : Submodule.IsPrincipal.generator I = -Submodule.IsPrincipal.generator J :=
        Rat.ringOfIntegersEquiv.injective (by rw [h, map_neg])
      rw [h']
      exact Ideal.span_singleton_neg _
  · rw [ideal_norm_ideal_eq_lem_30, map_natCast, Int.natAbs_natCast]

private theorem dedekind_zeta_riemann_zeta_lseries_lt_lem {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, dedekindZeta]
  refine LSeries_congr (fun {n} hn => ?_) s
  simp only [ideal_norm_ideal_card_eq_lem_2 hn, Nat.cast_one, Pi.one_apply]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem zeta_lseries_ne_zero_of_diff_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_eq_hyp_8116 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ coreArithmeticDef_2070 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) *
      Complex.exp (repSumDef (artinGaloisDef_1276 (⊤ : Subgroup Gal(M/ℚ)) 1) s)) :
    F (1 / 2) ≠ 0 := by
  have hG : ∀ s : ℂ, 1 < s.re → F s = (s - 1) * riemannZeta s := by
    intro s hs
    have h1 : coreArithmeticDef_2070 (1 : (⊤ : Subgroup Gal(M/ℚ)) →* ℂˣ) = 1 := by simp [coreArithmeticDef_2070]
    have h2 : artinGaloisDef_1276 (⊤ : Subgroup Gal(M/ℚ)) 1 = fun _ => (1 : ℂ) := funext combinatorics_graph_eq_lem_498
    rw [h_eq_hyp_8116 s hs, h1, pow_one, h2, ArtinDedekindLSeries.CoreArithmeticNs70.dedekind_zeta_eq_of_galois_lem (K := ℚ) (L := M) hs,
      dedekind_zeta_riemann_zeta_lseries_lt_lem hs]
  have hU : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp) 1).isPreconnected
  have hFa : AnalyticOnNhd ℂ F ({1}ᶜ : Set ℂ) :=
    hF.differentiableOn.analyticOnNhd isOpen_compl_singleton
  have h_le_hyp_4510 : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd (fun s hs => ((differentiableAt_id.sub_const 1).mul
      (differentiableAt_riemannZeta (Set.mem_compl_singleton_iff.mp hs))).differentiableWithinAt)
      isOpen_compl_singleton
  have h2U : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : F =ᶠ[nhds (2 : ℂ)] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact hG s hs
  have heq := hFa.eqOn_of_preconnected_of_eventuallyEq h_le_hyp_4510 hU h2U matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_le_hyp_1738 : (1 / 2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by
    rw [Set.mem_compl_singleton_iff]
    norm_num
  rw [heq h_le_hyp_1738]
  have hz : riemannZeta ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
    AnalyticZeroFree.riemann_zeta_ne_zero_lem_10 (by norm_num) (by norm_num)
  refine mul_ne_zero (by norm_num) ?_
  simpa using hz

end ArtinDedekindLSeries.WittSubspaceNs1140
