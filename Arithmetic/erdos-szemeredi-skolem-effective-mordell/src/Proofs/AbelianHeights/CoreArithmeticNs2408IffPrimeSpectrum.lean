module
public import Proofs.SchemesCurves.CoreArithmeticNs2468SubmoduleMem232
public import Proofs.PolynomialRings.ArtinGaloisNs2892IndependenceDerivEqMvpoly
public import Proofs.AbelianHeights.MatrixLinearNs1212IdealMem256
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open NumberField IsDedekindDomain Neron Dual
open scoped NNReal ENNReal nonZeroDivisors

namespace CoreArithmeticNs2468

theorem val_iff_of_prime_spectrum_lem_4 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    (O : Subalgebra (𝓞 L) K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) :
    (∀ c : L, algebraMap L K c ∈ O) ∨
      ∃ w : HeightOneSpectrum (𝓞 L), ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
  classical
  by_cases h : ∀ c : L, algebraMap L K c ∈ O
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨c₀, hc₀⟩ := h
  let V : ValuationSubring L := (ArtinGaloisNs2892.abelianHeightsDef_132 O hO).comap (algebraMap L K)
  have hV : ∀ c, c ∈ V ↔ algebraMap L K c ∈ O := fun c => by
    rw [ValuationSubring.mem_comap]
    exact Iff.rfl
  have hint : ∀ r : 𝓞 L, (r : L) ∈ V := fun r => by
    rw [hV, ← IsScalarTower.algebraMap_apply]
    exact O.algebraMap_mem r
  let p : Ideal (𝓞 L) :=
    { carrier := {r | V.valuation (algebraMap (𝓞 L) L r) < 1}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, map_add] at hx hy ⊢
        exact lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at hx ⊢
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (hint c))) hx }
  have hp : ∀ r : 𝓞 L, r ∈ p ↔ V.valuation (r : L) < 1 := fun r => Iff.rfl
  have h_step_hyp_52700 : ∀ x y : 𝓞 L, ((x * y : 𝓞 L) : L) = (x : L) * (y : L) := fun x y => map_mul (algebraMap (𝓞 L) L) x y
  have hprime : p.IsPrime := by
    refine ⟨fun h1 => ?_, fun {x y} hxy => ?_⟩
    · have := (hp 1).1 (h1 ▸ Submodule.mem_top)
      simp at this
    · rw [hp, h_step_hyp_52700, map_mul] at hxy
      by_contra coeff_ne_zero_of_val_lem
      push_neg at coeff_ne_zero_of_val_lem
      rw [hp, hp, not_lt, not_lt] at coeff_ne_zero_of_val_lem
      have hx1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint x)) coeff_ne_zero_of_val_lem.1
      have hy1 := le_antisymm ((V.valuation_le_one_iff _).2 (hint y)) coeff_ne_zero_of_val_lem.2
      rw [hx1, hy1, one_mul] at hxy
      exact lt_irrefl _ hxy
  have coeff_ne_zero_of_val_lem : p ≠ ⊥ := by
    intro hbot
    apply hc₀
    obtain ⟨⟨r, d⟩, hrd⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ c₀
    dsimp only at hrd
    rw [← hrd, ← hV, IsFractionRing.mk'_eq_div]
    have core_arithmetic_exists_lem_828 : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
    have core_arithmetic_eq_lem_3242 : V.valuation ((d : 𝓞 L) : L) = 1 := by
      refine le_antisymm ((V.valuation_le_one_iff _).2 (hint _)) (not_lt.1 fun hlt => core_arithmetic_exists_lem_828 ?_)
      have : (d : 𝓞 L) ∈ p := (hp _).2 hlt
      rw [hbot] at this
      exact this
    rw [div_eq_mul_inv]
    refine V.mul_mem _ _ (hint r) ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, core_arithmetic_eq_lem_3242, inv_one]
  let w : HeightOneSpectrum (𝓞 L) := ⟨p, hprime, coeff_ne_zero_of_val_lem⟩
  refine ⟨w, fun c => ?_⟩
  rw [← hV]
  refine Neron.MatrixLinearNs1212.ideal_mem_lem_256 L w V hint (fun r hr x hx hrx => ?_) c
  have h1 : V.valuation ((r : L) * x) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hx)) ((hp r).1 hr)
  rw [hrx, map_one] at h1
  exact lt_irrefl _ h1

theorem abelian_heights_prop_of_prime_spectrum_coeff_lem (hF : ConvexMeasureNs1966) {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F]
    [Algebra ArtinGaloisStruct462 F] (a : L →+* ArtinGaloisStruct462) (ψ : K →+* F) (polynomial_rings_eq_lem_148 : SchemesCurvesNs520 a ψ) {g : ℕ} (m : AbelianHeightsNs168 L K g)
    (n : ℕ) (hn : ∀ s : ArtinGaloisDefsNs6, s.v n * artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) ≤ 1)
    (w : HeightOneSpectrum (𝓞 L)) (O : Subalgebra (𝓞 L) K) (hO : IsSmoothPlace L O)
    (hw : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) :
    RegularOn L (O : Set K) (algebraMap L K (n : L) • m.primeSpectrumCoeffDef L K) := by
  obtain ⟨hxb, -⟩ := (hF.core_arithmetic_eq_lem_14966 L K g).1 m
  obtain ⟨T, hT⟩ := ArtinGaloisNs2892.polynomial_rings_eq_lem_6030 L K g w O (fun j => (m.coord j : K))
    m.isTranscendenceBasis hO hw
  have h_le_hyp_12414 : LinearRecurrenceNs4 L T := ((hF.core_arithmetic_eq_lem_16476 L K g (fun j => (m.coord j : K))).2.2 hxb).2.1 T hT.indep
  obtain ⟨h_eq_hyp_6376, h_step_hyp_51394, -⟩ := ((hF.core_arithmetic_eq_lem_16476 L K g T).2.2 h_le_hyp_12414).1 (m.primeSpectrumCoeffDef L K)
  obtain ⟨s, hs⟩ := (hF.core_arithmetic_eq_lem_21558 L a).1 w
  obtain ⟨v, hvp, hvf, h_step_hyp_49218⟩ := hF.core_arithmetic_eq_lem_5236 L K F a ψ polynomial_rings_eq_lem_148 g s w O T hs hT h_le_hyp_12414
  have sumDef_264 : m.primeSpectrumCoeffDef L K = sum_eq_lem_32 L (m.coeff : K) (fun j => (m.coord j : K)) := by
    simp [AbelianHeightsNs168.primeSpectrumCoeffDef, sum_eq_lem_32]
  have hrel := (hF.core_arithmetic_eq_lem_5192 L K ArtinGaloisStruct462 F a ψ g 2 ![(m.coeff : K), -h_eq_hyp_6376] ![fun j => (m.coord j : K), T] polynomial_rings_eq_lem_148.1).1 (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← sumDef_264, h_step_hyp_51394]
    simp [sum_eq_lem_32, neg_smul])
  rw [Fin.sum_univ_two] at hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hrel
  have h_step_hyp_51576 : sum_eq_lem_32 ArtinGaloisStruct462 (ψ m.coeff) (fun j => ψ (m.coord j)) = sum_eq_lem_32 ArtinGaloisStruct462 (ψ h_eq_hyp_6376) (ψ ∘ T) := by
    rw [← sub_eq_zero, ← hrel]
    simp [sum_eq_lem_32, neg_smul, sub_eq_add_neg]
  have hnorm : IsArtinGaloisExistsPred332 s v (sum_eq_lem_32 ArtinGaloisStruct462 (ψ m.coeff) (fun j => ψ (m.coord j))) (v (ψ h_eq_hyp_6376)) :=
    ⟨hvp, ψ ∘ T, ψ h_eq_hyp_6376, hvf, h_step_hyp_51576, rfl⟩
  have hle : ((v (ψ h_eq_hyp_6376) : ℝ≥0) : ℝ≥0∞) ≤ artinGaloisDef_1520 s (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    unfold artinGaloisDef_1520
    exact le_iSup_of_le v (le_iSup_of_le (v (ψ h_eq_hyp_6376)) (le_iSup_of_le hnorm le_rfl))
  have hmul : ((s.v n * v (ψ h_eq_hyp_6376) : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.coe_mul]
    exact (mul_le_mul' le_rfl hle).trans (hn s)
  have hv1 : v (ψ (algebraMap L K (n : L) * h_eq_hyp_6376)) ≤ 1 := by
    have h_ne_zero_hyp_980 : ψ (algebraMap L K (n : L)) = algebraMap ArtinGaloisStruct462 F (n : ArtinGaloisStruct462) := by simp
    rw [map_mul, h_ne_zero_hyp_980, map_mul, hvp.const]
    exact_mod_cast hmul
  have hmem : algebraMap L K (n : L) * h_eq_hyp_6376 ∈ O := (h_step_hyp_49218 _).2 hv1
  rw [h_step_hyp_51394, sum_eq_lem_32, smul_smul]
  refine ⟨1, ![algebraMap L K (n : L) * h_eq_hyp_6376], ![T], fun j => ⟨?_, fun i => ?_⟩, by simp⟩
  · fin_cases j
    simpa using hmem
  · fin_cases j
    simpa using hT.mem i

theorem abelian_heights_prop_lem_114 {L K S : Type} [Field L] [Field K] [Algebra L K] [CommRing S] [Algebra S K] {g : ℕ}
    {O : Subalgebra S K} {t : K}
    (ht : t ∈ O) {ω : ⋀[K]^g Ω[K⁄L]} (h : RegularOn L (O : Set K) ω) : RegularOn L (O : Set K) (t • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => t * a j, f, fun j => ⟨mul_mem ht (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

theorem abelian_heights_eq_lem_902 (hgen : IsCoeffMemPred2) : IsCoreArithmeticEqPred1804 := by
  intro hF h_le_hyp_11796 L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g m hcov
  have h_step_hyp_46490 := fun O hO hc => hgen hF L K F a ψ polynomial_rings_eq_lem_148 g m O hcov hO hc
  by_cases hs : Nonempty ArtinGaloisDefsNs6
  · obtain ⟨s⟩ := hs
    obtain ⟨n, hn, hnb⟩ := (h_le_hyp_11796 F s g (ψ m.coeff) (fun j => ψ (m.coord j))).2 hcov
    refine ⟨(n : L), fun O hO _ => ?_, by exact_mod_cast hn.ne'⟩
    rcases val_iff_of_prime_spectrum_lem_4 O hO.1 with hc | ⟨w, hw⟩
    · exact abelian_heights_prop_lem_114 (hc n) (h_step_hyp_46490 O hO hc)
    · exact abelian_heights_prop_of_prime_spectrum_coeff_lem hF a ψ polynomial_rings_eq_lem_148 m n hnb w O hO hw
  · refine ⟨1, fun O hO _ => ?_, one_ne_zero⟩
    rcases val_iff_of_prime_spectrum_lem_4 O hO.1 with hc | ⟨w, _⟩
    · rw [map_one, one_smul]
      exact h_step_hyp_46490 O hO hc
    · exact absurd ⟨((hF.core_arithmetic_eq_lem_21558 L a).1 w).choose⟩ hs

end CoreArithmeticNs2468

public theorem abelian_heights_eq_lem_190 : IsCoreArithmeticEqPred1804 :=
  CoreArithmeticNs2468.abelian_heights_eq_lem_902 CoreArithmeticNs2468.schemes_curves_eq_lem_1402

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
