import Mathlib
import Proofs.ArtinGalois.ArtinGaloisAbsNsAbsArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1862ArtinGaloisEq
import Proofs.AbelianHeights.ArtinGaloisNs1436AbAbelianHeightsNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.MatrixLinearNs460

open NumberField IsDedekindDomain

theorem artin_galois_iff_lem_354 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem artin_galois_iff_lem_590 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem prime_spectrum_ideal_iff_lem_2 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem ideal_mem_of_prime_spectrum_lem_8 {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 x ^ c) (p : ℕ)
    (h_eq_hyp_6708 : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ polynomial_rings_lt_lem_158.asIdeal := by
  obtain ⟨_, _, _, val_fld_1586, _, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 L w
  obtain ⟨_, _, _, val_fld_2596, _, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 E polynomial_rings_lt_lem_158
  have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w ((p : ℤ) : L) < 1 := ((val_fld_1586 (p : ℤ)).2).mp (by simpa using h_eq_hyp_6708)
  have h2 : Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (artin_galois_iff_lem_590 (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((val_fld_2596 (p : ℤ)).2).mpr h2

theorem prime_spectrum_ideal_norm_exists_of_galois_lem_2 : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (artinGaloisDef_174 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι τ)),
          (p : 𝓞 (ArtinGaloisFramesNs ι τ)) ∈ w.asIdeal ∧ TensorLiouvilleNs68 w (ArtinGaloisFramesNs.left ι τ lam) (ArtinGaloisFramesNs.right ι τ lam) ∧
          ∀ a : F, Core.primeSpectrumPrimeSpectrumDef_4 w (ArtinGaloisFramesNs.left ι τ a) ≤ 1 →
            Core.primeSpectrumPrimeSpectrumDef_4 w (ArtinGaloisFramesNs.right ι τ a - ArtinGaloisFramesNs.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases AbelianHeightsNs446.F.artin_galois_eq_lem_2232 F lam L ι p hp hp2 hdvd with ⟨v, h_step_hyp_45388, core_arithmetic_eq_lem_15176⟩ | ⟨s, hs, w, h_eq_hyp_6708, hcong, core_arithmetic_prop_lem_2620⟩
  · left
    obtain ⟨polynomial_rings_lt_lem_158, c, hc, hwc⟩ := AbelianHeightsNs446.G.artin_galois_eq_lem_9186 F L ι v
    obtain ⟨val_fld_1424, _, _, _, h_le_hyp_7922, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 F polynomial_rings_lt_lem_158
    have hp0 := ideal_mem_of_prime_spectrum_lem_8 ι v polynomial_rings_lt_lem_158 c hc hwc p h_step_hyp_45388
    refine ⟨polynomial_rings_lt_lem_158, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 lam = 1 := (val_fld_1424 lam).2 hno.1
      have e2 : Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 (1 - lam) = 1 := (val_fld_1424 _).2 hno.2
      rcases core_arithmetic_eq_lem_15176 with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (h_le_hyp_7922 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨polynomial_rings_lt_lem_158, c, hc, hwc⟩ := AbelianHeightsNs446.G.artin_galois_eq_lem_9186 (ArtinGaloisFramesNs ι τ) L (algebraMap (ArtinGaloisFramesNs ι τ) L) w
    have hl : ∀ a : F, algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : ArtinGaloisFramesNs ι τ, 0 ≤ Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.right ι τ a - ArtinGaloisFramesNs.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨polynomial_rings_lt_lem_158, ideal_mem_of_prime_spectrum_lem_8 _ w polynomial_rings_lt_lem_158 c hc hwc p h_eq_hyp_6708, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (ArtinGaloisFramesNs ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (artin_galois_iff_lem_354 (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (artin_galois_iff_lem_354 (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (ArtinGaloisFramesNs ι τ) L), ← map_sub, hwc] at h
      exact (artin_galois_iff_lem_354 (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (artin_galois_iff_lem_590 (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (prime_spectrum_ideal_iff_lem_2 (hnn _) hc).2 ha
      have h2 := core_arithmetic_prop_lem_2620 (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (artin_galois_iff_lem_590 (hnn _) hc).1 h2

end AbelianHeightsNs446.F.MatrixLinearNs460
