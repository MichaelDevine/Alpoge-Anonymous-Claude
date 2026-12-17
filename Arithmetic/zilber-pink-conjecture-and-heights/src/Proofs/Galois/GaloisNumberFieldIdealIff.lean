import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq3
import Proofs.NumberField.NumberFieldValuationFinrankEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace20

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.F.AuxNs1267

open NumberField IsDedekindDomain

theorem aux_iff_lem_907 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c = 1 ↔ t = 1 :=
  pow_eq_one_iff_of_nonneg ht hc.ne'

theorem aux_iff_lem_1505 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c < 1 ↔ t < 1 :=
  pow_lt_one_iff_of_nonneg ht hc.ne'

theorem aux_iff_lem_1258 {t : ℝ} (ht : 0 ≤ t) {c : ℕ} (hc : 0 < c) : t ^ c ≤ 1 ↔ t ≤ 1 :=
  pow_le_one_iff_of_nonneg ht hc.ne'

theorem mem_of_number_field_ring_hom_lem_2 {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (φ : E →+* L) (w : HeightOneSpectrum (𝓞 L)) (aux_sym_6643 : HeightOneSpectrum (𝓞 E)) (c : ℕ)
    (hc : 0 < c) (hwc : ∀ x : E, Core.numberFieldDef_19 w (φ x) = Core.numberFieldDef_19 aux_sym_6643 x ^ c) (p : ℕ)
    (h_step_38512 : (p : 𝓞 L) ∈ w.asIdeal) : (p : 𝓞 E) ∈ aux_sym_6643.asIdeal := by
  obtain ⟨_, _, _, aux_sym_2854, _, _⟩ := aux_sym_8266.G.aux_lem_30495 L w
  obtain ⟨_, _, _, aux_sym_4384, _, _⟩ := aux_sym_8266.G.aux_lem_30495 E aux_sym_6643
  have h1 : Core.numberFieldDef_19 w ((p : ℤ) : L) < 1 := ((aux_sym_2854 (p : ℤ)).2).mp (by simpa using h_step_38512)
  have h2 : Core.numberFieldDef_19 aux_sym_6643 ((p : ℤ) : E) < 1 := by
    have h3 := hwc ((p : ℤ) : E)
    rw [map_intCast] at h3
    rw [h3] at h1
    exact (aux_iff_lem_1505 (AbsoluteValue.nonneg _ _) hc).1 h1
  simpa using ((aux_sym_4384 (p : ℤ)).2).mpr h2

theorem aux_lem_21054 : ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L]
    [NumberField L] [IsGalois ℚ L] (ι : F →+* L),
    ∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (auxDef_1251 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (AuxStruct24 ι τ)),
          (p : 𝓞 (AuxStruct24 ι τ)) ∈ w.asIdeal ∧ AuxNs1940 w (AuxStruct24.left ι τ lam) (AuxStruct24.right ι τ lam) ∧
          ∀ a : F, Core.numberFieldDef_19 w (AuxStruct24.left ι τ a) ≤ 1 →
            Core.numberFieldDef_19 w (AuxStruct24.right ι τ a - AuxStruct24.left ι τ a) < 1) := by
  intro F _ _ lam L _ _ _ ι p hp hp2 hdvd
  rcases aux_sym_8266.F.aux_sym_2566 F lam L ι p hp hp2 hdvd with ⟨v, h_step_40064, aux_sym_6589⟩ | ⟨s, hs, w, h_step_38512, hcong, aux_sym_7472⟩
  · left
    obtain ⟨aux_sym_6643, c, hc, hwc⟩ := aux_sym_8266.G.aux_lem_29042 F L ι v
    obtain ⟨aux_sym_2568, _, _, _, h_step_28357, _⟩ := aux_sym_8266.G.aux_lem_30495 F aux_sym_6643
    have hp0 := mem_of_number_field_ring_hom_lem_2 ι v aux_sym_6643 c hc hwc p h_step_40064
    refine ⟨aux_sym_6643, hp0, ?_, ?_⟩
    · by_contra hno
      simp only [not_or, not_not] at hno
      have e1 : Core.numberFieldDef_19 aux_sym_6643 lam = 1 := (aux_sym_2568 lam).2 hno.1
      have e2 : Core.numberFieldDef_19 aux_sym_6643 (1 - lam) = 1 := (aux_sym_2568 _).2 hno.2
      rcases aux_sym_6589 with h | h
      · exact h (by rw [hwc, e1, one_pow])
      · exact h (by rw [← map_one ι, ← map_sub, hwc, e2, one_pow])
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (h_step_28357 p hp hp0).1
  · right
    set τ : F →+* L := (s : L →+* L).comp ι with hτ
    refine ⟨τ, hs, ?_⟩
    obtain ⟨aux_sym_6643, c, hc, hwc⟩ := aux_sym_8266.G.aux_lem_29042 (AuxStruct24 ι τ) L (algebraMap (AuxStruct24 ι τ) L) w
    have hl : ∀ a : F, algebraMap (AuxStruct24 ι τ) L (AuxStruct24.left ι τ a) = ι a := fun _ => rfl
    have hr : ∀ a : F, algebraMap (AuxStruct24 ι τ) L (AuxStruct24.right ι τ a) = s (ι a) := fun _ => rfl
    have hnn : ∀ y : AuxStruct24 ι τ, 0 ≤ Core.numberFieldDef_19 aux_sym_6643 y := fun _ => AbsoluteValue.nonneg _ _
    have hdiff : ∀ a : F, algebraMap (AuxStruct24 ι τ) L (AuxStruct24.right ι τ a - AuxStruct24.left ι τ a) = s (ι a) - ι a :=
      fun a => by rw [map_sub, hl, hr]
    refine ⟨aux_sym_6643, mem_of_number_field_ring_hom_lem_2 _ w aux_sym_6643 c hc hwc p h_step_38512, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have h := hcong.1
      rw [show (2 : L) = algebraMap (AuxStruct24 ι τ) L 2 from (map_ofNat _ 2).symm, hwc] at h
      exact (aux_iff_lem_907 (hnn _) hc).1 h
    · have h := hcong.2.1
      rw [← hl, hwc] at h
      exact (aux_iff_lem_907 (hnn _) hc).1 h
    · have h := hcong.2.2.1
      rw [← hl, ← map_one (algebraMap (AuxStruct24 ι τ) L), ← map_sub, hwc] at h
      exact (aux_iff_lem_907 (hnn _) hc).1 h
    · have h := hcong.2.2.2
      rw [← hdiff, hwc] at h
      exact (aux_iff_lem_1505 (hnn _) hc).1 h
    · intro a ha
      have h1 : Core.numberFieldDef_19 w (ι a) ≤ 1 := by
        rw [← hl, hwc]
        exact (aux_iff_lem_1258 (hnn _) hc).2 ha
      have h2 := aux_sym_7472 (ι a) h1
      rw [← hdiff, hwc] at h2
      exact (aux_iff_lem_1505 (hnn _) hc).1 h2

end aux_sym_8266.F.AuxNs1267
