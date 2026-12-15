module
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132
public import Proofs.AbelianHeights.MatrixLinearNs1212IdealMem256

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem abelian_heights_eq_lem_1278 {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = placeOrder w x := by
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 L)⁰ x
  have hd : (d : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero d.2
  have hn : n ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have h : spanSingleton (𝓞 L)⁰ (IsLocalization.mk' L n d) =
      spanSingleton (𝓞 L)⁰ ((algebraMap (𝓞 L) L d)⁻¹) * ((Ideal.span {n} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, IsFractionRing.mk'_eq_div, div_eq_mul_inv,
      mul_comm]
  rw [count_well_defined L w (spanSingleton_ne_zero_iff.2 hx) h]
  unfold placeOrder
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem abelian_heights_le_of_ideal_lem_2 {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ placeOrder w x := by
  rw [← abelian_heights_eq_lem_1278 w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem matrix_linear_prop_lem_244 {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOn L O ω₁) (h₂ : RegularOn L O ω₂) :
    RegularOn L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem abelian_heights_prop_lem_114 {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : RegularOn L O ω) :
    RegularOn L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem ideal_eq_lem_84 : PrimeSpectrumIdealValStruct8 := by
  intro L K _ _ _ _ g ω I hI0 h_step_hyp_19400 w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_prod_ne_zero_hyp_6 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_lt_hyp_1466 : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero h_prod_ne_zero_hyp_6)
  have h_step_hyp_58046 : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero h_prod_ne_zero_hyp_6), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono h_prod_ne_zero_hyp_6 one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have coeff_ne_zero_of_val_lem : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [h_step_hyp_58046] at this
    omega
  obtain ⟨c', h_step_hyp_41810, h_step_hyp_55382⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ coeff_ne_zero_of_val_lem.symm)
  apply h_step_hyp_55382
  have hmem : c' ∈ (I : Set L) := by
    rw [h_step_hyp_19400]
    intro O polynomial_rings_eq_of_mvpoly_poly_lem_560 hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on h_step_hyp_41810 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ smoothMultipliers L (𝓞 L) ω := by
          rw [← h_step_hyp_19400]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact abelian_heights_prop_lem_114 (hO y hy) (hxI O polynomial_rings_eq_of_mvpoly_poly_lem_560 hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact matrix_linear_prop_lem_244 ha hb
    · push_neg at hO
      obtain ⟨y, hy, h_mem_hyp_2612⟩ := hO
      have h_step_hyp_28640 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := MatrixLinearNs1212.ideal_mem_lem_256 L w ((abelianHeightsDef_132 O polynomial_rings_eq_of_mvpoly_poly_lem_560.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => h_mem_hyp_2612 ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff h_prod_ne_zero_hyp_6).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨h_mem_hyp_3274, h_step_hyp_4444, hreg, hlt⟩ := hcon O polynomial_rings_eq_of_mvpoly_poly_lem_560 h_step_hyp_28640
      have h_poly_hyp_90 : c' ≠ 0 := fun h => h_step_hyp_55382 (h ▸ zero_mem _)
      have hle := abelian_heights_le_of_ideal_lem_2 w h_step_hyp_41810 h_poly_hyp_90
      have hq : algebraMap L K (c' / h_mem_hyp_3274) ∈ O := (h_step_hyp_28640 _).2 ((val_iff_lem_10 w (div_ne_zero h_poly_hyp_90 h_step_hyp_4444)).2
        (by rw [div_eq_mul_inv, abelian_heights_eq_lem_956 _ h_poly_hyp_90 (inv_ne_zero h_step_hyp_4444), abelian_heights_eq_lem_2658]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / h_mem_hyp_3274) • (algebraMap L K h_mem_hyp_3274 • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ h_step_hyp_4444]
      rw [heq]
      exact abelian_heights_prop_lem_114 hq hreg
  exact hmem

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
