module
public import Proofs.NumberField.NumberFieldValuationKaehler
public import Proofs.NumberField.NumberFieldValuationIdeal2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
open NumberField IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

section Count
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem aux_eq_lem_6574 {x : L} (hx : x ≠ 0) :
    count L w (spanSingleton (𝓞 L)⁰ x) = aux_sym_3788 w x := by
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
  unfold aux_sym_3788
  rw [HeightOneSpectrum.valuation_of_mk', w.intValuation_if_neg hn, w.intValuation_if_neg hd,
    WithZero.log_div WithZero.exp_ne_zero WithZero.exp_ne_zero, WithZero.log_exp, WithZero.log_exp]
  ring

theorem aux_le_lem_2571 {I : FractionalIdeal (𝓞 L)⁰ L} {x : L} (hx : x ∈ I) (hx0 : x ≠ 0) :
    count L w I ≤ aux_sym_3788 w x := by
  rw [← aux_eq_lem_6574 w hx0]
  exact count_mono L w (spanSingleton_ne_zero_iff.2 hx0) (spanSingleton_le_iff_mem.2 hx)

end Count

section Regular
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ} {O : Subalgebra (𝓞 L) K}

theorem aux_lem_3403 {ω₁ ω₂ : ⋀[K]^g Ω[K⁄L]} (h₁ : RegularOnInternal L O ω₁) (h₂ : RegularOnInternal L O ω₂) :
    RegularOnInternal L O (ω₁ + ω₂) := by
  obtain ⟨n₁, a₁, f₁, hm₁, rfl⟩ := h₁
  obtain ⟨n₂, a₂, f₂, hm₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append f₁ f₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa using hm₁ i
    · simpa using hm₂ i
  · rw [Fin.sum_univ_add]
    simp

theorem aux_lem_4640 {x : K} {ω : ⋀[K]^g Ω[K⁄L]} (hx : x ∈ O) (h : RegularOnInternal L O ω) :
    RegularOnInternal L O (x • ω) := by
  obtain ⟨n, a, f, hm, rfl⟩ := h
  refine ⟨n, fun j => x * a j, f, fun j => ⟨mul_mem hx (hm j).1, (hm j).2⟩, ?_⟩
  rw [Finset.smul_sum]
  simp only [smul_smul]

end Regular

theorem aux_lem_5044 : numberFieldAlgHomSubalgebraDef_6 := by
  intro L K _ _ _ _ g ω I hI0 h_step_17165 w
  classical
  by_contra hcon
  push_neg at hcon
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have h_step_30850 : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have h_step_35628 : I * W⁻¹ ≠ 0 := mul_ne_zero hI0 (inv_ne_zero h_step_30850)
  have h_step_51353 : count L w (I * W⁻¹) = count L w I - 1 := by
    rw [count_mul L w hI0 (inv_ne_zero h_step_30850), count_inv, count_self]
    ring
  have hIJ : I ≤ I * W⁻¹ := by
    have h1 : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ W⁻¹ := by
      simpa using inv_anti_mono h_step_30850 one_ne_zero coeIdeal_le_one
    calc I = I * 1 := (mul_one I).symm
      _ ≤ I * W⁻¹ := mul_right_mono h1
  have aux_sym_8036 : I * W⁻¹ ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [h_step_51353] at this
    omega
  obtain ⟨c', h_step_36893, h_step_49039⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIJ aux_sym_8036.symm)
  apply h_step_49039
  have hmem : c' ∈ (I : Set L) := by
    rw [h_step_17165]
    intro O aux_sym_4595 hint
    by_cases hO : ∀ y ∈ W⁻¹, algebraMap L K y ∈ O
    · refine FractionalIdeal.mul_induction_on h_step_36893 ?_ ?_
      · intro x hx y hy
        have hxI : x ∈ smoothMultipliers_2 L (𝓞 L) ω := by
          rw [← h_step_17165]
          exact hx
        rw [map_mul, mul_comm, mul_smul]
        exact aux_lem_4640 (hO y hy) (hxI O aux_sym_4595 hint)
      · intro a b ha hb
        rw [map_add, add_smul]
        exact aux_lem_3403 ha hb
    · push_neg at hO
      obtain ⟨y, hy, h_step_33697⟩ := hO
      have h_step_25307 : ∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1 := by
        have key := AuxNs3081.aux_lem_32455 L w ((aux_sym_1532 O aux_sym_4595.1).comap (algebraMap L K))
          (fun r => hint r) (fun r hr x hx hrx => h_step_33697 ?_)
        · exact fun c => key c
        · have hyr := (mem_inv_iff h_step_30850).1 hy (r : L) ((mem_coeIdeal _).2 ⟨r, hr, rfl⟩)
          obtain ⟨s, hs⟩ := (mem_one_iff _).1 hyr
          have : y = (y * r) * x := by rw [mul_assoc, hrx, mul_one]
          rw [this, map_mul, ← hs]
          exact mul_mem (hint s) hx
      obtain ⟨h_step_42461, h_step_3900, hreg, hlt⟩ := hcon O aux_sym_4595 h_step_25307
      have h_step_51377 : c' ≠ 0 := fun h => h_step_49039 (h ▸ zero_mem _)
      have hle := aux_le_lem_2571 w h_step_36893 h_step_51377
      have hq : algebraMap L K (c' / h_step_42461) ∈ O := (h_step_25307 _).2 ((aux_iff_lem_41 w (div_ne_zero h_step_51377 h_step_3900)).2
        (by rw [div_eq_mul_inv, aux_eq_lem_4844 _ h_step_51377 (inv_ne_zero h_step_3900), aux_eq_lem_13783]; omega))
      have heq : algebraMap L K c' • ω = algebraMap L K (c' / h_step_42461) • (algebraMap L K h_step_42461 • ω) := by
        rw [smul_smul, ← map_mul, div_mul_cancel₀ _ h_step_3900]
      rw [heq]
      exact aux_lem_4640 hq hreg
  exact hmem

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
