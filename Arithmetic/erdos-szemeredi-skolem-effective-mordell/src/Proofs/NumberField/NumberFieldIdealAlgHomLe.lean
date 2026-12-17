module
public import Proofs.Galois.GaloisNumberFieldTrace

public section

namespace aux_sym_5167.aux_sym_6953

open NumberField

private lemma ideal_le_lem_24 {A : Type*} [CommRing A] [IsDedekindDomain A]
    {w : Ideal A} {j : ℕ} {a : A} (ha : a ∈ w ^ j) (ha' : a ∉ w ^ (j + 1)) :
    ∃ J : Ideal A, ¬ J ≤ w ∧ Ideal.span {a} = w ^ j * J := by
  have hdvd : w ^ j ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J, aux_sym_5952⟩ := hdvd
  refine ⟨J, fun h_step_34225 => ha' ?_, aux_sym_5952⟩
  have hle : Ideal.span {a} ≤ w ^ (j + 1) := by
    rw [aux_sym_5952, pow_succ]
    exact Ideal.mul_mono_right h_step_34225
  exact (Ideal.span_singleton_le_iff_mem _).mp hle

theorem aux_lem_27241 : numberFieldIdealAlgHomDef_6 := by
  intro F L _ _ _ _ _ P _ hP j m hm hm'
  set w := P.under (𝓞 F)
  have hw0 : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have hw1 : w ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, ha'⟩ :=
    SetLike.exists_of_lt (Ideal.pow_right_strictAnti w hw0 hw1 (Nat.lt_succ_self j))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha' (Ideal.zero_mem _)
  obtain ⟨J, h_step_34225, aux_sym_5952⟩ := ideal_le_lem_24 ha ha'
  obtain ⟨I₀, hI₀⟩ := hm
  have h_step_51696 : ¬ I₀ ≤ P := by
    intro h
    apply hm'
    rw [hI₀, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hJP : ¬ J.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := by
    intro h
    exact h_step_34225 (Ideal.map_le_iff_le_comap.mp h)
  refine ⟨a, ha0, ha, I₀ * J.map (algebraMap (𝓞 F) (𝓞 L)), ?_, ?_⟩
  · intro h
    rcases (Ideal.IsPrime.mul_le inferInstance).mp h with h | h
    · exact h_step_51696 h
    · exact hJP h
  · have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) aux_sym_5952
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI₀, mul_assoc] at this
    exact this

end aux_sym_5167.aux_sym_6953
