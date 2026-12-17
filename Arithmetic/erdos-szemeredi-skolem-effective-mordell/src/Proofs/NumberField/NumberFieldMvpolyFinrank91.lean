module

public import Proofs.NumberField.NumberFieldMvpolyFinrank92

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open NumberField Module Real MvPolynomial aux_sym_4157 AuxNs3019.AuxNs1254

private def AuxNs6448 (N k d t : ℕ) (I : Ideal (MvPolynomial (Fin N) ℚ)) (n C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = d → ∀ e : Fin N → L, auxDef_10889 e →
    mvpolyAevalDef_105 I e → ∃ G : MvPolynomial (Fin k) L, G ≠ 0 ∧ G.totalDegree ≤ n ∧ ∀ x : Fin k → L,
      (∀ i a, x i ≠ e a) → eval x G ≠ 0 →
        ∑ i, finrankDef_6 (auxDef_5872 e (x i)) ≤ finrankIdealLogDef e x +
          1 / ((t : ℝ) + 1) * finrankDef_6 (aux_sym_7399 e x) + (log |(discr L : ℝ)| / d + C)

private lemma AuxNs6448.mono {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)} {n C n' C' : ℕ}
    (h : AuxNs6448 N k d t I n C) (hn : n ≤ n') (hC : C ≤ C') : AuxNs6448 N k d t I n' C' := by
  intro L _ _ hd e he hz
  obtain ⟨G, h_step_41509, h_step_49339, hG⟩ := h L hd e he hz
  refine ⟨G, h_step_41509, h_step_49339.trans hn, fun x hx h_step_48548 => (hG x hx h_step_48548).trans ?_⟩
  gcongr

private lemma of_number_field_mvpoly_lem_25 {N k d t : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    (h : ∀ (L : Type) [Field L] [NumberField L] (e : Fin N → L), auxDef_10889 e → ¬ mvpolyAevalDef_105 I e) :
    AuxNs6448 N k d t I 0 0 :=
  fun L _ _ _ e he hz => (h L e he hz).elim

private lemma ideal_of_mvpoly_aeval_lem_2 {N : ℕ} {L : Type} [Field L] [CharZero L]
    {I : Ideal (MvPolynomial (Fin N) ℚ)} {f : MvPolynomial (Fin N) ℚ} {e : Fin N → L}
    (hI : mvpolyAevalDef_105 I e) (hf : aeval e f = 0) : mvpolyAevalDef_105 (I ⊔ Ideal.span {f}) e := by
  have hle : I ⊔ Ideal.span {f} ≤ RingHom.ker (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L) :=
    sup_le (fun p hp => RingHom.mem_ker.2 (hI p hp))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hf))
  exact fun p hp => RingHom.mem_ker.1 (hle hp)

private lemma ideal_lt_of_mvpoly_lem {N : ℕ} {I : Ideal (MvPolynomial (Fin N) ℚ)}
    {f : MvPolynomial (Fin N) ℚ} (hf : f ∉ I) : I < I ⊔ Ideal.span {f} :=
  lt_of_le_of_ne le_sup_left fun h =>
    hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))

private lemma exists_of_mvpoly_ideal_lem_2 (hPL : numberFieldMvpolyFinrankDef_82 auxDef_11253) {N k d t : ℕ}
    {I : Ideal (MvPolynomial (Fin N) ℚ)} (hI : mvpolyIdealDef_20 I)
    (ih : ∀ J, I < J → ∃ n C : ℕ, AuxNs6448 N k d t J n C) :
    ∃ n C : ℕ, AuxNs6448 N k d t I n C := by
  obtain ⟨G, C₀, ⟨μ, hμ⟩, hG⟩ := hPL N k d I hI (1 / ((t : ℝ) + 1)) (by positivity)
  obtain ⟨n, C, aux_sym_5952⟩ := ih _ (ideal_lt_of_mvpoly_lem hμ)
  refine ⟨max n G.totalDegree, max C ⌈C₀⌉₊, fun L _ _ hd e he hz => ?_⟩
  by_cases hc : aeval e (G.coeff μ) = 0
  · exact (aux_sym_5952.mono (le_max_left _ _) (le_max_left _ _)) L hd e he (ideal_of_mvpoly_aeval_lem_2 hz hc)
  set φ := (aeval e : MvPolynomial (Fin N) ℚ →ₐ[ℚ] L).toRingHom
  refine ⟨map φ G, fun h => hc ?_, (Finset.sup_mono (support_map_subset _ _)).trans
    (le_max_right _ _), fun x hx h_step_48548 => ?_⟩
  · simpa [coeff_map, φ] using congrArg (fun p => p.coeff μ) h
  have hle := hG L hd e x hz he hx (by rwa [aux_sym_636, ← eval_map])
  have hC : C₀ ≤ (max C ⌈C₀⌉₊ : ℕ) :=
    (Nat.le_ceil C₀).trans (by exact_mod_cast le_max_right C ⌈C₀⌉₊)
  simp only [auxDef_11253] at hle
  linarith

private lemma exists_of_mvpoly_ideal_lem (hPL : numberFieldMvpolyFinrankDef_82 auxDef_11253) (N k d t : ℕ)
    (I : Ideal (MvPolynomial (Fin N) ℚ)) : ∃ n C : ℕ, AuxNs6448 N k d t I n C := by
  induction I using WellFoundedGT.induction with
  | _ I ih =>
  by_cases hI : mvpolyIdealDef_20 I
  · exact exists_of_mvpoly_ideal_lem_2 hPL hI ih
  by_cases hfg : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I
  · obtain ⟨f, g, hfg, hf, hg⟩ := hfg
    obtain ⟨n, C, hF⟩ := ih _ (ideal_lt_of_mvpoly_lem hf)
    obtain ⟨n', C', hG⟩ := ih _ (ideal_lt_of_mvpoly_lem hg)
    refine ⟨max n n', max C C', fun L _ _ hd e he hz => ?_⟩
    have h0 : aeval e f * aeval e g = 0 := by simpa using hz _ hfg
    rcases mul_eq_zero.1 h0 with h | h
    · exact hF.mono (le_max_left _ _) (le_max_left _ _) L hd e he (ideal_of_mvpoly_aeval_lem_2 hz h)
    · exact hG.mono (le_max_right _ _) (le_max_right _ _) L hd e he (ideal_of_mvpoly_aeval_lem_2 hz h)
  refine ⟨0, 0, of_number_field_mvpoly_lem_25 fun L _ _ e he hz => hI ⟨?_, fun a ha => ?_,
    fun a b hab h => ?_⟩⟩
  · refine Ideal.isPrime_iff.2 ⟨fun htop => ?_, fun {f g} h => ?_⟩
    · simpa using hz 1 (htop ▸ Submodule.mem_top)
    · by_contra! aux_sym_8036
      exact hfg ⟨f, g, h, aux_sym_8036⟩
  · exact he.2 a (by simpa using hz _ ha)
  · exact he.1.ne hab (sub_eq_zero.1 (by simpa using hz _ h))

theorem aux_lem_29643 : auxDef_6081 := by
  intro hPL N k d t
  obtain ⟨n, C, h⟩ := exists_of_mvpoly_ideal_lem hPL N k d t ⊥
  exact ⟨n, C, fun L _ _ hd e he => h L hd e he fun p hp => by simp [Ideal.mem_bot.1 hp]⟩

end AuxNs3019.AuxNs4487
