import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module IsDedekindDomain aux_sym_5167.aux_sym_10058

namespace AuxNs5035

theorem iff_of_number_field_place_lem_4 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K} (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have aux_sym_6589 : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp aux_sym_6589, WithZero.exp_zero, ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]

theorem aux_sym_95 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : numberFieldPlaceAlgHomDef_3 k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have aux_sym_5293 : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (iff_of_number_field_place_lem_4 w aux_sym_5293).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (iff_of_number_field_place_lem_4 P ((map_ne_zero _).2 aux_sym_5293)).1 hlt
  rw [hPe] at h
  exact h

theorem aux_sym_4864 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal

theorem aux_lem_20938 (hR : AuxNs2122) {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : numberFieldPlaceAlgHomDef_3 k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have aux_sym_5417 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * numberFieldFinrankLogDef_102 F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have h_step_12338 : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (aux_sym_4864 P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ h_step_12338
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * numberFieldFinrankLogDef_102 F) / Real.log 2)
  rw [div_le_iff₀ aux_sym_5417] at hc
  push_cast at hle
  nlinarith

end AuxNs5035

open AuxNs5035 in
theorem aux_lem_28858 : AuxNs5035 := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union (aux_lem_20938 hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, numberFieldPlaceIdealDef_7] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with aux_sym_1538 hc
  · right
    have aux_sym_8036 : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have h_step_9762 := aux_sym_95 he P
    have : e P ≠ 1 := fun h => aux_sym_8036 (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact aux_sym_1538

end aux_sym_5167.AuxNs108
