import Proofs.NumberField.NumberFieldSubmoduleIdealLe
import Proofs.NumberField.NumberFieldPlaceFinrankLe12
import Proofs.NumberField.NumberFieldFinrankExpLt
import Proofs.NumberField.NumberFieldFinrankNormEq3
import Proofs.NumberField.NumberFieldFinrankRingHomLt

noncomputable section
namespace aux_sym_5167.Flat
namespace AuxNs1980
open NumberField IsDedekindDomain Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29 (numberFieldLogDef_15)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem place_finrank_ne_zero_lem_3 (hB : numberFieldPlaceProdDef_3) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      aux_sym_2211 u ≤ numberFieldLogDef_15 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExpDef F := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1
  have h_step_15713 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_step_15713
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_step_15713
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_step_26333
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have aux_sym_799 : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_step_23704, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, h_step_31596, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_step_23704
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have aux_sym_10764 : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * finrankExpDef F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * finrankExpDef F * t := by nlinarith
  have h_step_17757 : Real.log (3 * finrankExpDef F * t) = numberFieldLogDef_15 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_step_26333, Real.log_rpow hN, aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15]
    ring
  have hh : house (u : F) ≤ 3 * finrankExpDef F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := aux_sym_10764 (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have aux_sym_2720 : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_step_31596
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 aux_sym_2720
  have aux_sym_1520 : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact aux_sym_1520 (by rw [hm, Ideal.mul_bot])
  have h_step_10881 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, h_step_17757 ▸ aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs2699.log_le_of_place_lem_23 u hB1 aux_sym_10764, h_step_10881, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs2699.finrank_ideal_le_of_place_lem u aux_sym_10764
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * finrankExpDef F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * finrankExpDef F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 h_step_10881) hm'
    _ = finrank ℚ F * numberFieldLogDef_15 F := by rw [Real.log_pow, aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15]

theorem ideal_log_eq_lem_9 (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * aux_sym_4393 x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs1995.finrank_norm_eq_lem x hx

theorem ideal_lt_lem_9 (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem ideal_log_lem_2 (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * aux_sym_4393 Δ + (finrank ℚ F * aux_sym_4393 Θ + ∑ w ∈ S, (e w : ℝ) * aux_sym_127 w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have h_step_5230 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (ideal_lt_lem_9 Δ hΔ).ne' (mul_pos (ideal_lt_lem_9 Θ hΘ) h_step_5230).ne',
    Real.log_mul (ideal_lt_lem_9 Θ hΘ).ne' h_step_5230.ne', ideal_log_eq_lem_9 Δ hΔ, ideal_log_eq_lem_9 Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem aux_lem_6227 {n k : ℕ} {ι κ Φ Ψ : Type} (c : aux_sym_280 F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - aux_sym_61 v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end AuxNs1980

open NumberField IsDedekindDomain Module MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29 (numberFieldLogDef_15)

open AuxNs1980 in
theorem aux_lem_24395 : AuxNs1980 := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ aux_sym_2075
  classical
  have hC := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ finrankExpDef F := hC.2.1
  have aux_sym_446 : 0 ≤ numberFieldLogDef_15 F := by
    unfold aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15; exact Real.log_nonneg (by linarith)
  have h_step_25028 : 0 ≤ aux_sym_2211 Δ := Real.log_nonneg (le_max_left _ _)
  have h_step_2038 : numberFieldLogDef_15 F + aux_sym_2211 Δ ≤ c.θ / 4 := by
    unfold aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15; linarith
  have h_step_54337 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := aux_lem_6227 c
  have h_step_2981 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v aux_sym_6589 => ideal_prod_ne_of_finset_lem S' e aux_sym_6589 (hΛ _)
  choose! ε aux_sym_3785 hε2 h_step_11661 using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := sum_prod_mem_of_finset_lem_2 S' e ε aux_sym_3785 hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have h_step_49701 : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact h_step_49701 Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact h_step_49701 Θ hΘ
  obtain ⟨U, m, h_step_23455, h_step_14736, h_step_47873, h_step_52389, hm0, _⟩ := place_finrank_ne_zero_lem_3 hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact h_step_49701 Δ hΔ
  obtain ⟨M, m₂, aux_sym_7333, h_step_24035, _, h_step_44541, _, _⟩ := place_finrank_ne_zero_lem_3 hB _ hI₂
  have h_step_19325 : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_step_24035 ▸ Ideal.mul_le_left)
  have h_step_34530 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_step_14736 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have h_step_34806 : Δ ∣ U := Ideal.mem_span_singleton.1 h_step_34530
  have h_step_43959 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) h_step_19325)
  have h_step_48870 := ideal_log_lem_2 S' e hΔ hΘ
  have h_step_16816 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_3630 F Δ Δ hΔ hΔ
  have h_step_38029 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_3630 F Θ Θ hΘ hΘ
  have h_step_6681 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * aux_sym_4393 U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← ideal_log_eq_lem_9 U h_step_23455, h_step_14736, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have h_step_10112 : ∑ w ∈ S', (e w : ℝ) * aux_sym_127 w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * aux_sym_127 w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * aux_sym_127 w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (h_step_42243 w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_step_2981 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h_step_42243 w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have h_step_8704 : aux_sym_4393 Δ ≤ aux_sym_2211 Δ := h_step_16816.2.1
  refine ⟨U, M, h_step_23455, aux_sym_7333, h_step_34806, h_step_43959, ?_, h_step_47873, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * aux_sym_2211 Δ) + finrank ℚ F * numberFieldLogDef_15 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (ideal_lt_lem_9 Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, ideal_log_eq_lem_9 Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * numberFieldLogDef_15 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * aux_sym_2211 Δ + numberFieldLogDef_15 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ aux_sym_2211 Δ + aux_sym_4393 Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, h_step_48870]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - aux_sym_61 v (aeval c.z (c.Λ (c.fin v)))) * aux_sym_127 v ≤
        ∑ w ∈ S', (e w : ℝ) * aux_sym_127 w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (h_step_42243 v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [h_step_16816.1]
  ·
    have h_step_5837 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans aux_sym_2075
    choose θ' h_step_23956 using h_step_5837
    have h_step_2030 : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, h_step_14736]; ring
    have h_step_43743 : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, h_step_2030]; exact Ideal.mul_mem_mul h_step_19325 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact h_step_43743 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have h_step_28211 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v aux_sym_6589 ψ hψ
      have h_step_36671 : v ∈ c.S := h_step_2981 aux_sym_6589
      have aux_sym_398 : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ aux_sym_6589
        exact (Finset.mem_filter.1 hv').2
      have aux_sym_10764 : aux_sym_61 v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have h_step_35181 : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (aux_sym_61 v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [aux_sym_10764]; exact c.finite v h_step_36671 ψ hψ
      obtain ⟨π, hπ, h_step_34945⟩ := Ideal.mem_span_singleton_mul.1 (h_step_11661 v aux_sym_6589 _ h_step_35181)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [h_step_23956 (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * h_step_34945
      rw [this]
      exact h_step_43743 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
            rw [(Finset.mem_filter.1 aux_sym_6589).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_step_23956 (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have h_step_4796 : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((h_step_43959.mul_right _).mul_right _).mul_right _
    have h_step_29442 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v aux_sym_6589 => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 aux_sym_6589
      exact h_step_28211 v hv1 ψ hψ
    have h_step_22143 : Δ * U ≠ 0 := mul_ne_zero hΔ h_step_23455
    choose cf hcf using fun f => hR F (B f) (Δ * U) h_step_22143
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (h_step_4796 f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ finrankExpDef F * Real.exp (aux_sym_2211 Δ + aux_sym_2211 U) := by
        have h_step_46089 : 0 ≤ aux_sym_2211 U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg h_step_25028 h_step_46089)
        nlinarith
      have aux_sym_7039 : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          finrankExpDef F * Real.exp (aux_sym_2211 Δ + aux_sym_2211 U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs2699.exp_le_of_place_lem_5 w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F Δ U).1)
      have h1 := aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.AuxNs2699.log_le_of_place_lem_23 _ hb1 aux_sym_7039
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (finrankExpDef F) ≤ numberFieldLogDef_15 F := by
        unfold aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.numberFieldLogDef_15
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (h_step_29442 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end aux_sym_5167.Flat
