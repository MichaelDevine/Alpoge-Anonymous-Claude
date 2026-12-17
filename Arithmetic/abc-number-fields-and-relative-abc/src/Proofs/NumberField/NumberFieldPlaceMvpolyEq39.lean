import Proofs.NumberField.NumberFieldPlaceMvpoly142
import Proofs.Prime.PrimeCoprimeFinset7

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField IsDedekindDomain NNReal

namespace AuxNs1104

private lemma eq_of_nnreal_lem_371 {e e' : ℝ≥0} (he : e ≠ 0) (aux_sym_7719 : e' ≠ 0) {f : ℕ} (hf : f ≠ 0)
    (hee : e' = e ^ f) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal aux_sym_7719 x = WithZeroMulInt.toNNReal he x ^ f := by
  subst hee
  by_cases hx : x = 0
  · rw [WithZeroMulInt.toNNReal_pos_apply _ hx, WithZeroMulInt.toNNReal_pos_apply _ hx, zero_pow hf]
  · rw [WithZeroMulInt.toNNReal_neg_apply _ hx, WithZeroMulInt.toNNReal_neg_apply _ hx,
        ← zpow_natCast,
      ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] [Algebra A B]

private def aux_decl_953 (Q : HeightOneSpectrum (𝓞 B)) : HeightOneSpectrum (𝓞 A) where
  asIdeal := Q.asIdeal.comap (algebraMap (𝓞 A) (𝓞 B))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsMaximal.ne_bot_of_isIntegral_int _

private lemma aux_lem_5412 (Q : HeightOneSpectrum (𝓞 B)) :
    ∃ m : ℕ, 0 < m ∧ ∀ z : A, FinitePlace.mk Q (algebraMap A B z) =
        FinitePlace.mk (aux_decl_953 Q) z ^ m := by
  have : Q.asIdeal.LiesOver (aux_decl_953 (A := A) Q).asIdeal := ⟨rfl⟩
  have hf := Ideal.absNorm_pow_inertiaDeg (aux_decl_953 (A := A) Q).asIdeal Q.asIdeal
  set f := Q.asIdeal.inertiaDeg (𝓞 A)
  have aux_sym_706 : f ≠ 0 := by
    rintro h0
    have := HeightOneSpectrum.one_lt_absNorm Q
    rw [← hf, h0, pow_zero] at this
    exact lt_irrefl _ this
  refine ⟨(aux_decl_953 (A := A) Q).asIdeal.ramificationIdx' Q.asIdeal * f,
    Nat.mul_pos (Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
        Q.asIdeal
      (aux_decl_953 (A := A) Q).ne_bot)) (Nat.pos_of_ne_zero aux_sym_706), fun z => ?_⟩
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
      FinitePlace.norm_embedding',
    ← HeightOneSpectrum.valuation_liesOver (K := A) B (aux_decl_953 (A := A) Q) Q z, map_pow,
    eq_of_nnreal_lem_371 (HeightOneSpectrum.absNorm_ne_zero (aux_decl_953 (A := A) Q)) _ aux_sym_706
        (by exact_mod_cast hf.symm)]
  push_cast
  ring

private lemma eq_of_place_lem_90 (w w' : FinitePlace A) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, w z ^ m = w' z ^ m') : w = w' := by
  rw [← FinitePlace.maximalIdeal_inj]
  ext x
  have key (v : FinitePlace A) {n : ℕ} (hn : 0 < n) : x ∈ v.maximalIdeal.asIdeal ↔ v x ^ n < 1 := by
    rw [← FinitePlace.norm_lt_one_iff_mem A, FinitePlace.norm_embedding_eq,
      pow_lt_one_iff_of_nonneg (apply_nonneg v _) hn.ne']
  rw [key w hm, key w' hm', h]

end AuxNs1104

open AuxNs1104 in
theorem aux_decl_729 : AuxNs1104 := by
  intro A B _ _ _ _ ι
  let : Algebra A B := ι.toAlgebra
  refine ⟨fun W => ?_, fun W w w' ⟨m, hm, h⟩ ⟨m', hm', h'⟩ => eq_of_place_lem_90 w w' hm hm' fun z => ?_,
    fun w => ?_⟩
  · obtain ⟨m, hm, h⟩ := aux_lem_5412 (A := A) W.maximalIdeal
    refine ⟨FinitePlace.mk (aux_decl_953 W.maximalIdeal), m, hm, fun z => ?_⟩
    rw [← h, FinitePlace.mk_maximalIdeal]
    rfl
  · rw [← h, ← h']
  · obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer A
    exact ⟨π, by simp [order, hπ]⟩

end aux_sym_5167.AuxNs108

end

namespace aux_sym_5167.AuxNs108

open NumberField IsDedekindDomain

namespace AuxNs707

theorem eq_of_place_lem_12 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (m : ℕ) :
    P (m : F) = ‖FinitePlace.embedding P.maximalIdeal (algebraMap (𝓞 F) F (m : 𝓞 F))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 F) F)]

theorem aux_lem_1453 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    ∃ q : ℕ, q.Prime ∧ ((q : 𝓞 F) ∈ P.maximalIdeal.asIdeal) ∧
      (∀ m : ℕ, ¬ q ∣ m → (m : 𝓞 F) ∉ P.maximalIdeal.asIdeal) ∧
      q ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  set v := P.maximalIdeal
  have : v.asIdeal.IsMaximal := v.isMaximal
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨q, hchar, n, hq, hcard⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨q, hq, ?_, fun m hm hmem => ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact CharP.cast_eq_zero _ q
  · have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_natCast, CharP.cast_eq_zero_iff _ q] at h0
    exact hm h0
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hcard]
    exact Nat.le_self_pow n.ne_zero q

end AuxNs707

open AuxNs707 in
theorem aux_lem_12220 : AuxNs707 := by
  intro F _ _ P
  obtain ⟨q, hq, h_step_37704, hmem, hle⟩ := aux_lem_1453 P
  refine ⟨q, hq, ?_, fun m hm => ?_, by exact_mod_cast hle⟩
  · rw [eq_of_place_lem_12]
    exact (FinitePlace.norm_lt_one_iff_mem _ _ _).mpr h_step_37704
  · rw [eq_of_place_lem_12]
    exact (FinitePlace.norm_eq_one_iff_notMem _ _ _).mpr (hmem m hm)

end aux_sym_5167.AuxNs108

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One aux_sym_5167.aux_sym_10058
open aux_sym_4157 (ht finrankIdealLogDef_6)

namespace AuxNs4350

theorem aux_sym_10893 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) (n : ℕ) :
    P (n : F) ≤ 1 := by
  have hna : IsNonarchimedean (fun x : F => P x) := fun x y => FinitePlace.add_le P x y
  exact IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna

theorem ideal_exp_eq_of_number_field_lem {F : Type} [Field F] [NumberField F] (h_step_28077 : AuxNs1937)
    (P : FinitePlace F) {z : F}
    (hz : z ≠ 0) (hN : 0 < (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ)) :
    P z * Real.exp (order P z * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)) = 1 := by
  rw [(h_step_28077 F P).1 z hz, mul_comm (order P z : ℝ), ← Real.rpow_def_of_pos hN, Real.rpow_intCast,
      zpow_neg]
  exact inv_mul_cancel₀ (zpow_ne_zero _ hN.ne')

theorem aux_lem_1573 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (h_step_28077 : AuxNs1937) (h_step_33053 : AuxNs707) (d : ℕ) (x₀ y : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) (π : k)
    (hπ : algebraMap k F π ≠ 0) (he : order P (algebraMap k F π) = e P)
    (hA : P y * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)))
    (hB : ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P y * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
          (P x₀ = 1 → P y * P (algebraMap k F π) < 1)) :
    P y ≤ Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) * min (P x₀) (P (1 - x₀)) := by
  obtain ⟨q, hq, h_step_8840, -, h_step_23624⟩ := h_step_33053 F P
  set N : ℝ := (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) with h_step_50861
  have hN : 0 < N := lt_of_lt_of_le (by exact_mod_cast hq.pos) h_step_23624
  set E : ℝ := Real.exp (e P * Real.log N) with h_step_41183
  have h_step_36039 : P (algebraMap k F π) * E = 1 := by
    rw [h_step_41183, ← he]; exact ideal_exp_eq_of_number_field_lem h_step_28077 P hπ hN
  have hE : 0 < E := Real.exp_pos _
  have hy : P y = P y * P (algebraMap k F π) * E := by rw [mul_assoc, h_step_36039, mul_one]
  by_cases h : P (d.factorial : F) = 1
  · have h_step_49406 : d < q := by
      by_contra h'
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hq.pos (not_lt.1 h')
      have aux_sym_8200 : P (d.factorial : F) = P q * P m := by rw [hm]; push_cast; exact map_mul P _ _
      have := mul_le_of_le_one_right (apply_nonneg P (q : F)) (aux_sym_10893 P m)
      linarith
    obtain ⟨h1, h2⟩ := hB q hq h_step_49406 h_step_8840
    by_cases hc : P x₀ = 1 ∧ P (1 - x₀) = 1
    · have hlt := h2 hc.1
      have aux_sym_5024 : P (y * algebraMap k F π) * N ≤ P 1 :=
        (h_step_28077 F P).2 _ 1 one_ne_zero (by rw [map_mul, map_one]; exact hlt)
      rw [map_mul, map_one] at aux_sym_5024
      have h_step_19785 : Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) = E * N⁻¹ := by
        simp only [numberFieldPlaceIdealDef_7, h, hc, and_self, ite_true]
        rw [← h_step_50861, h_step_41183, ← Real.exp_log (inv_pos.2 hN), ← Real.exp_add, Real.log_inv]
        ring_nf
      rw [h_step_19785, hc.1, hc.2, min_self, mul_one]
      calc P y = (P y * P (algebraMap k F π) * N) * (E * N⁻¹) := by
              rw [show P y * P (algebraMap k F π) * N * (E * N⁻¹) =
                  P y * P (algebraMap k F π) * E * (N * N⁻¹)
                by ring, mul_inv_cancel₀ hN.ne', mul_one, ← hy]
        _ ≤ 1 * (E * N⁻¹) := mul_le_mul_of_nonneg_right aux_sym_5024 (by positivity)
        _ = E * N⁻¹ := one_mul _
    · have h_step_19785 : numberFieldPlaceIdealDef_7 d x₀ e P = e P * Real.log N := by
        simp only [numberFieldPlaceIdealDef_7, h, hc, ite_true, ite_false]; ring
      rw [h_step_19785, ← h_step_41183, hy, mul_comm E]
      exact mul_le_mul_of_nonneg_right h1 hE.le
  · have hpos : 0 < P (d.factorial : F) :=
      FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 d.factorial_ne_zero)
    have hlt : P (d.factorial : F) < 1 := lt_of_le_of_ne (aux_sym_10893 P _) h
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact absurd (by simp [h0]) h
      · exact h0
    have hmax : max 1 (P (d.factorial : F))⁻¹ = (P (d.factorial : F))⁻¹ :=
      max_eq_right ((one_le_inv₀ hpos).2 hlt.le)
    have h_step_51935 : (0 : ℝ) < 4 * d * 4 ^ d := by positivity
    have h_step_19785 : Real.exp (numberFieldPlaceIdealDef_7 d x₀ e P) =
        E * ((4 * d * 4 ^ d) * (P (d.factorial : F))⁻¹) ^ d := by
      simp only [numberFieldPlaceIdealDef_7, h, ite_false]
      rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log h_step_51935,
        Real.exp_log hpos, ← h_step_50861, h_step_41183]
      ring
    rw [hmax] at hA
    rw [h_step_19785, hy, mul_comm E, mul_assoc _ E, mul_comm E, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hA hE.le

end AuxNs4350

open AuxNs4350 in
theorem aux_lem_20069 : AuxNs4350 := by
  intro h_step_55255 h_step_28077 h_step_33053 h_step_43850 h_step_18403 hTS h_step_8232 k F _ _ _ _ _ d x₀ hd hx0 hx1
  choose w hw using (h_step_55255 k F (algebraMap k F)).1
  choose π hπ using (h_step_55255 k F (algebraMap k F)).2.2
  set e : FinitePlace F → ℤ := fun P => order P (algebraMap k F (π (w P)))
  have hU : numberFieldPlaceAlgHomDef_3 k e := fun P => ⟨w P, π (w P), hw P, hπ (w P), rfl⟩
  have hfin := h_step_8232 k F d x₀ e hx0 hx1 hU
  refine ⟨hfin.toFinset, numberFieldPlaceIdealDef_7 d x₀ e, ?_, ?_, ?_⟩
  · intro P hP
    simpa using hP
  · have h1 := hTS k F d x₀ e hfin.toFinset hx0 hx1 hU
    have h2 := h_step_18403 k F d x₀ e hfin.toFinset hU
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun P => P (d.factorial : F) = 1)]
    have hsplit : (finrank ℚ F : ℝ) * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F + 10 * ((d : ℝ) + 1) ^ 3) =
        finrank ℚ F * (finrankIdealLogDef_6 x₀ + numberFieldFinrankLogDef_102 F) + finrank ℚ F * (10 * ((d : ℝ) + 1) ^ 3) := by ring
    rw [hsplit]
    exact add_le_add h1 h2
  · intro P w' u c e' h_step_46242 h_step_38998 hc hsym
    have hw' : w' = w P := (h_step_55255 k F (algebraMap k F)).2.1 P w' (w P) h_step_46242 (hw P)
    subst hw'
    have aux_sym_5293 : π (w P) ≠ 0 := by
      intro h0
      have := hπ (w P)
      rw [h0] at this
      simp [order] at this
    obtain ⟨hA, hB⟩ := h_step_43850 k F d x₀ P (w P) (π (w P)) u c e' hd hx0 hx1 (hw P)
        (hπ (w P)) h_step_38998 hc hsym
    exact aux_lem_1573 h_step_28077 h_step_33053 d x₀ (AuxNs336 x₀ u) e P (π (w P)) ((map_ne_zero _).2 aux_sym_5293) rfl hA hB

end aux_sym_5167.AuxNs108

end

noncomputable section
namespace aux_sym_5167.AuxNs108
open Polynomial NumberField Module aux_sym_5167.One

private theorem alg_hom_eq_of_number_field_lem_6 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] {d : ℕ}
    (x₀ : F) (π : k) (u : Fin d → k) : AuxNs336 x₀ (π • u) = algebraMap k F π * AuxNs336 x₀ u := by
  have hsum : (∑ i, C ((π • u) i) * X ^ (i : ℕ)) = π • ∑ i, C (u i) * X ^ (i : ℕ) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc]
  simp only [AuxNs336]
  rw [hsum, map_smul, map_smul, Algebra.smul_def]
  ring

private theorem aux_eq_lem_7984 {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k) (π : k)
    (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t (π • u) f = π * auxDef_7086 t u f := by
  simp only [auxDef_7086, Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem eq_zero_of_number_field_mvpoly_lem {k : Type} [Field k] [NumberField k] {d : ℕ} (t u : Fin d → k)
    (f : MvPolynomial (Fin d) ℚ)
    (h : MvPolynomial.aeval t f = 0) : auxDef_7086 t u f = 0 := by
  simp only [auxDef_7086, h, div_zero]

private theorem of_number_field_place_lem_16 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) :
    IsNonarchimedean v.1 :=
  fun x y => v.add_le x y

private theorem le_of_place_lem_102 {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (n : ℤ) :
    v (n : K) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := v.1) (by simp) (by simp) (fun a => by simp)
    (of_number_field_place_lem_16 v)

theorem aux_lem_8972 : auxDef_2090 := by
  intro hSB h_step_28077 k F _ _ _ _ _ d x₀ P w π u c e hd hx0 hx1 h_step_53634 hπ h_step_38998 hc hint
  obtain ⟨m, hm, h_step_5868⟩ := h_step_53634
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  set N : ℝ := ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)
  have aux_sym_6804 : 0 < N := zero_lt_one.trans hN1
  have h_step_3293 : ∀ z : F, 0 ≤ P z := fun z => P.1.nonneg z
  have h_step_21348 : ∀ z : k, 0 ≤ w z := fun z => w.1.nonneg z
  have aux_sym_8119 : P (AuxNs336 x₀ u) * P (algebraMap k F π) = P (AuxNs336 x₀ (π • u)) := by
    rw [alg_hom_eq_of_number_field_lem_6, map_mul, mul_comm]
  by_cases aux_sym_5293 : π = 0
  · have h0 : P (algebraMap k F π) = 0 := by simp [aux_sym_5293]
    simp only [h0, mul_zero]
    have hb : 0 ≤ min (P x₀) (P (1 - x₀)) := le_min (h_step_3293 _) (h_step_3293 _)
    exact ⟨mul_nonneg (pow_nonneg (by positivity) _) hb, fun _ _ _ _ => ⟨hb, fun _ => zero_lt_one⟩⟩
  have h_step_43558 : w π = N⁻¹ := by
    rw [(h_step_28077 k w).1 π aux_sym_5293, hπ, zpow_neg_one]
  obtain ⟨γ, hγ⟩ := h_step_38998 π
  have hbound : ∀ f ∈ listDef_51 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      P.1 (algebraMap k F (auxDef_7086 (aux_sym_10132 k d x₀) (π • u) f)) ≤ 1 := by
    intro f hf
    change P _ ≤ 1
    rw [aux_eq_lem_7984, h_step_5868]
    refine pow_le_one₀ (h_step_21348 _) ?_
    by_cases ha : MvPolynomial.aeval (aux_sym_10132 k d x₀) f = 0
    · simp [eq_zero_of_number_field_mvpoly_lem _ _ _ ha]
    have h := hint f hf ha
    set L := auxDef_7086 (aux_sym_10132 k d x₀) u f
    set o : ℤ := order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f)
    have hL : w L ≤ N := by
      calc w L = w ((L - c * o) + c * o) := by rw [sub_add_cancel]
        _ ≤ max (w (L - c * o)) (w (c * o)) := w.add_le _ _
        _ ≤ N := by
          refine max_le (h.trans hN1.le) ?_
          rw [map_mul]
          calc w c * w (o : k) ≤ N * 1 :=
                mul_le_mul hc (le_of_place_lem_102          w o) (h_step_21348 _) aux_sym_6804.le
            _ = N := mul_one N
    rw [map_mul, h_step_43558]
    calc N⁻¹ * w L ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hL (inv_nonneg.2 aux_sym_6804.le)
      _ = 1 := inv_mul_cancel₀ aux_sym_6804.ne'
  obtain ⟨h1, h2⟩ := hSB k F P.1 d x₀ (π • u) γ hd hx0 hx1 hγ
      (Or.inl (of_number_field_place_lem_16 P)) hbound
  refine ⟨by rw [aux_sym_8119]; exact h1, fun q hq h_step_49406 h_step_8840 => ?_⟩
  obtain ⟨h_step_30231, h2b⟩ := h2 q hq h_step_49406 h_step_8840
  refine ⟨by rw [aux_sym_8119]; exact h_step_30231, fun hx => ?_⟩
  rw [aux_sym_8119]
  have h_step_28143 : P (d.factorial : F) = 1 :=
    aux_sym_5167.AuxNs108.aux_lem_19147 F P.1 q d.factorial hq (of_number_field_place_lem_16 P) h_step_8840
      (by rw [hq.dvd_factorial, not_le]; exact h_step_49406)
  have h_step_55489 : w (d.factorial : k) = 1 := by
    have h := h_step_5868 (d.factorial : k)
    rw [map_natCast, h_step_28143] at h
    exact (pow_eq_one_iff_of_nonneg (h_step_21348 _) hm.ne').1 h.symm
  refine h2b (N ^ m) (π * c) (one_lt_pow₀ hN1 hm.ne') ?_ ?_ hx
  · change P _ ≤ 1
    rw [h_step_5868, map_mul, h_step_43558]
    refine pow_le_one₀ (mul_nonneg (inv_nonneg.2 aux_sym_6804.le) (h_step_21348 _)) ?_
    calc N⁻¹ * w c ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 aux_sym_6804.le)
      _ = 1 := inv_mul_cancel₀ aux_sym_6804.ne'
  intro f hf ha
  have h_step_26621 : order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f) =
      order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f) := by
    have aux_sym_8036 : (d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d.factorial_ne_zero)) ha
    have aux_sym_6589 := (h_step_28077 k w).1 _ aux_sym_8036
    rw [map_mul, map_pow, h_step_55489, one_pow, one_mul, (h_step_28077 k w).1 _ ha] at aux_sym_6589
    have := zpow_right_injective₀ aux_sym_6804 hN1.ne' aux_sym_6589
    omega
  refine ⟨order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f), ?_, ?_⟩
  · change P _ = _
    rw [h_step_5868, (h_step_28077 k w).1 _ ha, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · change P _ < 1
    have h := hint f hf ha
    rw [aux_eq_lem_7984, h_step_5868, show π * auxDef_7086 (aux_sym_10132 k d x₀) u f -
        π * c * (order w (MvPolynomial.aeval (aux_sym_10132 k d x₀) f) : k) =
            π * (auxDef_7086 (aux_sym_10132 k d x₀) u f -
        c * (order w ((d.factorial : k) ^ e * MvPolynomial.aeval (aux_sym_10132 k d x₀) f) : k)) by
          rw [h_step_26621]; ring,
      map_mul, h_step_43558]
    refine pow_lt_one₀ (mul_nonneg (inv_nonneg.2 aux_sym_6804.le) (h_step_21348 _)) ?_ hm.ne'
    calc N⁻¹ * w _ ≤ N⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 aux_sym_6804.le)
      _ = N⁻¹ := mul_one _
      _ < 1 := inv_lt_one_of_one_lt₀ hN1

end aux_sym_5167.AuxNs108

end
